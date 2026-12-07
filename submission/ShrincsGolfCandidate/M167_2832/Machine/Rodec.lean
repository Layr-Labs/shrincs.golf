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
  0, 2, 4, 5, 6, 7, 9, 12, 15, 20, 30, 38, 48, 51, 52, 53, 55, 56, 57, 58,
  59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 78, 80, 83,
  86, 91, 101, 109, 119, 122, 123, 124, 126, 127, 129, 130, 131, 132, 133, 134, 138, 139, 140, 141,
  142, 143, 144, 146, 148, 157, 158, 163, 172, 174, 179, 182, 185, 192, 200, 208, 209, 219, 225, 226,
  227, 236, 242, 243, 244, 253, 256, 257, 258, 259, 260, 261, 262, 272, 276, 277, 278, 287, 290, 291,
  292, 297, 298, 299, 300, 301, 302, 303, 304, 305, 315, 322, 323, 324, 325, 326, 327, 328, 329, 330,
  331, 332, 333, 334, 335, 336, 338, 339, 341, 342, 343, 344
]

def refRows : List (Option Nat) := [
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some 1, none, none, none, some 5, some 6, some 7,
  some 8, some 9, some 10, some 11, some 12, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, some 21, some 22, none, some 24, some 25, some 26, some 27,
  some 28, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none,
  some 80, none, none, none, some 84, some 112, some 100, none, none, none, none, none,
  some 23, some 120, some 39, some 55, none, none, some 125, none, some 126, none, none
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
  BitVec.ofNat 64 (0xfff5c0 + 8*d) +
      (referenceDistance (payloadByte (offset d)) <<< 3) =
    BitVec.ofNat 64 (0xfff5c0 + 8*k) ∧
  rodataWord k = rodataWord d

def RowDataOk (d : Nat) : Prop :=
  match refRow d with
  | some k => ReferenceOk d k
  | none => LiteralOk d

instance (d : Nat) : Decidable (RowDataOk d) := by
  unfold RowDataOk
  cases refRow d <;> infer_instance

abbrev RowOk (d : Nat) : Prop :=
  offset d < offset (d+1) ∧ offset (d+1) ≤ 344 ∧ RowDataOk d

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

theorem head_steps : stepsRemaining 131 0 = 2987 := by decide +kernel
theorem head_cycles : cyclesRemaining 131 0 = 3941 := by decide +kernel

abbrev lebOff := offset

theorem lebBytes_length : lebBytes.length = 704 := by decide +kernel
theorem lebOff_last : lebOff 131 = 344 := by decide

def LebAt (s : MachineState) : Prop :=
  ∀ i < 704, s.getByte (BitVec.ofNat 64 (0xfffd40 + i)) = lebBytes.getD i 0#8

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
    (heq : ∀ a : Word, 0xfffd40 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfffd40#64 lebBytes) := by
  intro i hi
  have hlen := lebBytes_length
  have h := getByte_writeBytesAsWords_eq s 0xfffd40#64 lebBytes (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffd40#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffd40 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffd40) :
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

/-- `RodataAt` from the `131` decoded dwords and the `1576` rebuilt table bytes. -/
theorem rodataAt_of_words {t : MachineState}
    (h : ∀ k < 131, t.getMem (BitVec.ofNat 64 (0xfff5c0 + 8 * k)) = rodataWord k)
    (htail : ∀ j < 1576,
      t.getByte (BitVec.ofNat 64 (0xfff9d8 + j)) = (rodataBytes.drop 1048).getD j 0#8) : RodataAt t := by
  intro i hi
  by_cases hlo : i < 1048
  · have hb : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have h1 := getByte_aligned_eq t DATA_BASE (by rw [DATA_BASE_toNat]; decide) (i / 8) (i % 8) hb
      (by rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
    have haddr : BitVec.ofNat 64 (DATA_BASE.toNat + (8 * (i / 8) + i % 8)) = DATA_BASE + BitVec.ofNat 64 i := by
      rw [DATA_BASE_toNat, show 8 * (i / 8) + i % 8 = i by omega]
      exact (bv_ofNat_add _ _).symm
    have hw : DATA_BASE + BitVec.ofNat 64 (8 * (i / 8)) = BitVec.ofNat 64 (0xfff5c0 + 8 * (i / 8)) :=
      bv_ofNat_add _ _
    rw [haddr, hw, h (i / 8) (by omega)] at h1
    rw [h1]
    unfold rodataWord
    rw [extractByte_bytesToWordLE _ _ hb, List.getElem?_take_of_lt hb, List.getElem?_drop,
      List.getD_eq_getElem?_getD, show 8 * (i / 8) + i % 8 = i by omega]
    rfl
  · have h1 := htail (i - 1048) (by omega)
    rw [show 0xfff9d8 + (i - 1048) = 0xfff5c0 + i by omega, List.getD_eq_getElem?_getD,
      List.getElem?_drop, show 1048 + (i - 1048) = i by omega] at h1
    rw [show DATA_BASE + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfff5c0 + i) from bv_ofNat_add _ _, h1,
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
  0x88010593#32, 0xc9810693#32, 0x05f00993#32, 0x00000613#32, 0x00010703#32, 0x00110113#32, 0x07f77793#32,
  0x0737f063#32, 0x03360633#32, 0x00f60633#32, 0xfe0744e3#32, 0x00c5b023#32, 0x00858593#32, 0xfcd5ece3#32,
  0x32658613#32, 0x00900693#32, 0x0e000913#32, 0x00014703#32, 0x00110113#32, 0x05277463#32, 0x02d777b3#32,
  0x02d75733#32, 0x00f888b3#32, 0x00e80833#32, 0x01159023#32, 0x31059123#32, 0x7ff87813#32, 0x00258593#32,
  0xfcc5eae3#32, 0x8c258113#32, exitWord, 0x00074463#32, 0xf4070713#32, 0x00371713#32, 0x00e58733#32,
  0x00073603#32, 0xf9dff06f#32, 0x00f77713#32, 0x00e80833#32, 0x01159023#32, 0x31059123#32, 0x00258593#32,
  0x00e80833#32, 0xfb5ff06f#32
]

private def rdBlkP : List (BitVec 32) := ((rodecCode 0#32).drop 0).take 3
private def rdBlkD : List (BitVec 32) := ((rodecCode 0#32).drop 3).take 1
private def rdBlkT : List (BitVec 32) := ((rodecCode 0#32).drop 11).take 3
private def rdBlkX : List (BitVec 32) := ((rodecCode 0#32).drop 29).take 1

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
      t.pc = (if isReference b = true then R + 124#64 else R + 32#64) ∧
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
    (CodeAt.sub hcode 5 3 (by change _ ≤ 44; decide)) u hupc (by simp [Result.obligs, markerSym.res, Oblig.all])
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
    (CodeAt.sub hcode 8 3 (by change _ ≤ 44; decide)) s hpc (by simp [Result.obligs, literalSym.res, Oblig.all])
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

private def lookupAddressCode := ((rodecCode 0#32).drop 33).take 2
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

private def refBranchCode := ((rodecCode 0#32).drop 31).take 1
shrincs_block refBranchSym := symRun {} refBranchCode 0x1000#64 2

private def refAdjustCode := ((rodecCode 0#32).drop 32).take 1
shrincs_block refAdjustSym := symRun {} refAdjustCode 0x1000#64 2

private theorem chooseReference {image : Image} {R : Word} {exitWord : BitVec 32}
    (hcode : CodeAt image R (rodecCode exitWord)) (s : MachineState) (tag : Byte)
    (hpc : s.pc = R + 124#64) (h14 : s.getReg .x14 = tag.signExtend 64) :
    ∃ t, Steps image s (1+refExtra tag) (1+refExtra tag) t ∧ t.pc = R + 132#64 ∧
      t.getReg .x14 = referenceDistance tag ∧ RegsPreserved [.x14] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hs := symRun_reloc refBranchSym (show allPcIndep refBranchCode = true from rfl)
    (CodeAt.sub hcode 31 1 (by change _ ≤ 44; decide)) s hpc (by simp [Result.obligs, refBranchSym.res, Oblig.all])
  set u := refBranchSym.res.st.toState s
    (refBranchSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 31)) - 0x1000#64)) with hu
  have hregU : RegsPreserved [] s u := SymState.regsPreserved
    (show regFilePreserved [] refBranchSym.res.st.regs = true from rfl) s _
  have hmemU := SymState.memEq_of_nil (show refBranchSym.res.st.mem = [] from rfl) s
    (refBranchSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 31)) - 0x1000#64))
  have hupc : u.pc = (if BitVec.slt (tag.signExtend 64) 0#64 then R + 132#64 else R + 128#64) := by
    rw [hu, SymState.toState_pc]
    simp only [refBranchSym.res, E.eval, CmpOp.eval, h14]
    split <;> rename_i h <;> simp [h] <;> bv_omega
  by_cases h : BitVec.slt (tag.signExtend 64) 0#64 = true
  · exact ⟨u, Steps.of_eq hs (by simp [refExtra,h,refBranchSym.res]) (by simp [refExtra,h,refBranchSym.res]),
      by simpa [h] using hupc, by simpa [referenceDistance,h] using (hregU .x14 (by decide)).trans h14,
      fun r _ => hregU r (by simp), hmemU⟩
  · have ha := symRun_reloc refAdjustSym (show allPcIndep refAdjustCode = true from rfl)
      (CodeAt.sub hcode 32 1 (by change _ ≤ 44; decide)) u (by simpa [h] using hupc)
      (by simp [Result.obligs, refAdjustSym.res, Oblig.all])
    set t := refAdjustSym.res.st.toState u
      (refAdjustSym.res.pc.eval u + ((R + BitVec.ofNat 64 (4*32)) - 0x1000#64)) with ht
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
    (hpc : s.pc = R + 132#64) (hb : s.getReg .x14 = dist)
    (ha : s.getReg .x11 + (dist <<< 3) = BitVec.ofNat 64 addr)
    (hm : s.getMem (BitVec.ofNat 64 addr) = value)
    (hf8 : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = R + 44#64 ∧ t.getReg .x12 = value ∧
      RegsPreserved [.x12,.x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := symRun_reloc lookupAddressSym (show allPcIndep lookupAddressCode = true from rfl)
    (CodeAt.sub hcode 33 2 (by change _ ≤ 44; decide)) s hpc
    (by simp [Result.obligs, lookupAddressSym.res, Oblig.all])
  set v := lookupAddressSym.res.st.toState s
    (lookupAddressSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with hv
  have hvpc : v.pc = R + 140#64 := by
    rw [hv, SymState.toState_pc]; simp only [lookupAddressSym.res, E.eval]; bv_omega
  have hv14 : v.getReg .x14 = BitVec.ofNat 64 addr := by
    rw [hv, SymState.toState_getReg]
    simpa [lookupAddressSym.res, RegFile.get, E.eval, BinOp.eval, hb] using ha
  have hregV : RegsPreserved [.x14] s v := SymState.regsPreserved
    (show regFilePreserved [.x14] lookupAddressSym.res.st.regs = true from rfl) s _
  have hmemV := SymState.memEq_of_nil (show lookupAddressSym.res.st.mem = [] from rfl) s
    (lookupAddressSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 33)) - 0x1000#64))
  have hl : fetch image v = some (.base (.LD .x12 .x14 0#12)) :=
    atWord hcode (i := 35) (word := 0x00073603#32) rfl rfl hvpc
  have hld := loadDword hl hv14 (by rw [hmemV, hm]) hf8 halign
  set w := (v.setReg .x12 value).setPC (v.pc + 4#64) with hw
  have hwpc : w.pc = R + 144#64 := by
    change v.pc + 4#64 = _
    rw [hvpc, BitVec.add_assoc]; rfl
  have hj : fetch image w = some (.base (.JAL .x0 (BitVec.ofInt 21 (-100)))) :=
    atWord hcode (i := 36) (word := 0xf9dff06f#32) rfl rfl hwpc
  have hstep := Steps.of_j hj
  set t := w.setPC (w.pc + signExtend21 (BitVec.ofInt 21 (-100))) with ht
  refine ⟨t, Steps.of_eq ((hs.trans hld).trans hstep) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change w.pc + signExtend21 (BitVec.ofInt 21 (-100)) = _
    rw [hwpc, BitVec.add_assoc]; rfl
  · rw [ht, hw, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  · intro r hr
    have h12ne : .x12 ≠ r := fun e => hr (by simp [← e])
    rw [ht, hw, MachineState.getReg_setPC, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ h12ne, hregV _ (by simp_all)]
  · intro a
    rw [ht, hw, MachineState.getMem_setPC, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemV]

abbrev streamBase : Nat := 0xfffd40

private theorem readLiteralByte {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (s : MachineState) (j : Nat) (hj : j < 344)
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
    (e : Nat) (he : e ≤ 344) (hlast : BitVec.slt (signedByte (e-1)) 0#64 = false) :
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
    (hbase : s.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8*d))
    (hacc : s.getReg .x12 = 0#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff5c0 + 8*k)) = rodataWord k)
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
      fetchReference hcode v (referenceDistance tag) (0xfff5c0+8*k) (rodataWord k) hvpc hv14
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
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd40 + lebOff d))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * d))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 0xfff9d8) (hrad : s.getReg .x19 = 95#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff5c0+8*k)) = rodataWord k)
    (hbytes : ∀ i, lebOff d ≤ i → i < 344 →
      s.getByte (BitVec.ofNat 64 (0xfffd40 + i)) = lebBytes.getD i 0#8) :
    ∃ t, Steps image s (rowSteps d) (rowCycles d) t ∧
      t.pc = (if d + 1 < 131 then R + 12#64 else R + 56#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffd40 + lebOff (d + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xfff5c0 + 8 * d)) = rodataWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfff5c0 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  obtain ⟨hlt, hle, _⟩ := rows d hd
  -- `li a2, 0`
  have hstD := symRun_reloc rdSymD rdIndepD (CodeAt.sub hcode 3 1 (by change _ ≤ 44; decide)) s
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
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * d) := by
    rw [hregB .x11 (by decide), hregD .x11 (by decide), ha1]
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 0xfff9d8 := by
    rw [hregB .x13 (by decide), hregD .x13 (by decide), ha3]
  -- `[sd a2, 0(a1); addi a1, a1, 8; bltu a1, a3, rodec_dw]`
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 11 3 (by change _ ≤ 44; decide)) s2
    (by rw [hs2pc]) (by
      simp only [Result.obligs, rdSymT.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_11, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymT.res.st.toState s2 (rdSymT.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with ht
  have hregT : RegsPreserved [.x11] s2 t := SymState.regsPreserved rdPresT s2 _
  have ht11 : t.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * (d + 1)) := by
    rw [ht, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, hs2_11, bv_ofNat_add]
    congr 1
  have ht2 : t.getReg .x2 = BitVec.ofNat 64 (0xfffd40 + lebOff (d + 1)) := by
    rw [hregT .x2 (by decide), hs2_2]
  refine ⟨t, Steps.of_eq ((hstD.trans hstB).trans hstT) (by simp [rdSymD.res, rdSymT.res]; omega)
    (by simp [rdSymD.res, rdSymT.res]; omega), ?_, ht2, ht11, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, hs2_11, hs2_13, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfff5c0 + 8 * d + 8)) (BitVec.ofNat 64 0xfff9d8) =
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
    BitVec.ofNat 64 (0xfff5c0 + 8 * k) ≠ BitVec.ofNat 64 (0xfff5c0 + 8 * d) :=
  ofNat_ne (by omega) (by omega) (by omega)

/-- A dword store below `0xfff9d8` leaves the image data bytes alone. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d < 131)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfff5c0 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : i < 704) :
    t.getByte (BitVec.ofNat 64 (0xfffd40 + i)) = s.getByte (BitVec.ofNat 64 (0xfffd40 + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 130`. -/
private theorem rd_loop {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord)) :
    ∀ n d (s : MachineState), d + n = 130 → s.pc = R + 12#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd40 + lebOff d) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * d) →
      s.getReg .x13 = BitVec.ofNat 64 0xfff9d8 → s.getReg .x19 = 95#64 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff5c0 + 8 * k)) = rodataWord k) →
      (∀ i, lebOff d ≤ i → i < 704 →
        s.getByte (BitVec.ofNat 64 (0xfffd40 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (stepsRemaining (n+1) d) (cyclesRemaining (n+1) d) t ∧
        t.pc = R + 56#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffd40 + 344) ∧
        t.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * 131) ∧
        (∀ k < 131, t.getMem (BitVec.ofNat 64 (0xfff5c0 + 8 * k)) = rodataWord k) ∧
        (∀ i, 344 ≤ i → i < 704 →
          t.getByte (BitVec.ofNat 64 (0xfffd40 + i)) = lebBytes.getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfff5c0 → t.getMem a = s.getMem a) ∧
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


def packedTail : List Byte := lebBytes.drop 344

def lowDelta (b : Byte) : Word := b.zeroExtend 64 % 9#64
def highDelta (b : Byte) : Word := b.zeroExtend 64 / 9#64
def nextHigh (a : Word) (b : Byte) : Word := a + highDelta b
def carryHigh (w : Word) : Word := w &&& 2047#64
def fmtHalf (w : Word) : List Byte := [w.truncate 8, (w >>> 8).truncate 8]

def lowBytes (a : Word) : List Byte → List Byte
  | [] => []
  | b :: rest => let w := a + lowDelta b; fmtHalf w ++ lowBytes w rest

def highBytes (a : Word) : List Byte → List Byte
  | [] => []
  | b :: rest => let w := nextHigh a b; fmtHalf w ++ highBytes (carryHigh w) rest

def isTailRepeat (b : Byte) : Bool := !BitVec.ult b 224#8
def repeatDelta (b : Byte) : Word := b.zeroExtend 64 &&& 15#64
def repeatByte (b : Byte) : Byte := (repeatDelta b * 9#64).truncate 8

theorem repeatByteDeltas (b : Byte) :
    lowDelta (repeatByte b) = 0#64 ∧ highDelta (repeatByte b) = repeatDelta b := by
  have h : ∀ i : Fin 256, lowDelta (repeatByte (BitVec.ofNat 8 i.val)) = 0#64 ∧
      highDelta (repeatByte (BitVec.ofNat 8 i.val)) = repeatDelta (BitVec.ofNat 8 i.val) := by decide +kernel
  simpa using h ⟨b.toNat,b.isLt⟩

def expandedToken (b : Byte) : List Byte :=
  if isTailRepeat b then [repeatByte b, repeatByte b] else [b]

def expandedTail : List Byte → List Byte
  | [] => []
  | b :: more => expandedToken b ++ expandedTail more

theorem tailTokenLength (b : Byte) :
    (expandedToken b).length = if isTailRepeat b then 2 else 1 := by
  cases h : isTailRepeat b <;> simp [expandedToken,h]

theorem expandedTail_ge (tokens : List Byte) : tokens.length ≤ (expandedTail tokens).length := by
  induction tokens with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, expandedTail, List.length_append, tailTokenLength]
    split <;> omega

def tailSafe (high : Word) : List Byte → Bool
  | [] => true
  | b :: rest =>
    if isTailRepeat b then
      let once := nextHigh high (repeatByte b)
      (carryHigh once == once) && tailSafe (carryHigh (nextHigh once (repeatByte b))) rest
    else tailSafe (carryHigh (nextHigh high b)) rest

def tailSteps : List Byte → Nat
  | [] => 0
  | b :: rest => (if isTailRepeat b then 15 else 12) + tailSteps rest

def tailCycles : List Byte → Nat
  | [] => 0
  | b :: rest => (if isTailRepeat b then 15 else 18) + tailCycles rest

theorem tail_length : packedTail.length = 360 := by decide +kernel
theorem expanded_length : (expandedTail packedTail).length = 403 := by decide +kernel
theorem tail_safe : tailSafe 0#64 packedTail = true := by decide +kernel
theorem exact_low : lowBytes 0#64 (expandedTail packedTail) =
    (ShrincsGolfCandidate.M167_2832.Machine.Images.rodataBytes.drop 1048).take 806 := by decide +kernel
theorem exact_high : (highBytes 0#64 (expandedTail packedTail)).drop 36 =
    ShrincsGolfCandidate.M167_2832.Machine.Images.rodataBytes.drop 1854 := by decide +kernel
theorem steps_exact : tailSteps packedTail = 4449 := by decide +kernel
theorem cycles_exact : tailCycles packedTail = 6351 := by decide +kernel

private def tailInitCode := ((rodecCode 0#32).drop 14).take 3
shrincs_block tailInitSym := symRun {} tailInitCode 0x1000#64 4
private def tokenCode := ((rodecCode 0#32).drop 18).take 2
shrincs_block tokenSym := symRun {} tokenCode 0x1000#64 3

private theorem readToken {image : Image} {R : Word} {exitWord : BitVec 32}
    (hcode : CodeAt image R (rodecCode exitWord)) (s : MachineState) (src : Nat) (b : Byte)
    (hpc : s.pc = R + 68#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 src)
    (hthreshold : s.getReg .x18 = 224#64)
    (hb : s.getByte (BitVec.ofNat 64 src) = b) (hsafe : src < MEMORY_BYTES) :
    ∃ t, Steps image s 3 3 t ∧
      t.pc = (if isTailRepeat b then R + 148#64 else R + 80#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (src+1) ∧ t.getReg .x14 = b.zeroExtend 64 ∧
      RegsPreserved [.x2,.x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hf : fetch image s = some (.base (.LBU .x14 .x2 0#12)) :=
    atWord hcode (i := 17) (word := 0x00014703#32) rfl rfl hpc
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 src := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hfit : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hsafe; omega)]; omega)
    exact Nat.mod_one _
  have hload := Steps.of_lbu hf hfit
  rw [haddr, hb] at hload
  set u := (s.setReg .x14 (b.zeroExtend 64)).setPC (s.pc+4#64) with hu
  have hupc : u.pc = R + 72#64 := by change s.pc + 4#64 = _; rw [hpc,BitVec.add_assoc]; rfl
  have hu14 : u.getReg .x14 = b.zeroExtend 64 := by
    rw [hu,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]
  have keep (r : Reg) (hr : .x14 ≠ r) : u.getReg r = s.getReg r := by
    rw [hu,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ hr]
  have hum (a : Word) : u.getMem a = s.getMem a := by
    rw [hu,MachineState.getMem_setPC,MachineState.getMem_setReg]
  have hsym := symRun_reloc tokenSym (show allPcIndep tokenCode = true from rfl)
    (CodeAt.sub hcode 18 2 (by change _ ≤ 44; decide)) u hupc (by simp [Result.obligs,tokenSym.res,Oblig.all])
  set t := tokenSym.res.st.toState u
    (tokenSym.res.pc.eval u + ((R + BitVec.ofNat 64 (4*18)) - 0x1000#64)) with ht
  have hreg : RegsPreserved [.x2] u t := SymState.regsPreserved
    (show regFilePreserved [.x2] tokenSym.res.st.regs = true from rfl) u _
  refine ⟨t, Steps.of_eq (hload.trans hsym) rfl rfl, ?_, ?_, (hreg .x14 (by decide)).trans hu14, ?_, ?_⟩
  · rw [ht,SymState.toState_pc]
    have hcmp : BitVec.ult (b.zeroExtend 64) 224#64 = BitVec.ult b 224#8 := by
      have h : ∀ i : Fin 256, BitVec.ult ((BitVec.ofNat 8 i.val).zeroExtend 64) 224#64 =
          BitVec.ult (BitVec.ofNat 8 i.val) 224#8 := by decide +kernel
      simpa using h ⟨b.toNat,b.isLt⟩
    simp only [tokenSym.res,E.eval,CmpOp.eval,hu14,keep .x18 (by decide),hthreshold,hcmp,isTailRepeat]
    split <;> rename_i h <;> simp [h] <;> bv_omega
  · rw [ht,SymState.toState_getReg]
    simp only [tokenSym.res,RegFile.get,E.eval,BinOp.eval,keep .x2 (by decide),hsp,bv_ofNat_add]
  · intro r hr
    exact (hreg r (by simp_all)).trans (keep r (fun h => hr (by simp [← h])))
  · intro a
    exact (SymState.memEq_of_nil (show tokenSym.res.st.mem = [] from rfl) u _ a).trans (hum a)

private def ordinaryCode := ((rodecCode 0#32).drop 20).take 4
shrincs_block ordinarySym := symRun {} ordinaryCode 0x1000#64 5

private theorem prepareOrdinary {image : Image} {R : Word} {exitWord : BitVec 32}
    (hcode : CodeAt image R (rodecCode exitWord)) (s : MachineState) (b : Byte)
    (hpc : s.pc = R + 80#64) (hb : s.getReg .x14 = b.zeroExtend 64) (h9 : s.getReg .x13 = 9#64) :
    ∃ t, Steps image s 4 10 t ∧ t.pc = R + 96#64 ∧
      t.getReg .x17 = s.getReg .x17 + lowDelta b ∧ t.getReg .x16 = nextHigh (s.getReg .x16) b ∧
      RegsPreserved [.x14,.x15,.x16,.x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := symRun_reloc ordinarySym (show allPcIndep ordinaryCode = true from rfl)
    (CodeAt.sub hcode 20 4 (by change _ ≤ 44; decide)) s hpc
    (by simp [Result.obligs,ordinarySym.res,Oblig.all])
  set t := ordinarySym.res.st.toState s
    (ordinarySym.res.pc.eval s + ((R + BitVec.ofNat 64 (4*20)) - 0x1000#64)) with ht
  refine ⟨t, Steps.of_eq hs rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht,SymState.toState_pc]
    simp only [ordinarySym.res,E.eval]
    bv_omega
  · rw [ht,SymState.toState_getReg]
    simp [ordinarySym.res,RegFile.get,E.eval,BinOp.eval,lowDelta,rv64_remu,hb,h9]
  · rw [ht,SymState.toState_getReg]
    simp [ordinarySym.res,RegFile.get,E.eval,BinOp.eval,nextHigh,highDelta,rv64_divu,hb,h9]
  · exact SymState.regsPreserved (show regFilePreserved [.x14,.x15,.x16,.x17] ordinarySym.res.st.regs = true from rfl) s _
  · exact SymState.memEq_of_nil (show ordinarySym.res.st.mem = [] from rfl) s _

private theorem writePairAt {image : Image}
    (s : MachineState) (lo hi : Nat)
    (hfetchLow : fetch image s = some (.base (.SH .x11 .x17 0#12)))
    (hfetchHigh : ∀ u, u.pc = s.pc + 4#64 → fetch image u = some (.base (.SH .x11 .x16 770#12)))
    (hl : s.getReg .x11 = BitVec.ofNat 64 lo) (hh : hi = lo + 770)
    (hfit : hi+2 ≤ MEMORY_BYTES)
    (hl2 : lo % 2 = 0) (hh2 : hi % 2 = 0) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = s.pc + 8#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ j < 2, t.getByte (BitVec.ofNat 64 (lo+j)) = (fmtHalf (s.getReg .x17)).getD j 0#8) ∧
      (∀ j < 2, t.getByte (BitVec.ofNat 64 (hi+j)) = (fmtHalf (s.getReg .x16)).getD j 0#8) ∧
      (∀ a, a.toNat < lo ∨ lo+2 ≤ a.toNat → a.toNat < hi ∨ hi+2 ≤ a.toNat →
        t.getByte a = s.getByte a) ∧
      (∀ a, a ≠ alignToDword (BitVec.ofNat 64 lo) → a ≠ alignToDword (BitVec.ofNat 64 hi) →
        t.getMem a = s.getMem a) := by
  obtain ⟨u, hu, hup, hur, hu0, hu1, huo, hum⟩ := sh_step hfetchLow
    (by rw [hl,show signExtend12 0#12 = 0#64 from rfl,BitVec.add_zero])
    (by unfold MEMORY_BYTES at hfit; omega) hl2 rfl
  have hfh := hfetchHigh u hup
  obtain ⟨t, ht, htp, htr, ht0, ht1, hto, htm⟩ := sh_step hfh
    (by rw [hur,hl,show signExtend12 770#12 = 770#64 from rfl,hh,bv_ofNat_add])
    hfit hh2 (hur .x16)
  have hlo : ∀ j < 2, (BitVec.ofNat 64 (lo+j)).toNat = lo+j := fun j hj =>
    bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hfit; omega)
  have hhi : ∀ j < 2, (BitVec.ofNat 64 (hi+j)).toNat = hi+j := fun j hj =>
    bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hfit; omega)
  refine ⟨t, hu.trans ht, by rw [htp,hup,BitVec.add_assoc]; rfl, fun r => (htr r).trans (hur r),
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

private def footerCode := ((rodecCode 0#32).drop 26).take 3
shrincs_block footerSym := symRun {} footerCode 0x1000#64 4

theorem advancePair {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (s : MachineState) (lo : Nat)
    (hpc : s.pc = R + 104#64)
    (hl : s.getReg .x11 = BitVec.ofNat 64 lo) (hend : s.getReg .x12 = BitVec.ofNat 64 0xfffcfe)
    (hlo : lo+2 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 3 3 t ∧
      t.pc = (if lo+2 < 0xfffcfe then R + 68#64 else R + 116#64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (lo+2) ∧
      t.getReg .x16 = carryHigh (s.getReg .x16) ∧
      RegsPreserved [.x11,.x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hst := symRun_reloc footerSym (show allPcIndep footerCode = true from rfl)
    (CodeAt.sub hcode 26 3 (by change _ ≤ 44; decide)) s hpc (by simp [Result.obligs, footerSym.res, Oblig.all])
  set t := footerSym.res.st.toState s
    (footerSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4*26)) - 0x1000#64)) with ht
  refine ⟨t, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [footerSym.res,E.eval,CmpOp.eval,BinOp.eval,hl,hend,bv_ofNat_add]
    have eq : BitVec.ult (BitVec.ofNat 64 (lo+2)) (BitVec.ofNat 64 0xfffcfe) = decide (lo+2 < 0xfffcfe) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hlo; omega),
          bv_ofNat_toNat_of_lt (by decide : 0xfffcfe < 2^64)]
    by_cases h : lo+2 < 0xfffcfe <;> simp [eq,h] <;> bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [footerSym.res,RegFile.get,E.eval,BinOp.eval,hl,bv_ofNat_add]
  · rw [ht, SymState.toState_getReg]
    simp [footerSym.res,RegFile.get,E.eval,BinOp.eval,carryHigh]
  · exact SymState.regsPreserved (show regFilePreserved [.x11,.x16] footerSym.res.st.regs = true from rfl) s _
  · exact SymState.memEq_of_nil (show footerSym.res.st.mem = [] from rfl) s _

private theorem emitPair {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (s : MachineState) (lo hi : Nat)
    (hpc : s.pc = R + 96#64)
    (hl : s.getReg .x11 = BitVec.ofNat 64 lo) (hend : s.getReg .x12 = BitVec.ofNat 64 0xfffcfe) (hh : hi = lo + 770)
    (hhi : hi+2 ≤ MEMORY_BYTES)
    (hl2 : lo % 2 = 0) (hh2 : hi % 2 = 0) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if lo+2 < 0xfffcfe then R + 68#64 else R + 116#64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (lo+2) ∧ t.getReg .x12 = BitVec.ofNat 64 0xfffcfe ∧
      t.getReg .x16 = carryHigh (s.getReg .x16) ∧
      (∀ j < 2, t.getByte (BitVec.ofNat 64 (lo+j)) = (fmtHalf (s.getReg .x17)).getD j 0#8) ∧
      (∀ j < 2, t.getByte (BitVec.ofNat 64 (hi+j)) = (fmtHalf (s.getReg .x16)).getD j 0#8) ∧
      (∀ a, a.toNat < lo ∨ lo+2 ≤ a.toNat → a.toNat < hi ∨ hi+2 ≤ a.toNat →
        t.getByte a = s.getByte a) ∧
      (∀ a, a ≠ alignToDword (BitVec.ofNat 64 lo) → a ≠ alignToDword (BitVec.ofNat 64 hi) →
        t.getMem a = s.getMem a) ∧
      RegsPreserved [.x11,.x16] s t := by
  have hlow := atWord hcode (i := 24) (word := 0x01159023#32) rfl rfl hpc
  have hhigh (u : MachineState) (hu : u.pc = s.pc+4#64) :
      fetch image u = some (.base (.SH .x11 .x16 770#12)) :=
    atWord hcode (i := 25) (word := 0x31059123#32) rfl rfl (by rw [hu,hpc,BitVec.add_assoc]; rfl)
  obtain ⟨v, hv, hvp, hvr, hvlo, hvhi, hvo, hvm⟩ :=
    writePairAt s lo hi hlow hhigh hl hh hhi hl2 hh2
  have hvpc : v.pc = R + 104#64 := by rw [hvp,hpc,BitVec.add_assoc]; rfl
  obtain ⟨t, ht, htp, htlo, ht16, htr, htm⟩ := advancePair hcode v lo
      hvpc ((hvr .x11).trans hl) ((hvr .x12).trans hend) (by omega)
  refine ⟨t, hv.trans ht, htp, htlo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htr .x12 (by decide), hvr, hend]
  · rw [ht16,hvr]
  · intro j hj; rw [getByte_of_memEq htm, hvlo j hj]
  · intro j hj; rw [getByte_of_memEq htm, hvhi j hj]
  · intro a h0 h1; rw [getByte_of_memEq htm, hvo a h0 h1]
  · intro a h0 h1; rw [htm, hvm a h0 h1]
  · intro r hr; rw [htr r hr,hvr]

private def repeatFirstCode := ((rodecCode 0#32).drop 37).take 2
shrincs_block repeatFirstSym := symRun {} repeatFirstCode 0x1000#64 3

private def repeatSecondCode := ((rodecCode 0#32).drop 41).take 2
shrincs_block repeatSecondSym := symRun {} repeatSecondCode 0x1000#64 3

private theorem prepareRepeat {image : Image} {R : Word} {exitWord : BitVec 32}
    (hcode : CodeAt image R (rodecCode exitWord)) (s : MachineState) (lo hi : Nat) (b : Byte)
    (hpc : s.pc = R + 148#64) (hb : s.getReg .x14 = b.zeroExtend 64)
    (hlo : s.getReg .x11 = BitVec.ofNat 64 lo) (hh : hi = lo + 770)
    (hhi : hi+4 ≤ MEMORY_BYTES) (hl2 : lo % 2 = 0) (hh2 : hi % 2 = 0) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = R + 96#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (lo+2) ∧
      t.getReg .x16 = nextHigh (nextHigh (s.getReg .x16) (repeatByte b)) (repeatByte b) ∧
      (∀ j < 2, t.getByte (BitVec.ofNat 64 (lo+j)) = (fmtHalf (s.getReg .x17)).getD j 0#8) ∧
      (∀ j < 2, t.getByte (BitVec.ofNat 64 (hi+j)) = (fmtHalf (nextHigh (s.getReg .x16) (repeatByte b))).getD j 0#8) ∧
      (∀ a, a.toNat < lo ∨ lo+2 ≤ a.toNat → a.toNat < hi ∨ hi+2 ≤ a.toNat → t.getByte a = s.getByte a) ∧
      (∀ a, a ≠ alignToDword (BitVec.ofNat 64 lo) → a ≠ alignToDword (BitVec.ofNat 64 hi) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x11,.x14,.x16] s t := by
  have hf := symRun_reloc repeatFirstSym (show allPcIndep repeatFirstCode = true from rfl)
    (CodeAt.sub hcode 37 2 (by change _ ≤ 44; decide)) s hpc
    (by simp [Result.obligs,repeatFirstSym.res,Oblig.all])
  set u := repeatFirstSym.res.st.toState s
    (repeatFirstSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4*37)) - 0x1000#64)) with hu
  have hupc : u.pc = R + 156#64 := by
    rw [hu,SymState.toState_pc]; simp only [repeatFirstSym.res,E.eval]; bv_omega
  have huR : RegsPreserved [.x14,.x16] s u := SymState.regsPreserved
    (show regFilePreserved [.x14,.x16] repeatFirstSym.res.st.regs = true from rfl) s _
  have hum := SymState.memEq_of_nil (show repeatFirstSym.res.st.mem = [] from rfl) s
    (repeatFirstSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4*37)) - 0x1000#64))
  have hu14 : u.getReg .x14 = repeatDelta b := by
    rw [hu,SymState.toState_getReg]
    simp [repeatFirstSym.res,RegFile.get,E.eval,BinOp.eval,hb,repeatDelta]
  have hu16 : u.getReg .x16 = nextHigh (s.getReg .x16) (repeatByte b) := by
    rw [hu,SymState.toState_getReg]
    simp [repeatFirstSym.res,RegFile.get,E.eval,BinOp.eval,hb,repeatDelta,nextHigh,(repeatByteDeltas b).2]
  have hlow := atWord hcode (i := 39) (word := 0x01159023#32) rfl rfl hupc
  have hhigh (v : MachineState) (hv : v.pc = u.pc+4#64) :
      fetch image v = some (.base (.SH .x11 .x16 770#12)) :=
    atWord hcode (i := 40) (word := 0x31059123#32) rfl rfl (by rw [hv,hupc,BitVec.add_assoc]; rfl)
  obtain ⟨v, hv, hvp, hvR, hvlo, hvhi, hvo, hvm⟩ :=
    writePairAt u lo hi hlow hhigh ((huR .x11 (by decide)).trans hlo) hh (by omega) hl2 hh2
  have hvpc : v.pc = R + 164#64 := by rw [hvp,hupc,BitVec.add_assoc]; rfl
  have ha := symRun_reloc repeatSecondSym (show allPcIndep repeatSecondCode = true from rfl)
    (CodeAt.sub hcode 41 2 (by change _ ≤ 44; decide)) v hvpc
    (by simp [Result.obligs,repeatSecondSym.res,Oblig.all])
  set w := repeatSecondSym.res.st.toState v
    (repeatSecondSym.res.pc.eval v + ((R + BitVec.ofNat 64 (4*41)) - 0x1000#64)) with hw
  have hwpc : w.pc = R + 172#64 := by
    rw [hw,SymState.toState_pc]; simp only [repeatSecondSym.res,E.eval]; bv_omega
  have hwR : RegsPreserved [.x11,.x16] v w := SymState.regsPreserved
    (show regFilePreserved [.x11,.x16] repeatSecondSym.res.st.regs = true from rfl) v _
  have hwm := SymState.memEq_of_nil (show repeatSecondSym.res.st.mem = [] from rfl) v
    (repeatSecondSym.res.pc.eval v + ((R + BitVec.ofNat 64 (4*41)) - 0x1000#64))
  have hj : fetch image w = some (.base (.JAL .x0 (BitVec.ofInt 21 (-76)))) :=
    atWord hcode (i := 43) (word := 0xfb5ff06f#32) rfl rfl hwpc
  have hstep := Steps.of_j hj
  set t := w.setPC (w.pc + signExtend21 (BitVec.ofInt 21 (-76))) with ht
  refine ⟨t, Steps.of_eq (((hf.trans hv).trans ha).trans hstep) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change w.pc + signExtend21 (BitVec.ofInt 21 (-76)) = _
    rw [hwpc,BitVec.add_assoc]; rfl
  · rw [ht,MachineState.getReg_setPC,hw,SymState.toState_getReg]
    simp only [repeatSecondSym.res,RegFile.get,E.eval,BinOp.eval,hvR,huR .x11 (by decide),hlo,bv_ofNat_add]
  · rw [ht,MachineState.getReg_setPC,hw,SymState.toState_getReg]
    simp [repeatSecondSym.res,RegFile.get,E.eval,BinOp.eval,hvR,hu16,hu14,nextHigh,(repeatByteDeltas b).2]
  · intro j hj; rw [ht,getByte_of_memEq (fun _ => MachineState.getMem_setPC),getByte_of_memEq hwm,hvlo j hj,huR .x17 (by decide)]
  · intro j hj; rw [ht,getByte_of_memEq (fun _ => MachineState.getMem_setPC),getByte_of_memEq hwm,hvhi j hj,hu16]
  · intro a h0 h1
    rw [ht,getByte_of_memEq (fun _ => MachineState.getMem_setPC),getByte_of_memEq hwm,hvo a h0 h1,getByte_of_memEq hum]
  · intro a h0 h1; rw [ht,MachineState.getMem_setPC,hwm,hvm a h0 h1,hum]
  · intro r hr; rw [ht,MachineState.getReg_setPC,hwR r (by simp_all),hvR,huR r (by simp_all)]

def tokenLow (a : Word) (b : Byte) : Word := if isTailRepeat b then a else a + lowDelta b

def tokenHigh (a : Word) (b : Byte) : Word :=
  if isTailRepeat b then carryHigh (nextHigh (nextHigh a (repeatByte b)) (repeatByte b))
  else carryHigh (nextHigh a b)

private theorem wordBelowTail {a : Word} {addr : Nat}
    (ha : a.toNat < 0xfff9d8) (hl : 0xfff9d8 ≤ addr) (hh : addr < MEMORY_BYTES) :
    a ≠ alignToDword (BitVec.ofNat 64 addr) := by
  intro h
  rw [h,alignToDword_toNat,bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hh; omega)] at ha
  omega

private theorem stepTail {image : Image} {R : Word} {exitWord : BitVec 32}
    (hcode : CodeAt image R (rodecCode exitWord)) (s : MachineState)
    (lo hi src : Nat) (b : Byte)
    (hpc : s.pc = R + 68#64)
    (hl : s.getReg .x11 = BitVec.ofNat 64 lo) (hend : s.getReg .x12 = BitVec.ofNat 64 0xfffcfe)
    (hh : hi = lo+770) (hlo : 0xfff9d8 ≤ lo)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 src) (h9 : s.getReg .x13 = 9#64)
    (h224 : s.getReg .x18 = 224#64)
    (hb : s.getByte (BitVec.ofNat 64 src) = b) (hs : src < MEMORY_BYTES)
    (hf : hi + 2*(expandedToken b).length ≤ MEMORY_BYTES)
    (hc : isTailRepeat b = true →
      carryHigh (nextHigh (s.getReg .x16) (repeatByte b)) = nextHigh (s.getReg .x16) (repeatByte b))
    (hl2 : lo % 2 = 0) (hh2 : hi % 2 = 0) :
    ∃ t, Steps image s (if isTailRepeat b then 15 else 12) (if isTailRepeat b then 15 else 18) t ∧
      t.pc = (if lo+2*(expandedToken b).length < 0xfffcfe then R + 68#64 else R + 116#64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (lo+2*(expandedToken b).length) ∧
      t.getReg .x2 = BitVec.ofNat 64 (src+1) ∧
      t.getReg .x17 = tokenLow (s.getReg .x17) b ∧ t.getReg .x16 = tokenHigh (s.getReg .x16) b ∧
      (∀ j < 2*(expandedToken b).length, t.getByte (BitVec.ofNat 64 (lo+j)) =
        (lowBytes (s.getReg .x17) (expandedToken b)).getD j 0#8) ∧
      (∀ j < 2*(expandedToken b).length, t.getByte (BitVec.ofNat 64 (hi+j)) =
        (highBytes (s.getReg .x16) (expandedToken b)).getD j 0#8) ∧
      (∀ a, a.toNat < lo ∨ lo+2*(expandedToken b).length ≤ a.toNat →
        a.toNat < hi ∨ hi+2*(expandedToken b).length ≤ a.toNat → t.getByte a = s.getByte a) ∧
      (∀ a : Word, a.toNat < 0xfff9d8 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2,.x11,.x14,.x15,.x16,.x17] s t := by
  obtain ⟨u,hu,hupc,hu2,hu14,huR,hum⟩ := readToken hcode s src b hpc hsp h224 hb hs
  have hu11 := (huR .x11 (by decide)).trans hl
  have hu12 := (huR .x12 (by decide)).trans hend
  have hu16 := huR .x16 (by decide)
  have hu17 := huR .x17 (by decide)
  cases hrep : isTailRepeat b
  · simp only [expandedToken,hrep,Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil] at hf
    obtain ⟨v,hv,hvpc,hv17,hv16,hvR,hvm⟩ := prepareOrdinary hcode u b
      (by simpa [hrep] using hupc) hu14 ((huR .x13 (by decide)).trans h9)
    obtain ⟨t,ht,htpc,ht11,_,ht16,htlo,hthi,hto,htm,htR⟩ :=
      emitPair hcode v lo hi hvpc ((hvR .x11 (by decide)).trans hu11)
        ((hvR .x12 (by decide)).trans hu12) hh (by omega) hl2 hh2
    refine ⟨t, Steps.of_eq ((hu.trans hv).trans ht) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [expandedToken,hrep] using htpc
    · simpa [expandedToken,hrep] using ht11
    · rw [htR .x2 (by decide),hvR .x2 (by decide),hu2]
    · rw [htR .x17 (by decide),hv17,hu17]; simp [tokenLow,hrep]
    · rw [ht16,hv16,hu16]; simp [tokenHigh,hrep]
    · intro j hj
      rw [htlo j (by simpa [expandedToken,hrep] using hj),hv17,hu17]
      simp [expandedToken,hrep,lowBytes]
    · intro j hj
      rw [hthi j (by simpa [expandedToken,hrep] using hj),hv16,hu16]
      simp [expandedToken,hrep,highBytes]
    · intro a ha hb
      rw [hto a (by simpa [expandedToken,hrep] using ha) (by simpa [expandedToken,hrep] using hb),
        getByte_of_memEq hvm,getByte_of_memEq hum]
    · intro a ha
      rw [htm a (wordBelowTail ha hlo (by omega)) (wordBelowTail ha (by omega) (by omega)),hvm,hum]
    · intro r hr
      rw [htR r (by simp_all),hvR r (by simp_all),huR r (by simp_all)]
  · simp only [expandedToken,hrep,↓reduceIte,List.length_cons,List.length_nil] at hf
    have hsCarry := hc hrep
    obtain ⟨v,hv,hvpc,hv11,hv16,hvLo,hvHi,hvo,hvm,hvR⟩ :=
      prepareRepeat hcode u lo hi b (by simpa [hrep] using hupc) hu14 hu11 hh (by omega) hl2 hh2
    obtain ⟨t,ht,htpc,ht11,_,ht16,htlo,hthi,hto,htm,htR⟩ :=
      emitPair hcode v (lo+2) (hi+2) hvpc hv11 ((hvR .x12 (by decide)).trans hu12)
        (by omega) (by omega) (by omega) (by omega)
    have hloMem : lo+2 < 2^64 := by unfold MEMORY_BYTES at hf; omega
    have hhiMem : hi+2 < 2^64 := by unfold MEMORY_BYTES at hf; omega
    have htL : t.getReg .x17 = s.getReg .x17 := by rw [htR .x17 (by decide),hvR .x17 (by decide),hu17]
    have hfL : ∀ j < 2, t.getByte (BitVec.ofNat 64 (lo+j)) = (fmtHalf (s.getReg .x17)).getD j 0#8 := by
      intro j hj
      rw [hto _ (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),hvLo j hj,hu17]
    have hfH : ∀ j < 2, t.getByte (BitVec.ofNat 64 (hi+j)) =
        (fmtHalf (nextHigh (s.getReg .x16) (repeatByte b))).getD j 0#8 := by
      intro j hj
      rw [hto _ (by right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),hvHi j hj,hu16]
    refine ⟨t, Steps.of_eq ((hu.trans hv).trans ht) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [expandedToken,hrep,Nat.add_assoc] using htpc
    · simpa [expandedToken,hrep,Nat.add_assoc] using ht11
    · rw [htR .x2 (by decide),hvR .x2 (by decide),hu2]
    · simpa [tokenLow,hrep] using htL
    · rw [ht16,hv16,hu16]; simp [tokenHigh,hrep]
    · intro j hj
      have hj4 : j < 4 := by simpa [expandedToken,hrep] using hj
      interval_cases j
      · simpa [expandedToken,hrep,lowBytes,(repeatByteDeltas b).1,fmtHalf] using hfL 0 (by decide)
      · simpa [expandedToken,hrep,lowBytes,(repeatByteDeltas b).1,fmtHalf] using hfL 1 (by decide)
      · simpa [expandedToken,hrep,lowBytes,(repeatByteDeltas b).1,fmtHalf,hvR .x17 (by decide),hu17]
          using htlo 0 (by decide)
      · simpa [expandedToken,hrep,lowBytes,(repeatByteDeltas b).1,fmtHalf,hvR .x17 (by decide),hu17]
          using htlo 1 (by decide)
    · intro j hj
      have hj4 : j < 4 := by simpa [expandedToken,hrep] using hj
      interval_cases j
      · simpa [expandedToken,hrep,highBytes,fmtHalf] using hfH 0 (by decide)
      · simpa [expandedToken,hrep,highBytes,fmtHalf] using hfH 1 (by decide)
      · simpa [expandedToken,hrep,highBytes,fmtHalf,hv16,hu16,hsCarry]
          using hthi 0 (by decide)
      · simpa [expandedToken,hrep,highBytes,fmtHalf,hv16,hu16,hsCarry]
          using hthi 1 (by decide)
    · intro a ha hb
      simp [expandedToken,hrep] at ha hb
      rw [hto a (by omega) (by omega),hvo a (by omega) (by omega),getByte_of_memEq hum]
    · intro a ha
      rw [htm a (wordBelowTail ha (by omega) (by omega)) (wordBelowTail ha (by omega) (by omega)),
        hvm a (wordBelowTail ha hlo (by omega)) (wordBelowTail ha (by omega) (by omega)),hum]
    · intro r hr
      rw [htR r (by simp_all),hvR r (by simp_all),huR r (by simp_all)]

private theorem lowBytesLength (a : Word) (l : List Byte) : (lowBytes a l).length = 2*l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [lowBytes,List.length_append,ih,fmtHalf,List.length_cons,List.length_nil]
    omega

private theorem highBytesLength (a : Word) (l : List Byte) : (highBytes a l).length = 2*l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [highBytes,List.length_append,ih,fmtHalf,List.length_cons,List.length_nil]
    omega

private theorem lowTokenAppend (a : Word) (b : Byte) (l : List Byte) :
    lowBytes a (expandedToken b ++ l) = lowBytes a (expandedToken b) ++ lowBytes (tokenLow a b) l := by
  cases h : isTailRepeat b <;> simp [expandedToken,h,lowBytes,tokenLow,(repeatByteDeltas b).1,List.append_assoc]

private theorem highTokenAppend (a : Word) (b : Byte) (l : List Byte)
    (hc : isTailRepeat b = true → carryHigh (nextHigh a (repeatByte b)) = nextHigh a (repeatByte b)) :
    highBytes a (expandedToken b ++ l) = highBytes a (expandedToken b) ++ highBytes (tokenHigh a b) l := by
  cases h : isTailRepeat b
  · simp [expandedToken,h,highBytes,tokenHigh,List.append_assoc]
  · simp [expandedToken,h,highBytes,tokenHigh,hc h,List.append_assoc]

theorem rebuildTail {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord)) :
    ∀ (l : List Byte) (i k : Nat) (s : MachineState),
      i+l.length = 360 → k+(expandedTail l).length = 403 → l ≠ [] →
      s.pc = R + 68#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffe98+i) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfff9d8+2*k) →
      s.getReg .x12 = BitVec.ofNat 64 0xfffcfe →
      s.getReg .x13 = 9#64 → s.getReg .x18 = 224#64 →
      tailSafe (s.getReg .x16) l = true →
      (∀ j < l.length, s.getByte (BitVec.ofNat 64 (0xfffe98+i+j)) = l.getD j 0#8) →
      ∃ t, Steps image s (tailSteps l) (tailCycles l) t ∧
        t.pc = R + 116#64 ∧ t.getReg .x11 = BitVec.ofNat 64 0xfffcfe ∧
        (∀ j < 2*(expandedTail l).length, t.getByte (BitVec.ofNat 64 (0xfff9d8+2*k+j)) =
          (lowBytes (s.getReg .x17) (expandedTail l)).getD j 0#8) ∧
        (∀ j < 2*(expandedTail l).length, 36 ≤ 2*k+j →
          t.getByte (BitVec.ofNat 64 (0xfffcda+2*k+j)) =
          (highBytes (s.getReg .x16) (expandedTail l)).getD j 0#8) ∧
        (∀ a : Word, a.toNat < 0xfff9d8+2*k ∨
          (0xfffcfe ≤ a.toNat ∧ a.toNat < 0xfffcda+2*k) → t.getByte a = s.getByte a) ∧
        (∀ a : Word, a.toNat < 0xfff9d8 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2,.x11,.x14,.x15,.x16,.x17] s t := by
  intro l
  induction l with
  | nil => intro i k s _ _ hne; exact absurd rfl hne
  | cons b rest ih =>
    intro i k s hi hk _ hpc hsp hlo hend h9 h224 hSafe hbytes
    let n := (expandedToken b).length
    have hinput : i + (rest.length+1) = 360 := hi
    have houtput : k + (n+(expandedTail rest).length) = 403 := by
      simpa only [expandedTail,List.length_append,n] using hk
    have hge := expandedTail_ge rest
    have hlenPos : 0 < n := by
      change 0 < (expandedToken b).length
      rw [tailTokenLength]
      split <;> decide
    have hg : isTailRepeat b = true →
        carryHigh (nextHigh (s.getReg .x16) (repeatByte b)) = nextHigh (s.getReg .x16) (repeatByte b) := by
      intro hb
      simpa [tailSafe,hb] using (Bool.and_eq_true_iff.mp (show
        (carryHigh (nextHigh (s.getReg .x16) (repeatByte b)) == nextHigh (s.getReg .x16) (repeatByte b)) &&
        tailSafe (carryHigh (nextHigh (nextHigh (s.getReg .x16) (repeatByte b)) (repeatByte b))) rest = true
        from by simpa [tailSafe,hb] using hSafe)).1
    have hSafeRest : tailSafe (tokenHigh (s.getReg .x16) b) rest = true := by
      cases hb : isTailRepeat b <;> simp [tailSafe,hb,tokenHigh] at hSafe ⊢
      · exact hSafe
      · exact hSafe.2
    have hb : s.getByte (BitVec.ofNat 64 (0xfffe98+i)) = b := by
      simpa using hbytes 0 (Nat.succ_pos _)
    obtain ⟨u,hu,hup,hu11,hu2,hu17,hu16,hulo,huhi,huo,hum,hur⟩ :=
      stepTail hcode s (0xfff9d8+2*k) (0xfffcda+2*k) (0xfffe98+i) b hpc hlo hend
        (by omega) (by omega) hsp h9 h224 hb (by unfold MEMORY_BYTES; omega)
        (by change 0xfffcda+2*k+2*n ≤ MEMORY_BYTES; unfold MEMORY_BYTES; omega)
        hg (by omega) (by omega)
    have frame : ∀ a : Word, a.toNat < 0xfff9d8+2*k ∨
        (0xfffcfe ≤ a.toNat ∧ a.toNat < 0xfffcda+2*k) → u.getByte a = s.getByte a := by
      intro a ha
      apply huo a <;> change _ ∨ _ ≤ _
      · omega
      · omega
    by_cases hnil : rest = []
    · subst rest
      have hk' : k+n = 403 := by simpa [expandedTail] using houtput
      refine ⟨u, Steps.of_eq hu (by simp [tailSteps]) (by simp [tailCycles]), ?_, ?_, ?_, ?_, frame, hum, hur⟩
      · rw [hup]
        exact if_neg (by change ¬ 0xfff9d8+2*k+2*n < 0xfffcfe; omega)
      · rw [hu11]
        congr 1
        change 0xfff9d8+2*k+2*n = _
        omega
      · simpa [expandedTail] using hulo
      · intro j hj _
        simpa [expandedTail] using huhi j (by simpa [expandedTail] using hj)
    · have hrestLen : 0 < rest.length := List.length_pos_iff_ne_nil.mpr hnil
      have hup' : u.pc = R + 68#64 := by
        rw [hup, if_pos (by change 0xfff9d8+2*k+2*n < 0xfffcfe; omega)]
      have hremainBytes : ∀ j < rest.length, u.getByte (BitVec.ofNat 64 (0xfffe98+(i+1)+j)) = rest.getD j 0#8 := by
        intro j hj
        rw [show 0xfffe98+(i+1)+j = 0xfffe98+i+(j+1) by omega, huo _]
        · exact hbytes (j+1) (Nat.succ_lt_succ hj)
        · right; rw [bv_ofNat_toNat_of_lt (by omega)]; change 0xfff9d8+2*k+2*n ≤ _; omega
        · right; rw [bv_ofNat_toNat_of_lt (by omega)]; change 0xfffcda+2*k+2*n ≤ _; omega
      obtain ⟨t,ht,htpc,ht11,htlo,hthi,htframe,htmem,htr⟩ :=
        ih (i+1) (k+n) u (by omega) (by omega) hnil hup'
          (by rw [hu2,Nat.add_assoc])
          (by rw [hu11]; congr 1; change 0xfff9d8+2*k+2*n = _; omega)
          ((hur .x12 (by decide)).trans hend) ((hur .x13 (by decide)).trans h9)
          ((hur .x18 (by decide)).trans h224) (by rw [hu16]; exact hSafeRest) hremainBytes
      refine ⟨t, Steps.of_eq (hu.trans ht) (by simp [tailSteps]) (by simp [tailCycles]), htpc, ht11, ?_, ?_, ?_,
        fun a ha => (htmem a ha).trans (hum a ha), hur.trans htr (fun _ h => h) (fun _ h => h)⟩
      · intro j hj
        have hj' : j < 2*(n+(expandedTail rest).length) := by simpa only [expandedTail,List.length_append,n] using hj
        rw [expandedTail,lowTokenAppend,List.getD_eq_getElem?_getD]
        by_cases hsmall : j < 2*n
        · rw [List.getElem?_append_left (by rwa [lowBytesLength])]
          rw [htframe _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
          exact hulo j hsmall
        · have hw := htlo (j-2*n) (by omega)
          rw [hu17, show 0xfff9d8+2*(k+n)+(j-2*n) = 0xfff9d8+2*k+j by omega] at hw
          rwa [List.getElem?_append_right (by rw [lowBytesLength]; omega), lowBytesLength, ← List.getD_eq_getElem?_getD]
      · intro j hj h36
        have hj' : j < 2*(n+(expandedTail rest).length) := by simpa only [expandedTail,List.length_append,n] using hj
        rw [expandedTail,highTokenAppend _ _ _ hg,List.getD_eq_getElem?_getD]
        by_cases hsmall : j < 2*n
        · rw [List.getElem?_append_left (by rwa [highBytesLength])]
          rw [htframe _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
          exact huhi j hsmall
        · have hw := hthi (j-2*n) (by omega) (by omega)
          rw [hu16, show 0xfffcda+2*(k+n)+(j-2*n) = 0xfffcda+2*k+j by omega] at hw
          rwa [List.getElem?_append_right (by rw [highBytesLength]; omega), highBytesLength, ← List.getD_eq_getElem?_getD]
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
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffd40#64) (h16 : s.getReg .x16 = 0#64)
    (h17 : s.getReg .x17 = 0#64) (hleb : LebAt s) :
    ∃ t, Steps image s 7443 10299 t ∧ t.pc = R + 120#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff5c0 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19] s t := by
  -- `addi a1, sp, -1840; addi a3, sp, -792`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 3 (by change _ ≤ 44; decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 12#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x11, .x13, .x19] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 0xfff9d8 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  -- the dword stream
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2_11, hs2w, hs2tail, hs2m, hregL⟩ := rd_loop hcode 130 0 s1 rfl hs1pc
    (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_11 hs1_13 (by rw [hs1, SymState.toState_getReg]; rfl) (fun k hk => absurd hk (Nat.not_lt_zero k))
    (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i h2)

  have hstQ := symRun_reloc tailInitSym (show allPcIndep tailInitCode = true from rfl)
    (CodeAt.sub hcode 14 3 (by change _ ≤ 44; decide)) s2 hs2pc (by simp [Result.obligs, tailInitSym.res, Oblig.all])
  set q := tailInitSym.res.st.toState s2
    (tailInitSym.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4*14)) - 0x1000#64)) with hq
  have hqpc : q.pc = R + 68#64 := by
    rw [hq, SymState.toState_pc]; simp only [tailInitSym.res,E.eval]; bv_omega
  have hqR : RegsPreserved [.x12,.x13,.x18] s2 q :=
    SymState.regsPreserved (show regFilePreserved [.x12,.x13,.x18] tailInitSym.res.st.regs = true from rfl) s2 _
  have hqm : ∀ a, q.getMem a = s2.getMem a :=
    SymState.memEq_of_nil (show tailInitSym.res.st.mem = [] from rfl) s2 _
  have hq2 : q.getReg .x2 = BitVec.ofNat 64 0xfffe98 := by
    rw [hqR .x2 (by decide), hs2_2]
  have hq11 : q.getReg .x11 = BitVec.ofNat 64 0xfff9d8 := by
    rw [hqR .x11 (by decide), hs2_11]
  have hq17 : q.getReg .x17 = 0#64 :=
    (hqR .x17 (by decide)).trans
      ((hregL .x17 (by decide)).trans ((hregP .x17 (by decide)).trans h17))
  have hq13 : q.getReg .x13 = 9#64 := by
    rw [hq, SymState.toState_getReg]; rfl
  have hq16 : q.getReg .x16 = 0#64 :=
    (hqR .x16 (by decide)).trans
      ((hregL .x16 (by decide)).trans ((hregP .x16 (by decide)).trans h16))
  have hq12 : q.getReg .x12 = BitVec.ofNat 64 0xfffcfe := by
    rw [hq, SymState.toState_getReg]
    simp only [tailInitSym.res,RegFile.get,E.eval,BinOp.eval,hs2_11]; rfl
  have hq18 : q.getReg .x18 = 224#64 := by
    rw [hq, SymState.toState_getReg]; rfl
  have input : ∀ i < packedTail.length,
      q.getByte (BitVec.ofNat 64 (0xfffe98+i)) = packedTail.getD i 0#8 := by
    intro i hi
    rw [tail_length] at hi
    rw [getByte_of_memEq hqm, show 0xfffe98+i = 0xfffd40+(344+i) by omega,
        hs2tail (344+i) (by omega) (by omega)]
    simp only [packedTail, List.getD_eq_getElem?_getD, List.getElem?_drop]
  obtain ⟨s3, hstI, hs3pc, hs3_11, hs3lo, hs3hi, _, hs3m, hregI⟩ :=
    rebuildTail hcode packedTail 0 0 q (by rw [tail_length]) (by rw [expanded_length]) (by decide)
      hqpc hq2 hq11 hq12 hq13 hq18 (by rw [hq16]; exact tail_safe) input
  have hstX := symRun_reloc rdSymX rdIndepX (CodeAt.sub hcode 29 1 (by change _ ≤ 44; decide)) s3
    hs3pc (by simp [Result.obligs, rdSymX.res, Oblig.all])
  set t := rdSymX.res.st.toState s3 (rdSymX.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4*29)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s3 t := SymState.regsPreserved rdPresX s3 _
  have hmemX : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilX s3 _
  refine ⟨t, Steps.of_eq ((((hstP.trans hstL).trans hstQ).trans hstI).trans hstX)
    (by simp [rdSymP.res, tailInitSym.res, rdSymX.res, head_steps, steps_exact])
    (by simp [rdSymP.res, tailInitSym.res, rdSymX.res, head_cycles, cycles_exact]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res,E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymX.res,RegFile.get,E.eval,BinOp.eval,hs3_11]; rfl
  · refine rodataAt_of_words (fun k hk => ?_) (fun j hj => ?_)
    · rw [hmemX, hs3m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hqm]
      exact hs2w k hk
    · rw [getByte_of_memEq hmemX]
      by_cases hs : j < 806
      · have h := hs3lo j (by rw [expanded_length]; omega)
        rw [hq17,exact_low] at h
        simpa [List.getD_eq_getElem?_getD,List.getElem?_take,hs] using h
      · let i := j-770
        have h := hs3hi i (by rw [expanded_length]; dsimp [i]; omega) (by dsimp [i]; omega)
        rw [hq16] at h
        have hd : (highBytes 0#64 (expandedTail packedTail)).getD i 0#8 =
            ((highBytes 0#64 (expandedTail packedTail)).drop 36).getD (j-806) 0#8 := by
          simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
          dsimp [i]; rw [show 36+(j-806)=j-770 by omega]
        rw [hd,exact_high,show 0xfffcda+2*0+i=0xfff9d8+j by dsimp [i]; omega] at h
        simp only [List.getD_eq_getElem?_getD,List.getElem?_drop] at h ⊢
        rw [show 1854+(j-806)=1048+j by omega] at h
        exact h
  · intro a ha
    rw [hmemX,hs3m a (by omega),hqm,hs2m a ha,hmemP]
  · intro r hr
    rw [hregX r (by intro h; apply hr; simp at h ⊢; tauto),
        hregI r (by intro h; apply hr; simp at h ⊢; tauto),
        hqR r (by intro h; apply hr; simp at h ⊢; tauto),
        hregL r (by intro h; apply hr; simp at h ⊢; tauto),
        hregP r (by intro h; apply hr; simp at h ⊢; tauto)]

/-- The entry `jal ra, rodec`, the decoder, and its tail `j callee` (`7445` steps and `10301` cycles): the state the
original entry call would reach from a machine holding the table, with `ra`, `sp = DATA_BASE`,
`RodataAt`, and memory below `DATA_BASE` unchanged. -/
theorem rd_call {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x1 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 120#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = 0xfffd40#64) (h16 : s.getReg .x16 = 0#64)
    (h17 : s.getReg .x17 = 0#64) (hleb : LebAt s) :
    ∃ t, Steps image s 7445 10301 t ∧ t.pc = R + 120#64 + signExtend21 offT ∧
      t.getReg .x1 = s.pc + 4#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff5c0 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19] s t := by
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

theorem codeAt_SG_rodec : CodeAt signImage 0x3520#64 (rodecCode 0xa90fe06f#32) := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2376).take 44 = rodecCode 0xa90fe06f#32 := by decide +kernel
  exact h ▸ List.take_prefix 44 (signImage.code.drop 2376)

/-- `j build_l3_heap` (`0x1828`). -/
theorem codeAt_SG_rodecTail : CodeAt signImage 0x3598#64 [0xa90fe06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2406).take 1 = [0xa90fe06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2406)

theorem codeAt_VF_rodec : CodeAt verifyImage 0x2918#64 (rodecCode 0xb3cff06f#32) := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1606).take 44 = rodecCode 0xb3cff06f#32 := by decide +kernel
  exact h ▸ List.take_prefix 44 (verifyImage.code.drop 1606)

theorem codeAt_VF_rodecTail : CodeAt verifyImage 0x2990#64 [0xb3cff06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1636).take 1 = [0xb3cff06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1636)


end ShrincsGolfCandidate.M167_2832.Machine.Rodec
