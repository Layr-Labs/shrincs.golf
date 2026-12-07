import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` start-up rodata decoder (`rodec`)

`signImage` and `verifyImage` carry `lebBytes` (768 bytes) instead of the 2,272-byte table
`rodataBytes`:

* a 460-byte stream for the first 1,040 table bytes (130 dwords): per dword, its value as big-endian
  7-bit groups, bit 7 set on every byte but the last (dword `0` starts with `0x80` padding), then
  one `0x00` byte, a 131st dword whose only purpose is to leave `a2 = a5 = 0`;
* 95 bytes for entries `0 .. 189` of the first cumulative `u16` table (`T0`, 403 entries at
  `+0x410`): two increments over the previous entry per byte, bits `0 .. 2` then bits `3 .. 5`;
* 213 bytes for entries `190 .. 402` of `T0` and the 213 entries of the second cumulative table
  (`TM`, at `+0x736`): the `T0` increment in bits `0 .. 2`, the `TM` increment in bits `3 .. 7`.

Its `dataBase` (and initial `sp`) is `0xfffd00`. The entry call goes to `rodec`, appended after the
last word, which expands the three parts in place into the table at `DATA_BASE = 0xfff720`, leaves
`sp = DATA_BASE` and tail-jumps to the original callee. From there the original proofs apply
(`RodataAt`).

```
rodec:    addi a1, sp, -1086     # a1 = DATA_BASE + 418
          addi a3, sp, -38       # a3 = a1 + 8 * 131
rodec_dw: li   a2, 0
rodec_b:  lb   a4, 0(sp)
          addi sp, sp, 1
          andi a5, a4, 127
          slli a2, a2, 7
          or   a2, a2, a5
          bltz a4, rodec_b
          sd   a2, -418(a1)
          addi a1, a1, 8
          bltu a1, a3, rodec_dw
          addi a3, a3, 380       # a3 = TM
pair:     lbu  a4, 0(sp)
          addi sp, sp, 1
          andi a6, a4, 7
          add  a2, a2, a6
          sh   a2, -426(a1)      # T0[2j]
          srli a4, a4, 3
          add  a2, a2, a4
          sh   a2, -424(a1)      # T0[2j + 1]
          addi a1, a1, 4
          bltu a1, a3, pair
inc:      lbu  a4, 0(sp)
          addi sp, sp, 1
          andi a6, a4, 7
          add  a2, a2, a6
          sh   a2, -426(a1)      # T0[190 + k]
          srli a4, a4, 3
          add  a5, a5, a4
          sh   a5, 0(a1)         # TM[k]
          addi a1, a1, 2
          bltu a1, sp, inc
          addi sp, a3, -1846     # sp = DATA_BASE
          j    <callee>
```
The dword stage writes below `0xfffb38` and the pair stage below `0xfffcac`, under the whole image
data. In the last stage byte `k` is read at `0xffff2b + k`; its `T0` entry lands below `TM` and its
`TM` entry at `0xfffe56 + 2 * k`, at or below the byte just read. The `TM` write pointer passes the
read pointer exactly after the last entry, which is the exit test. Cost:
`2 + 4 * 131 + 6 * 460 + 1 + 10 * 95 + 10 * 213 + 1 = 6368` steps and cycles, plus the call and the
tail jump (`6370`).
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

/-- Stream offset of dword `d` (`lebOff 131 = 460`). -/
def lebOffs : List Nat := [
  0, 10, 12, 13, 14, 15, 17, 20, 23, 28, 38, 45, 55, 58, 59, 60, 62, 63, 65, 66,
  67, 68, 70, 73, 76, 81, 91, 98, 108, 111, 112, 113, 115, 116, 118, 119, 120, 121, 123, 126,
  129, 134, 144, 151, 161, 164, 165, 166, 168, 169, 171, 172, 173, 174, 176, 179, 183, 188, 198, 205,
  215, 218, 219, 220, 222, 230, 240, 245, 253, 255, 260, 263, 265, 272, 280, 288, 289, 298, 304, 305,
  306, 315, 321, 322, 323, 332, 335, 336, 337, 338, 339, 340, 341, 350, 354, 355, 356, 365, 368, 369,
  370, 375, 376, 377, 378, 379, 380, 381, 382, 391, 400, 407, 408, 417, 426, 431, 432, 433, 434, 435,
  436, 439, 442, 445, 449, 450, 452, 454, 456, 458, 459, 460
]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

theorem lebBytes_length : lebBytes.length = 768 := by decide +kernel

/-- The image data (stream, pair bytes, combined bytes) sits at `0xfffd00`, the image's `dataBase`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 768, s.getByte (BitVec.ofNat 64 (0xfffd00 + i)) = lebBytes.getD i 0#8

/-- Stream byte `j` as `lb` loads it. -/
def sbyte (j : Nat) : Word := (lebBytes.getD j 0#8).signExtend 64

/-- One `andi`/`slli`/`or` round. -/
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) ||| (sbyte j &&& 127#64)

/-- `accStep` over stream bytes `j .. j + n - 1`. -/
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- Value of stream dword `d`: the table dwords, then the clearing zero. -/
def dwVal (d : Nat) : Word := if d < 130 then rodataWord d else 0#64

theorem dwVal_lt {d : Nat} (h : d < 130) : dwVal d = rodataWord d := if_pos h

/-- Dword `d`: continuation bits and decoded value. -/
abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 460 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = true) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = false ∧
  accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d) = dwVal d

theorem dwOk_all : ∀ d < 131, DwOk d := by decide +kernel

theorem lebOff_130 : lebOff 130 = 459 := by decide
theorem lebOff_131 : lebOff 131 = 460 := by decide

/-- The last stream byte leaves `a5 = 0`. -/
theorem sbyte_459 : sbyte 459 &&& 127#64 = 0#64 := by decide +kernel

/-! ### Cumulative table data facts -/

/-- Bits `0 .. 2` of a packed byte: the increment of a `T0` entry. -/
def lo3 (b : Byte) : Word := b.zeroExtend 64 &&& 7#64

/-- The remaining bits: the increment of the byte's second entry. -/
def hi5 (b : Byte) : Word := b.zeroExtend 64 >>> 3

/-- The table bytes the `pair` loop writes for the bytes `l` from running value `acc`. -/
def pairOutL (acc : Word) : List Byte → List Byte
  | [] => []
  | b :: l => (acc + lo3 b).truncate 8 :: ((acc + lo3 b) >>> 8).truncate 8 ::
      (acc + lo3 b + hi5 b).truncate 8 :: ((acc + lo3 b + hi5 b) >>> 8).truncate 8 ::
      pairOutL (acc + lo3 b + hi5 b) l

/-- The running value after the pair bytes `l`. -/
def pairAcc (acc : Word) : List Byte → Word
  | [] => acc
  | b :: l => pairAcc (acc + lo3 b + hi5 b) l

/-- The `T0` bytes the `inc` loop writes for the bytes `l` from running value `acc`. -/
def incOutA (acc : Word) : List Byte → List Byte
  | [] => []
  | b :: l => (acc + lo3 b).truncate 8 :: ((acc + lo3 b) >>> 8).truncate 8 :: incOutA (acc + lo3 b) l

/-- The `TM` bytes the `inc` loop writes for the bytes `l` from running value `acc`. -/
def incOutB (acc : Word) : List Byte → List Byte
  | [] => []
  | b :: l => (acc + hi5 b).truncate 8 :: ((acc + hi5 b) >>> 8).truncate 8 :: incOutB (acc + hi5 b) l

/-- The 95 pair bytes (`T0[0 .. 189]`). -/
def pairBytes : List Byte := (lebBytes.drop 460).take 95

/-- The 213 combined bytes (`T0[190 .. 402]` and `TM`). -/
def combBytes : List Byte := lebBytes.drop 555

theorem pairBytes_length : pairBytes.length = 95 := by decide +kernel
theorem combBytes_length : combBytes.length = 213 := by decide +kernel

private theorem getD_drop (l : List Byte) (n i : Nat) : (l.drop n).getD i 0#8 = l.getD (n + i) 0#8 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem getD_drop_take (l : List Byte) (n m i : Nat) (hi : i < m) :
    ((l.drop n).take m).getD i 0#8 = l.getD (n + i) 0#8 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
    List.getElem?_drop]

/-- From cleared running values the three parts rebuild both cumulative tables. -/
theorem pair_ok : pairOutL 0#64 pairBytes = (rodataBytes.drop 1040).take 380 := by decide +kernel

theorem incA_ok : incOutA (pairAcc 0#64 pairBytes) combBytes = (rodataBytes.drop 1420).take 426 := by
  decide +kernel

theorem incB_ok : incOutB 0#64 combBytes = rodataBytes.drop 1846 := by decide +kernel

/-! ### Memory helpers -/

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfffd00 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfffd00#64 lebBytes) := by
  intro i hi
  have hlen := lebBytes_length
  have h := getByte_writeBytesAsWords_eq s 0xfffd00#64 lebBytes (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffd00#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffd00 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffd00) :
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

/-- A negative displacement `m` cancelling `c`. -/
private theorem ofNat_add_neg (a c : Nat) (m : Word) (hm : BitVec.ofNat 64 c + m = 0#64) :
    BitVec.ofNat 64 (a + c) + m = BitVec.ofNat 64 a := by
  rw [← bv_ofNat_add, BitVec.add_assoc, hm, BitVec.add_zero]

/-- `RodataAt` from the `130` decoded dwords and the `1232` rebuilt table bytes. -/
theorem rodataAt_of_words {t : MachineState}
    (h : ∀ k < 130, t.getMem (BitVec.ofNat 64 (0xfff720 + 8 * k)) = rodataWord k)
    (htail : ∀ j < 1232,
      t.getByte (BitVec.ofNat 64 (0xfffb30 + j)) = rodataBytes.getD (1040 + j) 0#8) : RodataAt t := by
  intro i hi
  by_cases hlo : i < 1040
  · have hb : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have h1 := getByte_aligned_eq t DATA_BASE (by rw [DATA_BASE_toNat]; decide) (i / 8) (i % 8) hb
      (by rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
    have haddr : BitVec.ofNat 64 (DATA_BASE.toNat + (8 * (i / 8) + i % 8)) = DATA_BASE + BitVec.ofNat 64 i := by
      rw [DATA_BASE_toNat, show 8 * (i / 8) + i % 8 = i by omega]
      exact (bv_ofNat_add _ _).symm
    have hw : DATA_BASE + BitVec.ofNat 64 (8 * (i / 8)) = BitVec.ofNat 64 (0xfff720 + 8 * (i / 8)) :=
      bv_ofNat_add _ _
    rw [haddr, hw, h (i / 8) (by omega)] at h1
    rw [h1]
    unfold rodataWord
    rw [extractByte_bytesToWordLE _ _ hb, List.getElem?_take_of_lt hb, List.getElem?_drop,
      List.getD_eq_getElem?_getD, show 8 * (i / 8) + i % 8 = i by omega]
    rfl
  · have h1 := htail (i - 1040) (by omega)
    rw [show 0xfffb30 + (i - 1040) = 0xfff720 + i by omega, show 1040 + (i - 1040) = i by omega] at h1
    rw [show DATA_BASE + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfff720 + i) from bv_ofNat_add _ _, h1]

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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
/-- A halfword replaces the same two bytes in each of the four aligned lanes. -/
private theorem store_words (w v : Word) (p : Nat) (hp : p = 0 ∨ p = 2 ∨ p = 4 ∨ p = 6) :
    replaceHalfword w (p / 2) (v.truncate 16) =
      replaceByte (replaceByte w p (v.truncate 8)) (p + 1) ((v >>> 8).truncate 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp only [replaceHalfword, replaceByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight] <;>
    (iterate 64 (
      cases i
      case zero => simp (config := { decide := true }) [BitVec.getLsbD, Nat.testBit]
      rename_i i)
     omega)

/-- On an even address the low and high bytes of `sh` update the same dword. -/
private theorem halfword_eq_bytes (s : MachineState) (v : Word) (A : Nat)
    (even : A % 2 = 0) (bound : A + 1 < 2 ^ 64) :
    s.setHalfword (BitVec.ofNat 64 A) (v.truncate 16) =
      (s.setByte (BitVec.ofNat 64 A) (v.truncate 8)).setByte (BitVec.ofNat 64 (A + 1))
        ((v >>> 8).truncate 8) := by
  let a := BitVec.ofNat 64 A
  let b := BitVec.ofNat 64 (A + 1)
  change s.setHalfword a _ = (s.setByte a _).setByte b _
  have ha : a.toNat = A := bv_ofNat_toNat_of_lt (by omega)
  have hb : b.toNat = A + 1 := bv_ofNat_toNat_of_lt bound
  have aligned : alignToDword b = alignToDword a := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, alignToDword_toNat, ha, hb]
    omega
  have offsets : byteOffset b = byteOffset a + 1 := by
    rw [byteOffset_eq, byteOffset_eq, ha, hb]; omega
  have positions : byteOffset a = 0 ∨ byteOffset a = 2 ∨ byteOffset a = 4 ∨ byteOffset a = 6 := by
    rw [byteOffset_eq, ha]; omega
  apply MachineState.ext' <;> try rfl
  funext addr
  simp only [MachineState.setHalfword, MachineState.setByte, aligned, MachineState.getMem,
    MachineState.setMem, offsets, beq_self_eq_true, if_true]
  by_cases same : addr = alignToDword a
  · simpa only [same, beq_self_eq_true, if_true] using store_words (s.mem (alignToDword a)) v _ positions
  · simp [same]

/-- Store the low two bytes of `v` at the even address `A`, with a bytewise frame. -/
private theorem sh_step {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    {A : Nat} {v : Word} (hf : fetch image s = some (.base (.SH rs1 rs2 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A) (heven : A % 2 = 0)
    (hlt : A + 2 ≤ MEMORY_BYTES) (hv : s.getReg rs2 = v) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      t.getByte (BitVec.ofNat 64 A) = v.truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (A + 1)) = (v >>> 8).truncate 8 ∧
      (∀ a : Word, a.toNat ≠ A → a.toNat ≠ A + 1 → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa.toNat < A - A % 8 → t.getMem wa = s.getMem wa) := by
  have small : A + 1 < 2 ^ 64 := by unfold MEMORY_BYTES at hlt; omega
  have valid : accessValid (s.getReg rs1 + signExtend12 off) 2 = true := by
    rw [hA]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact hlt
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact heven
  have step : ordinaryStep s (.base (.SH rs1 rs2 off)) =
      some ((s.setHalfword (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 16)).setPC
        (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, valid, execInstrBr]
  have run := Steps.step hf step (Steps.refl _)
  rw [hA, hv, halfword_eq_bytes s v A heven small] at run
  refine ⟨_, run, rfl, fun r => ?_, ?_, ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]; cases r <;> rfl
  · rw [getByte_of_memEq (fun _ => MachineState.getMem_setPC),
      getByte_setByte_ne _ _ _ _ (ofNat_ne (by omega) (by omega) (by omega)), getByte_setByte_eq]
  · rw [getByte_of_memEq (fun _ => MachineState.getMem_setPC), getByte_setByte_eq]
  · intro a h0 h1
    rw [getByte_of_memEq (fun _ => MachineState.getMem_setPC),
      getByte_setByte_ne _ _ _ _ (fun e => h1 (by rw [e]; exact bv_ofNat_toNat_of_lt (by omega))),
      getByte_setByte_ne _ _ _ _ (fun e => h0 (by rw [e]; exact bv_ofNat_toNat_of_lt (by omega)))]
  · intro wa hwa
    rw [MachineState.getMem_setPC, getMem_setByte_ne, getMem_setByte_ne] <;>
      intro eq <;> rw [eq, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at hwa <;> omega

/-! ### The `34` decoder words and their blocks -/

def rodecCode : List (BitVec 32) := [
  0xbc210593#32, 0xfda10693#32, 0x00000613#32, 0x00010703#32, 0x00110113#32, 0x07f77793#32,
  0x00761613#32, 0x00f66633#32, 0xfe0746e3#32, 0xe4c5bf23#32, 0x00858593#32, 0xfcd5eee3#32,
  0x17c68693#32, 0x00014703#32, 0x00110113#32, 0x00777813#32, 0x01060633#32, 0xe4c59b23#32,
  0x00375713#32, 0x00e60633#32, 0xe4c59c23#32, 0x00458593#32, 0xfcd5eee3#32, 0x00014703#32,
  0x00110113#32, 0x00777813#32, 0x01060633#32, 0xe4c59b23#32, 0x00375713#32, 0x00e787b3#32,
  0x00f59023#32, 0x00258593#32, 0xfc25eee3#32, 0x8ca68113#32
]

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 2
private def rdBlkD : List (BitVec 32) := (rodecCode.drop 2).take 1
private def rdBlkB : List (BitVec 32) := (rodecCode.drop 4).take 5
private def rdBlkT : List (BitVec 32) := (rodecCode.drop 9).take 3
private def rdBlkQ : List (BitVec 32) := (rodecCode.drop 12).take 1
private def rdBlkE : List (BitVec 32) := (rodecCode.drop 14).take 3
private def rdBlkF : List (BitVec 32) := (rodecCode.drop 18).take 2
private def rdBlkG : List (BitVec 32) := (rodecCode.drop 21).take 2
private def rdBlkH : List (BitVec 32) := (rodecCode.drop 24).take 3
private def rdBlkI : List (BitVec 32) := (rodecCode.drop 28).take 2
private def rdBlkJ : List (BitVec 32) := (rodecCode.drop 31).take 2
private def rdBlkX : List (BitVec 32) := (rodecCode.drop 33).take 1

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 3
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 6
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 4
shrincs_block rdSymQ := symRun {} rdBlkQ 0x1000#64 2
shrincs_block rdSymE := symRun {} rdBlkE 0x1000#64 4
shrincs_block rdSymF := symRun {} rdBlkF 0x1000#64 3
shrincs_block rdSymG := symRun {} rdBlkG 0x1000#64 3
shrincs_block rdSymH := symRun {} rdBlkH 0x1000#64 4
shrincs_block rdSymI := symRun {} rdBlkI 0x1000#64 3
shrincs_block rdSymJ := symRun {} rdBlkJ 0x1000#64 3
shrincs_block rdSymX := symRun {} rdBlkX 0x1000#64 2

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepQ : allPcIndep rdBlkQ = true := rfl
private theorem rdIndepE : allPcIndep rdBlkE = true := rfl
private theorem rdIndepF : allPcIndep rdBlkF = true := rfl
private theorem rdIndepG : allPcIndep rdBlkG = true := rfl
private theorem rdIndepH : allPcIndep rdBlkH = true := rfl
private theorem rdIndepI : allPcIndep rdBlkI = true := rfl
private theorem rdIndepJ : allPcIndep rdBlkJ = true := rfl
private theorem rdIndepX : allPcIndep rdBlkX = true := rfl
private theorem rdPresP : regFilePreserved [.x11, .x13] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x12] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x12, .x15] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x11] rdSymT.res.st.regs = true := rfl
private theorem rdPresQ : regFilePreserved [.x13] rdSymQ.res.st.regs = true := rfl
private theorem rdPresE : regFilePreserved [.x2, .x12, .x16] rdSymE.res.st.regs = true := rfl
private theorem rdPresF : regFilePreserved [.x12, .x14] rdSymF.res.st.regs = true := rfl
private theorem rdPresG : regFilePreserved [.x11] rdSymG.res.st.regs = true := rfl
private theorem rdPresH : regFilePreserved [.x2, .x12, .x16] rdSymH.res.st.regs = true := rfl
private theorem rdPresI : regFilePreserved [.x14, .x15] rdSymI.res.st.regs = true := rfl
private theorem rdPresJ : regFilePreserved [.x11] rdSymJ.res.st.regs = true := rfl
private theorem rdPresX : regFilePreserved [.x2] rdSymX.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilQ : rdSymQ.res.st.mem = [] := rfl
private theorem rdMemNilE : rdSymE.res.st.mem = [] := rfl
private theorem rdMemNilF : rdSymF.res.st.mem = [] := rfl
private theorem rdMemNilG : rdSymG.res.st.mem = [] := rfl
private theorem rdMemNilH : rdSymH.res.st.mem = [] := rfl
private theorem rdMemNilI : rdSymI.res.st.mem = [] := rfl
private theorem rdMemNilJ : rdSymJ.res.st.mem = [] := rfl
private theorem rdMemNilX : rdSymX.res.st.mem = [] := rfl

/-! ### Stage 1: the dword stream -/

/-- One stream byte: `lb a4, 0(sp)` and `[addi sp, andi, slli, or, bltz]` (`6` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 460) (hpc : s.pc = R + 12#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd00 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffd00 + j)) = lebBytes.getD j 0#8) :
    ∃ t, Steps image s 6 6 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 12#64 else R + 36#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffd00 + (j + 1)) ∧
      t.getReg .x12 = accStep (s.getReg .x12) j ∧
      t.getReg .x15 = sbyte j &&& 127#64 ∧
      RegsPreserved [.x2, .x12, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 3 0x00010703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffd00 + j) := by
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
  refine ⟨t, Steps.of_eq (hlb.trans hst) (by simp [rdSymB.res]) (by simp [rdSymB.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymB.res, E.eval, CmpOp.eval, hs1_14]
    by_cases hc : BitVec.slt (sbyte j) 0#64 = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x12 (by decide), hs1_14]
    rfl
  · rw [ht, SymState.toState_getReg]
    have h15 : (rdSymB.res.st.regs.get .x15).eval s1 = s1.getReg .x14 &&& 127#64 := rfl
    rw [h15, hs1_14]
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilB s1 _ a, hs1_mem]

/-- The bytes of one dword, from stream offset `j` to its end `e`. -/
private theorem rd_bytes {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (e : Nat) (he : e ≤ 460) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = false) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = true) →
      s.pc = R + 12#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffd00 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffd00 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (6 * (n + 1)) (6 * (n + 1)) t ∧ t.pc = R + 36#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffd00 + e) ∧
        t.getReg .x12 = accFrom (s.getReg .x12) j (n + 1) ∧
        t.getReg .x15 = sbyte (e - 1) &&& 127#64 ∧
        RegsPreserved [.x2, .x12, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht12, ht15, hreg, hmem⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hje' : j = e - 1 := by omega
    have hl : BitVec.slt (sbyte j) 0#64 = false := by rw [hje']; exact hlast
    refine ⟨t, hst, by rw [htpc, hl]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht12]; rfl,
      by rw [ht15, hje'], hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht112, _, hreg1, hmem1⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = R + 12#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht12', ht15, hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_, ht15,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht12', ht112]; rfl

/-- The address `sd a2, -418(a1)` writes for dword `d`. -/
private theorem dw_addr (d : Nat) :
    BitVec.ofNat 64 (0xfff8c2 + 8 * d) + 0xfffffffffffffe5e#64 = BitVec.ofNat 64 (0xfff720 + 8 * d) := by
  rw [show 0xfff8c2 + 8 * d = (0xfff720 + 8 * d) + 418 by omega]
  exact ofNat_add_neg _ 418 _ (by decide)

/-- One dword: `li a2, 0`, its bytes, then `[sd, addi, bltu]`. -/
private theorem rd_dword {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 131) (s : MachineState) (hpc : s.pc = R + 8#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd00 + lebOff d))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfff8c2 + 8 * d))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 0xfffcda)
    (hbytes : ∀ i, lebOff d ≤ i → i < 460 →
      s.getByte (BitVec.ofNat 64 (0xfffd00 + i)) = lebBytes.getD i 0#8) :
    ∃ t, Steps image s (4 + 6 * (lebOff (d + 1) - lebOff d)) (4 + 6 * (lebOff (d + 1) - lebOff d)) t ∧
      t.pc = (if d + 1 < 131 then R + 8#64 else R + 48#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffd00 + lebOff (d + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfff8c2 + 8 * (d + 1)) ∧
      t.getReg .x12 = dwVal d ∧
      t.getReg .x15 = sbyte (lebOff (d + 1) - 1) &&& 127#64 ∧
      t.getMem (BitVec.ofNat 64 (0xfff720 + 8 * d)) = dwVal d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfff720 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  obtain ⟨hlt, hle, hmsb, hlast, hval⟩ := dwOk_all d hd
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
  -- the bytes
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_12, hs2_15, hregB, hmemB⟩ :=
    rd_bytes hcode (lebOff (d + 1)) hle hlast (lebOff (d + 1) - lebOff d - 1) (lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfff8c2 + 8 * d) := by
    rw [hregB .x11 (by decide), hregD .x11 (by decide), ha1]
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 0xfffcda := by
    rw [hregB .x13 (by decide), hregD .x13 (by decide), ha3]
  have hs2_val : s2.getReg .x12 = dwVal d := by
    rw [hs2_12, hs1_12, show lebOff (d + 1) - lebOff d - 1 + 1 = lebOff (d + 1) - lebOff d by omega, hval]
  -- `[sd a2, -418(a1); addi a1, a1, 8; bltu a1, a3, rodec_dw]`
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 9 3 (by decide)) s2
    (by rw [hs2pc]) (by
      simp only [Result.obligs, rdSymT.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_11, dw_addr d]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymT.res.st.toState s2 (rdSymT.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 9)) - 0x1000#64)) with ht
  have hregT : RegsPreserved [.x11] s2 t := SymState.regsPreserved rdPresT s2 _
  have ht11 : t.getReg .x11 = BitVec.ofNat 64 (0xfff8c2 + 8 * (d + 1)) := by
    rw [ht, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, hs2_11, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have ht2 : t.getReg .x2 = BitVec.ofNat 64 (0xfffd00 + lebOff (d + 1)) := by
    rw [hregT .x2 (by decide), hs2_2]
  refine ⟨t, Steps.of_eq ((hstD.trans hstB).trans hstT) (by simp [rdSymD.res, rdSymT.res]; omega)
    (by simp [rdSymD.res, rdSymT.res]; omega), ?_, ht2, ht11, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, hs2_11, hs2_13, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfff8c2 + 8 * d + 8)) (BitVec.ofNat 64 0xfffcda) =
        decide (d + 1 < 131) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : d + 1 < 131
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregT .x12 (by decide), hs2_val]
  · rw [hregT .x15 (by decide), hs2_15]
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymT.res, memEval, Addr.eval, E.eval, hs2_11, dw_addr d, ↓reduceIte]
    exact hs2_val
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymT.res, memEval, Addr.eval, E.eval, hs2_11, dw_addr d, ha, ↓reduceIte]
    rw [hmemB a, hmemD a]
  · exact (RegsPreserved.trans (c := [.x2, .x11, .x12, .x14, .x15]) hregD hregB (by decide) (by decide)).trans
      hregT (by decide) (by decide)

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 131) (hk' : k < 131) :
    BitVec.ofNat 64 (0xfff720 + 8 * k) ≠ BitVec.ofNat 64 (0xfff720 + 8 * d) :=
  ofNat_ne (by omega) (by omega) (by omega)

/-- A dword store below `0xfffb38` leaves the image data bytes alone. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d < 131)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfff720 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : i < 768) :
    t.getByte (BitVec.ofNat 64 (0xfffd00 + i)) = s.getByte (BitVec.ofNat 64 (0xfffd00 + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 130`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n d (s : MachineState), d + n = 130 → s.pc = R + 8#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd00 + lebOff d) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfff8c2 + 8 * d) →
      s.getReg .x13 = BitVec.ofNat 64 0xfffcda →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff720 + 8 * k)) = rodataWord k) →
      (∀ i, lebOff d ≤ i → i < 768 →
        s.getByte (BitVec.ofNat 64 (0xfffd00 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (4 * (n + 1) + 6 * (460 - lebOff d)) (4 * (n + 1) + 6 * (460 - lebOff d)) t ∧
        t.pc = R + 48#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffd00 + 460) ∧
        t.getReg .x11 = BitVec.ofNat 64 (0xfff8c2 + 8 * 131) ∧
        t.getReg .x12 = 0#64 ∧ t.getReg .x15 = 0#64 ∧
        (∀ k < 130, t.getMem (BitVec.ofNat 64 (0xfff720 + 8 * k)) = rodataWord k) ∧
        (∀ i, 460 ≤ i → i < 768 →
          t.getByte (BitVec.ofNat 64 (0xfffd00 + i)) = lebBytes.getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfff720 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 ha3 hwords hbytes
    obtain rfl : d = 130 := by omega
    obtain ⟨t, hst, htpc, ht2, ht11, ht12, ht15, _, htm, hreg⟩ := rd_dword hcode 130 (by decide) s hpc hsp ha1 ha3
      (fun i h1 h2 => hbytes i h1 (by omega))
    refine ⟨t, Steps.of_eq hst (by rw [lebOff_130, lebOff_131]) (by rw [lebOff_130, lebOff_131]),
      by rw [htpc]; rfl, by rw [ht2, lebOff_131], ht11, by rw [ht12]; rfl,
      by rw [ht15, lebOff_131]; exact sbyte_459, ?_, ?_, ?_, hreg⟩
    · intro k hk
      rw [htm _ (dw_addr_ne (by omega) (by decide) (by omega))]; exact hwords k hk
    · intro i h1 h2
      rw [data_byte_of_store (by decide) htm i h2]
      exact hbytes i (by rw [lebOff_130]; omega) h2
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 ha3 hwords hbytes
    obtain ⟨hlt, hle, _, _, _⟩ := dwOk_all d (by omega)
    obtain ⟨t1, hst1, ht1pc, ht12, ht111, _, _, ht1w, ht1m, hreg1⟩ := rd_dword hcode d (by omega) s hpc hsp ha1 ha3
      (fun i h1 h2 => hbytes i h1 (by omega))
    have ht1pc' : t1.pc = R + 8#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht2, ht11, ht12', ht15', htw, httail, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht111
      (by rw [hreg1 .x13 (by decide), ha3])
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd, ht1w]; exact dwVal_lt (by omega)
        · rw [ht1m _ (dw_addr_ne hkd (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        rw [data_byte_of_store (by omega) ht1m i h2]
        exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ht11, ht12', ht15', htw, httail,
      fun a ha => ?_, hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

/-! ### Stage 2: the pair bytes -/

/-- One pair byte: `lbu a4, 0(sp)`, `[addi sp, andi, add]`, `sh`, `[srli, add]`, `sh`, and
`[addi a1, bltu]` (`10` steps). -/
private theorem pair_entry {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 95) (b : Byte) (hpc : s.pc = R + 52#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffecc + j))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfffcda + 4 * j))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 0xfffe56)
    (hb : s.getByte (BitVec.ofNat 64 (0xfffecc + j)) = b) :
    ∃ t, Steps image s 10 10 t ∧
      t.pc = (if j + 1 < 95 then R + 52#64 else R + 92#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffecc + (j + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfffcda + 4 * (j + 1)) ∧
      t.getReg .x12 = s.getReg .x12 + lo3 b + hi5 b ∧
      t.getByte (BitVec.ofNat 64 (0xfffb30 + 4 * j)) = (s.getReg .x12 + lo3 b).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffb30 + 4 * j + 1)) = ((s.getReg .x12 + lo3 b) >>> 8).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffb30 + 4 * j + 2)) = (s.getReg .x12 + lo3 b + hi5 b).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffb30 + 4 * j + 2 + 1)) =
        ((s.getReg .x12 + lo3 b + hi5 b) >>> 8).truncate 8 ∧
      (∀ a : Word, a.toNat < 0xfffb30 + 4 * j ∨ 0xfffb30 + 4 * j + 4 ≤ a.toNat → t.getByte a = s.getByte a) ∧
      (∀ a : Word, a.toNat < 0xfffb30 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x16] s t := by
  -- `lbu a4, 0(sp)`
  have hf : fetch image s = some (.base (.LBU .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 13 0x00014703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffecc + j) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := Steps.of_lbu hf hv
  set s1 := (s.setReg .x14 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 14) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_14 : s1.getReg .x14 = b.zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]
  have hs1_ne : ∀ r, r ≠ .x14 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- `[addi sp, sp, 1; andi a6, a4, 7; add a2, a2, a6]`
  have hstE := symRun_reloc rdSymE rdIndepE (CodeAt.sub hcode 14 3 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymE.res, Oblig.all])
  set s2 := rdSymE.res.st.toState s1 (rdSymE.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs2
  have hregE : RegsPreserved [.x2, .x12, .x16] s1 s2 := SymState.regsPreserved rdPresE s1 _
  have hmemE : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilE s1 _
  have hs2pc : s2.pc = R + 68#64 := by
    rw [hs2, SymState.toState_pc]; simp only [rdSymE.res, E.eval]; bv_omega
  have hs2_2 : s2.getReg .x2 = BitVec.ofNat 64 (0xfffecc + (j + 1)) := by
    rw [hs2, SymState.toState_getReg]
    simp only [rdSymE.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  have hs2_12 : s2.getReg .x12 = s.getReg .x12 + lo3 b := by
    rw [hs2, SymState.toState_getReg]
    have h12 : (rdSymE.res.st.regs.get .x12).eval s1 = s1.getReg .x12 + (s1.getReg .x14 &&& 7#64) := rfl
    rw [h12, hs1_ne .x12 (by decide), hs1_14]; rfl
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfffcda + 4 * j) := by
    rw [hregE .x11 (by decide), hs1_ne .x11 (by decide), ha1]
  have hs2_14 : s2.getReg .x14 = b.zeroExtend 64 := by rw [hregE .x14 (by decide), hs1_14]
  -- `sh a2, -426(a1)`
  obtain ⟨s3, hst3, hs3pc, hs3r, hs3lo, hs3hi, hs3o, hs3m⟩ :=
    sh_step (A := 0xfffb30 + 4 * j) (v := s.getReg .x12 + lo3 b)
      (show fetch image s2 = some (.base (.SH .x11 .x12 0xe56#12)) by
        rw [CodeAt.fetch_at hcode 17 0xe4c59b23#32 rfl s2 (by rw [hs2pc])]; rfl)
      (by rw [hs2_11, show 0xfffcda + 4 * j = (0xfffb30 + 4 * j) + 426 by omega]
          exact ofNat_add_neg _ 426 _ (by decide))
      (by omega) (by unfold MEMORY_BYTES; omega) hs2_12
  -- `[srli a4, a4, 3; add a2, a2, a4]`
  have hs3pc' : s3.pc = R + BitVec.ofNat 64 (4 * 18) := by rw [hs3pc, hs2pc]; bv_omega
  have hstF := symRun_reloc rdSymF rdIndepF (CodeAt.sub hcode 18 2 (by decide)) s3 hs3pc'
    (by simp [Result.obligs, rdSymF.res, Oblig.all])
  set s4 := rdSymF.res.st.toState s3 (rdSymF.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with hs4
  have hregF : RegsPreserved [.x12, .x14] s3 s4 := SymState.regsPreserved rdPresF s3 _
  have hmemF : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilF s3 _
  have hs4pc : s4.pc = R + 80#64 := by
    rw [hs4, SymState.toState_pc]; simp only [rdSymF.res, E.eval]; bv_omega
  have hs4_12 : s4.getReg .x12 = s.getReg .x12 + lo3 b + hi5 b := by
    rw [hs4, SymState.toState_getReg]
    have h12 : (rdSymF.res.st.regs.get .x12).eval s3 = s3.getReg .x12 + (s3.getReg .x14 >>> 3) := rfl
    rw [h12, hs3r, hs3r, hs2_12, hs2_14]; rfl
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (0xfffcda + 4 * j) := by
    rw [hregF .x11 (by decide), hs3r, hs2_11]
  -- `sh a2, -424(a1)`
  obtain ⟨s5, hst5, hs5pc, hs5r, hs5lo, hs5hi, hs5o, hs5m⟩ :=
    sh_step (A := 0xfffb30 + 4 * j + 2) (v := s.getReg .x12 + lo3 b + hi5 b)
      (show fetch image s4 = some (.base (.SH .x11 .x12 0xe58#12)) by
        rw [CodeAt.fetch_at hcode 20 0xe4c59c23#32 rfl s4 (by rw [hs4pc])]; rfl)
      (by rw [hs4_11, show 0xfffcda + 4 * j = (0xfffb30 + 4 * j + 2) + 424 by omega]
          exact ofNat_add_neg _ 424 _ (by decide))
      (by omega) (by unfold MEMORY_BYTES; omega) hs4_12
  -- `[addi a1, a1, 4; bltu a1, a3, pair]`
  have hs5pc' : s5.pc = R + BitVec.ofNat 64 (4 * 21) := by rw [hs5pc, hs4pc]; bv_omega
  have hstG := symRun_reloc rdSymG rdIndepG (CodeAt.sub hcode 21 2 (by decide)) s5 hs5pc'
    (by simp [Result.obligs, rdSymG.res, Oblig.all])
  set t := rdSymG.res.st.toState s5 (rdSymG.res.pc.eval s5 + ((R + BitVec.ofNat 64 (4 * 21)) - 0x1000#64)) with ht
  have hregG : RegsPreserved [.x11] s5 t := SymState.regsPreserved rdPresG s5 _
  have hmemG : ∀ a, t.getMem a = s5.getMem a := SymState.memEq_of_nil rdMemNilG s5 _
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 (0xfffcda + 4 * j) := by rw [hs5r, hs4_11]
  have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 0xfffe56 := by
    rw [hs5r, hregF .x13 (by decide), hs3r, hregE .x13 (by decide), hs1_ne .x13 (by decide), ha3]
  have hs5_2 : s5.getReg .x2 = BitVec.ofNat 64 (0xfffecc + (j + 1)) := by
    rw [hs5r, hregF .x2 (by decide), hs3r, hs2_2]
  refine ⟨t, Steps.of_eq (((((hlb.trans hstE).trans hst3).trans hstF).trans hst5).trans hstG)
      (by simp [rdSymE.res, rdSymF.res, rdSymG.res]) (by simp [rdSymE.res, rdSymF.res, rdSymG.res]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymG.res, E.eval, CmpOp.eval, BinOp.eval, hs5_11, hs5_13, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfffcda + 4 * j + 4)) (BitVec.ofNat 64 0xfffe56) =
        decide (j + 1 < 95) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : j + 1 < 95
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregG .x2 (by decide), hs5_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymG.res, RegFile.get, E.eval, BinOp.eval, hs5_11, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [hregG .x12 (by decide), hs5r, hs4_12]
  · rw [getByte_of_memEq hmemG,
      hs5o _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      getByte_of_memEq hmemF, hs3lo]
  · rw [getByte_of_memEq hmemG,
      hs5o _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      getByte_of_memEq hmemF, hs3hi]
  · rw [getByte_of_memEq hmemG, hs5lo]
  · rw [getByte_of_memEq hmemG, hs5hi]
  · intro a ha
    rw [getByte_of_memEq hmemG, hs5o a (by omega) (by omega), getByte_of_memEq hmemF,
      hs3o a (by omega) (by omega), getByte_of_memEq hmemE, getByte_of_memEq hs1_mem]
  · intro a ha
    rw [hmemG, hs5m a (by omega), hmemF, hs3m a (by omega), hmemE, hs1_mem]
  · intro r hr
    rw [hregG r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs5r,
      hregF r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs3r,
      hregE r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]

/-- Pair bytes `j .. 94`, `l` being those bytes. -/
private theorem pair_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ (l : List Byte) (j : Nat) (s : MachineState), j + l.length = 95 → l ≠ [] →
      s.pc = R + 52#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffecc + j) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfffcda + 4 * j) →
      s.getReg .x13 = BitVec.ofNat 64 0xfffe56 →
      (∀ i < l.length, s.getByte (BitVec.ofNat 64 (0xfffecc + j + i)) = l.getD i 0#8) →
      ∃ t, Steps image s (10 * l.length) (10 * l.length) t ∧ t.pc = R + 92#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffecc + 95) ∧
        t.getReg .x11 = BitVec.ofNat 64 (0xfffcda + 4 * 95) ∧
        t.getReg .x12 = pairAcc (s.getReg .x12) l ∧
        (∀ i < 4 * l.length, t.getByte (BitVec.ofNat 64 (0xfffb30 + 4 * j + i)) =
          (pairOutL (s.getReg .x12) l).getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfffb30 + 4 * j ∨ 0xfffb30 + 380 ≤ a.toNat → t.getByte a = s.getByte a) ∧
        (∀ a : Word, a.toNat < 0xfffb30 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x16] s t := by
  intro l
  induction l with
  | nil => intro j s _ hne; exact absurd rfl hne
  | cons b l ih =>
    intro j s hjl _ hpc hsp ha1 ha3 hbytes
    have hlen : j + (l.length + 1) = 95 := hjl
    obtain ⟨t1, hst1, ht1pc, ht1_2, ht1_11, ht1_12, ht1b0, ht1b1, ht1b2, ht1b3, ht1o, ht1m, hreg1⟩ :=
      pair_entry hcode s j (by omega) b hpc hsp ha1 ha3 (hbytes 0 (Nat.succ_pos _))
    by_cases hl : l = []
    · subst hl
      obtain rfl : j = 94 := by have h : j + (0 + 1) = 95 := hlen; omega
      refine ⟨t1, Steps.of_eq hst1 (by simp) (by simp), by rw [ht1pc, if_neg (by omega)], ht1_2, ht1_11,
        ht1_12, ?_, ?_, ht1m, hreg1⟩
      · intro i hi
        have hi4 : i < 4 := hi
        rcases i with _ | _ | _ | _ | i
        · exact ht1b0
        · exact ht1b1
        · exact ht1b2
        · exact ht1b3
        · omega
      · intro a ha
        exact ht1o a (by omega)
    · have hlpos : 0 < l.length := by
        cases l with
        | nil => exact absurd rfl hl
        | cons _ _ => exact Nat.succ_pos _
      have ht1pc' : t1.pc = R + 52#64 := by rw [ht1pc, if_pos (by omega)]
      obtain ⟨t, hst, htpc, ht2, ht11, ht12, htout, htframe, htm, hreg⟩ := ih (j + 1) t1 (by omega) hl ht1pc'
        ht1_2 ht1_11 (by rw [hreg1 .x13 (by decide), ha3])
        (fun i hi => by
          rw [show 0xfffecc + (j + 1) + i = 0xfffecc + j + (i + 1) by omega,
            ht1o (BitVec.ofNat 64 (0xfffecc + j + (i + 1)))
              (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
          exact hbytes (i + 1) (Nat.succ_lt_succ hi))
      refine ⟨t, Steps.of_eq (hst1.trans hst) (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega),
        htpc, ht2, ht11, ?_, ?_, ?_, fun a ha => by rw [htm a ha, ht1m a ha],
        hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
      · rw [ht12, ht1_12]; rfl
      · intro i hi
        have hi' : i < 4 * (l.length + 1) := hi
        rcases i with _ | _ | _ | _ | i
        · exact (htframe (BitVec.ofNat 64 (0xfffb30 + 4 * j))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1b0
        · exact (htframe (BitVec.ofNat 64 (0xfffb30 + 4 * j + 1))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1b1
        · exact (htframe (BitVec.ofNat 64 (0xfffb30 + 4 * j + 2))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1b2
        · exact (htframe (BitVec.ofNat 64 (0xfffb30 + 4 * j + 2 + 1))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1b3
        · have h := htout i (by omega)
          rw [ht1_12, show 0xfffb30 + 4 * (j + 1) + i = 0xfffb30 + 4 * j + (i + 1 + 1 + 1 + 1) by omega] at h
          exact h
      · intro a ha
        rw [htframe a (by omega), ht1o a (by omega)]

/-! ### Stage 3: the combined bytes -/

/-- One combined byte: `lbu a4, 0(sp)`, `[addi sp, andi, add]`, `sh` (`T0`), `[srli, add]`, `sh`
(`TM`), and `[addi a1, bltu]` (`10` steps). -/
private theorem inc_entry {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (k : Nat) (hk : k < 213) (b : Byte) (hpc : s.pc = R + 92#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xffff2b + k))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfffe56 + 2 * k))
    (hb : s.getByte (BitVec.ofNat 64 (0xffff2b + k)) = b) :
    ∃ t, Steps image s 10 10 t ∧
      t.pc = (if k + 1 < 213 then R + 92#64 else R + 132#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xffff2b + (k + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfffe56 + 2 * (k + 1)) ∧
      t.getReg .x12 = s.getReg .x12 + lo3 b ∧
      t.getReg .x15 = s.getReg .x15 + hi5 b ∧
      t.getByte (BitVec.ofNat 64 (0xfffcac + 2 * k)) = (s.getReg .x12 + lo3 b).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffcac + 2 * k + 1)) = ((s.getReg .x12 + lo3 b) >>> 8).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffe56 + 2 * k)) = (s.getReg .x15 + hi5 b).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffe56 + 2 * k + 1)) = ((s.getReg .x15 + hi5 b) >>> 8).truncate 8 ∧
      (∀ a : Word, a.toNat < 0xfffcac + 2 * k ∨ 0xfffcac + 2 * k + 2 ≤ a.toNat →
        a.toNat < 0xfffe56 + 2 * k ∨ 0xfffe56 + 2 * k + 2 ≤ a.toNat → t.getByte a = s.getByte a) ∧
      (∀ a : Word, a.toNat < 0xfffb30 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15, .x16] s t := by
  -- `lbu a4, 0(sp)`
  have hf : fetch image s = some (.base (.LBU .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 23 0x00014703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xffff2b + k) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := Steps.of_lbu hf hv
  set s1 := (s.setReg .x14 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 24) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_14 : s1.getReg .x14 = b.zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]
  have hs1_ne : ∀ r, r ≠ .x14 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- `[addi sp, sp, 1; andi a6, a4, 7; add a2, a2, a6]`
  have hstH := symRun_reloc rdSymH rdIndepH (CodeAt.sub hcode 24 3 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymH.res, Oblig.all])
  set s2 := rdSymH.res.st.toState s1 (rdSymH.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 24)) - 0x1000#64)) with hs2
  have hregH : RegsPreserved [.x2, .x12, .x16] s1 s2 := SymState.regsPreserved rdPresH s1 _
  have hmemH : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilH s1 _
  have hs2pc : s2.pc = R + 108#64 := by
    rw [hs2, SymState.toState_pc]; simp only [rdSymH.res, E.eval]; bv_omega
  have hs2_2 : s2.getReg .x2 = BitVec.ofNat 64 (0xffff2b + (k + 1)) := by
    rw [hs2, SymState.toState_getReg]
    simp only [rdSymH.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  have hs2_12 : s2.getReg .x12 = s.getReg .x12 + lo3 b := by
    rw [hs2, SymState.toState_getReg]
    have h12 : (rdSymH.res.st.regs.get .x12).eval s1 = s1.getReg .x12 + (s1.getReg .x14 &&& 7#64) := rfl
    rw [h12, hs1_ne .x12 (by decide), hs1_14]; rfl
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfffe56 + 2 * k) := by
    rw [hregH .x11 (by decide), hs1_ne .x11 (by decide), ha1]
  have hs2_14 : s2.getReg .x14 = b.zeroExtend 64 := by rw [hregH .x14 (by decide), hs1_14]
  have hs2_15 : s2.getReg .x15 = s.getReg .x15 := by
    rw [hregH .x15 (by decide), hs1_ne .x15 (by decide)]
  -- `sh a2, -426(a1)`
  obtain ⟨s3, hst3, hs3pc, hs3r, hs3lo, hs3hi, hs3o, hs3m⟩ :=
    sh_step (A := 0xfffcac + 2 * k) (v := s.getReg .x12 + lo3 b)
      (show fetch image s2 = some (.base (.SH .x11 .x12 0xe56#12)) by
        rw [CodeAt.fetch_at hcode 27 0xe4c59b23#32 rfl s2 (by rw [hs2pc])]; rfl)
      (by rw [hs2_11, show 0xfffe56 + 2 * k = (0xfffcac + 2 * k) + 426 by omega]
          exact ofNat_add_neg _ 426 _ (by decide))
      (by omega) (by unfold MEMORY_BYTES; omega) hs2_12
  -- `[srli a4, a4, 3; add a5, a5, a4]`
  have hs3pc' : s3.pc = R + BitVec.ofNat 64 (4 * 28) := by rw [hs3pc, hs2pc]; bv_omega
  have hstI := symRun_reloc rdSymI rdIndepI (CodeAt.sub hcode 28 2 (by decide)) s3 hs3pc'
    (by simp [Result.obligs, rdSymI.res, Oblig.all])
  set s4 := rdSymI.res.st.toState s3 (rdSymI.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hs4
  have hregI : RegsPreserved [.x14, .x15] s3 s4 := SymState.regsPreserved rdPresI s3 _
  have hmemI : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilI s3 _
  have hs4pc : s4.pc = R + 120#64 := by
    rw [hs4, SymState.toState_pc]; simp only [rdSymI.res, E.eval]; bv_omega
  have hs4_15 : s4.getReg .x15 = s.getReg .x15 + hi5 b := by
    rw [hs4, SymState.toState_getReg]
    have h15 : (rdSymI.res.st.regs.get .x15).eval s3 = s3.getReg .x15 + (s3.getReg .x14 >>> 3) := rfl
    rw [h15, hs3r, hs3r, hs2_15, hs2_14]; rfl
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (0xfffe56 + 2 * k) := by
    rw [hregI .x11 (by decide), hs3r, hs2_11]
  -- `sh a5, 0(a1)`
  obtain ⟨s5, hst5, hs5pc, hs5r, hs5lo, hs5hi, hs5o, hs5m⟩ :=
    sh_step (A := 0xfffe56 + 2 * k) (v := s.getReg .x15 + hi5 b)
      (show fetch image s4 = some (.base (.SH .x11 .x15 0#12)) by
        rw [CodeAt.fetch_at hcode 30 0x00f59023#32 rfl s4 (by rw [hs4pc])]; rfl)
      (by rw [hs4_11, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero])
      (by omega) (by unfold MEMORY_BYTES; omega) hs4_15
  -- `[addi a1, a1, 2; bltu a1, sp, inc]`
  have hs5pc' : s5.pc = R + BitVec.ofNat 64 (4 * 31) := by rw [hs5pc, hs4pc]; bv_omega
  have hstJ := symRun_reloc rdSymJ rdIndepJ (CodeAt.sub hcode 31 2 (by decide)) s5 hs5pc'
    (by simp [Result.obligs, rdSymJ.res, Oblig.all])
  set t := rdSymJ.res.st.toState s5 (rdSymJ.res.pc.eval s5 + ((R + BitVec.ofNat 64 (4 * 31)) - 0x1000#64)) with ht
  have hregJ : RegsPreserved [.x11] s5 t := SymState.regsPreserved rdPresJ s5 _
  have hmemJ : ∀ a, t.getMem a = s5.getMem a := SymState.memEq_of_nil rdMemNilJ s5 _
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 (0xfffe56 + 2 * k) := by rw [hs5r, hs4_11]
  have hs5_2 : s5.getReg .x2 = BitVec.ofNat 64 (0xffff2b + (k + 1)) := by
    rw [hs5r, hregI .x2 (by decide), hs3r, hs2_2]
  refine ⟨t, Steps.of_eq (((((hlb.trans hstH).trans hst3).trans hstI).trans hst5).trans hstJ)
      (by simp [rdSymH.res, rdSymI.res, rdSymJ.res]) (by simp [rdSymH.res, rdSymI.res, rdSymJ.res]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymJ.res, E.eval, CmpOp.eval, BinOp.eval, hs5_11, hs5_2, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfffe56 + 2 * k + 2)) (BitVec.ofNat 64 (0xffff2b + (k + 1))) =
        decide (k + 1 < 213) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : k + 1 < 213
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregJ .x2 (by decide), hs5_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymJ.res, RegFile.get, E.eval, BinOp.eval, hs5_11, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [hregJ .x12 (by decide), hs5r, hregI .x12 (by decide), hs3r, hs2_12]
  · rw [hregJ .x15 (by decide), hs5r, hs4_15]
  · rw [getByte_of_memEq hmemJ,
      hs5o _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      getByte_of_memEq hmemI, hs3lo]
  · rw [getByte_of_memEq hmemJ,
      hs5o _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      getByte_of_memEq hmemI, hs3hi]
  · rw [getByte_of_memEq hmemJ, hs5lo]
  · rw [getByte_of_memEq hmemJ, hs5hi]
  · intro a hA hB
    rw [getByte_of_memEq hmemJ, hs5o a (by omega) (by omega), getByte_of_memEq hmemI,
      hs3o a (by omega) (by omega), getByte_of_memEq hmemH, getByte_of_memEq hs1_mem]
  · intro a ha
    rw [hmemJ, hs5m a (by omega), hmemI, hs3m a (by omega), hmemH, hs1_mem]
  · intro r hr
    rw [hregJ r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs5r,
      hregI r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs3r,
      hregH r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]

/-- Combined bytes `k .. 212`, `l` being those bytes. -/
private theorem inc_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ (l : List Byte) (k : Nat) (s : MachineState), k + l.length = 213 → l ≠ [] →
      s.pc = R + 92#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xffff2b + k) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfffe56 + 2 * k) →
      (∀ i < l.length, s.getByte (BitVec.ofNat 64 (0xffff2b + k + i)) = l.getD i 0#8) →
      ∃ t, Steps image s (10 * l.length) (10 * l.length) t ∧ t.pc = R + 132#64 ∧
        (∀ i < 2 * l.length, t.getByte (BitVec.ofNat 64 (0xfffcac + 2 * k + i)) =
          (incOutA (s.getReg .x12) l).getD i 0#8) ∧
        (∀ i < 2 * l.length, t.getByte (BitVec.ofNat 64 (0xfffe56 + 2 * k + i)) =
          (incOutB (s.getReg .x15) l).getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfffcac + 2 * k ∨ (0xfffe56 ≤ a.toNat ∧ a.toNat < 0xfffe56 + 2 * k) →
          t.getByte a = s.getByte a) ∧
        (∀ a : Word, a.toNat < 0xfffb30 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15, .x16] s t := by
  intro l
  induction l with
  | nil => intro k s _ hne; exact absurd rfl hne
  | cons b l ih =>
    intro k s hkl _ hpc hsp ha1 hbytes
    have hlen : k + (l.length + 1) = 213 := hkl
    obtain ⟨t1, hst1, ht1pc, ht1_2, ht1_11, ht1_12, ht1_15, ht1a0, ht1a1, ht1b0, ht1b1, ht1o, ht1m, hreg1⟩ :=
      inc_entry hcode s k (by omega) b hpc hsp ha1 (hbytes 0 (Nat.succ_pos _))
    by_cases hl : l = []
    · subst hl
      have hk : k = 212 := by have h : k + (0 + 1) = 213 := hlen; omega
      refine ⟨t1, Steps.of_eq hst1 (by simp) (by simp), by rw [ht1pc, if_neg (by omega)], ?_, ?_, ?_, ht1m, hreg1⟩
      · intro i hi
        have hi2 : i < 2 := hi
        rcases i with _ | _ | i
        · exact ht1a0
        · exact ht1a1
        · omega
      · intro i hi
        have hi2 : i < 2 := hi
        rcases i with _ | _ | i
        · exact ht1b0
        · exact ht1b1
        · omega
      · intro a ha
        exact ht1o a (by omega) (by omega)
    · have hlpos : 0 < l.length := by
        cases l with
        | nil => exact absurd rfl hl
        | cons _ _ => exact Nat.succ_pos _
      have ht1pc' : t1.pc = R + 92#64 := by rw [ht1pc, if_pos (by omega)]
      obtain ⟨t, hst, htpc, htoutA, htoutB, htframe, htm, hreg⟩ := ih (k + 1) t1 (by omega) hl ht1pc' ht1_2 ht1_11
        (fun i hi => by
          rw [show 0xffff2b + (k + 1) + i = 0xffff2b + k + (i + 1) by omega,
            ht1o (BitVec.ofNat 64 (0xffff2b + k + (i + 1)))
              (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
              (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
          exact hbytes (i + 1) (Nat.succ_lt_succ hi))
      refine ⟨t, Steps.of_eq (hst1.trans hst) (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega),
        htpc, ?_, ?_, ?_, fun a ha => by rw [htm a ha, ht1m a ha],
        hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
      · intro i hi
        have hi' : i < 2 * (l.length + 1) := hi
        rcases i with _ | _ | i
        · exact (htframe (BitVec.ofNat 64 (0xfffcac + 2 * k))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1a0
        · exact (htframe (BitVec.ofNat 64 (0xfffcac + 2 * k + 1))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1a1
        · have h := htoutA i (by omega)
          rw [ht1_12, show 0xfffcac + 2 * (k + 1) + i = 0xfffcac + 2 * k + (i + 1 + 1) by omega] at h
          exact h
      · intro i hi
        have hi' : i < 2 * (l.length + 1) := hi
        rcases i with _ | _ | i
        · exact (htframe (BitVec.ofNat 64 (0xfffe56 + 2 * k))
            (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1b0
        · exact (htframe (BitVec.ofNat 64 (0xfffe56 + 2 * k + 1))
            (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1b1
        · have h := htoutB i (by omega)
          rw [ht1_15, show 0xfffe56 + 2 * (k + 1) + i = 0xfffe56 + 2 * k + (i + 1 + 1) by omega] at h
          exact h
      · intro a ha
        rw [htframe a (by omega), ht1o a (by omega) (by omega)]

/-! ### The whole decoder -/

/-- `rodec` from its entry `R` to `R + 136` (`6368` steps): `sp = DATA_BASE`, `RodataAt`, memory
below `DATA_BASE` unchanged, only `sp`, `a1`, `a2`, `a3`, `a4`, `a5`, `a6` written. -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffd00#64) (hleb : LebAt s) :
    ∃ t, Steps image s 6368 6368 t ∧ t.pc = R + 136#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff720 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16] s t := by
  -- `addi a1, sp, -1086; addi a3, sp, -38`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 2 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 8#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x11, .x13] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (0xfff8c2 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 0xfffcda := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  -- the dword stream
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2_11, hs2_12, hs2_15, hs2w, hs2tail, hs2m, hregL⟩ :=
    rd_loop hcode 130 0 s1 rfl hs1pc
      (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_11 hs1_13 (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i h2)
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 0xfffcda := by rw [hregL .x13 (by decide), hs1_13]
  -- `addi a3, a3, 380`
  have hstQ := symRun_reloc rdSymQ rdIndepQ (CodeAt.sub hcode 12 1 (by decide)) s2
    (by rw [hs2pc]) (by simp [Result.obligs, rdSymQ.res, Oblig.all])
  set s3 := rdSymQ.res.st.toState s2 (rdSymQ.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs3
  have hs3pc : s3.pc = R + 52#64 := by
    rw [hs3, SymState.toState_pc]; simp only [rdSymQ.res, E.eval]; bv_omega
  have hregQ : RegsPreserved [.x13] s2 s3 := SymState.regsPreserved rdPresQ s2 _
  have hmemQ : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilQ s2 _
  have hs3_13 : s3.getReg .x13 = BitVec.ofNat 64 0xfffe56 := by
    rw [hs3, SymState.toState_getReg]; simp only [rdSymQ.res, RegFile.get, E.eval, BinOp.eval, hs2_13]; rfl
  -- the pair bytes
  obtain ⟨s4, hstA, hs4pc, hs4_2, hs4_11, hs4_12, hs4out, hs4frame, hs4m, hregA⟩ :=
    pair_loop hcode pairBytes 0 s3 (by rw [pairBytes_length]) (by decide +kernel) hs3pc
      (by rw [hregQ .x2 (by decide), hs2_2]) (by rw [hregQ .x11 (by decide), hs2_11])
      hs3_13
      (fun i hi => by
        rw [pairBytes_length] at hi
        have h := hs2tail (460 + i) (by omega) (by omega)
        rw [show 0xfffd00 + (460 + i) = 0xfffecc + 0 + i by omega] at h
        rw [getByte_of_memEq hmemQ, h]
        exact (getD_drop_take lebBytes 460 95 i hi).symm)
  have hs4_15 : s4.getReg .x15 = 0#64 := by
    rw [hregA .x15 (by decide), hregQ .x15 (by decide), hs2_15]
  have hs4_12' : s4.getReg .x12 = pairAcc 0#64 pairBytes := by
    rw [hs4_12, hregQ .x12 (by decide), hs2_12]
  -- the combined bytes
  obtain ⟨s5, hstI, hs5pc, hs5outA, hs5outB, hs5frame, hs5m, hregI⟩ :=
    inc_loop hcode combBytes 0 s4 (by rw [combBytes_length]) (by decide +kernel) hs4pc hs4_2 hs4_11
      (fun i hi => by
        rw [combBytes_length] at hi
        have h := hs2tail (555 + i) (by omega) (by omega)
        rw [show 0xfffd00 + (555 + i) = 0xffff2b + 0 + i by omega] at h
        rw [hs4frame _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
          getByte_of_memEq hmemQ, h]
        exact (getD_drop lebBytes 555 i).symm)
  have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 0xfffe56 := by
    rw [hregI .x13 (by decide), hregA .x13 (by decide), hs3_13]
  -- `addi sp, a3, -1846`
  have hstX := symRun_reloc rdSymX rdIndepX (CodeAt.sub hcode 33 1 (by decide)) s5
    (by rw [hs5pc]) (by simp [Result.obligs, rdSymX.res, Oblig.all])
  set t := rdSymX.res.st.toState s5 (rdSymX.res.pc.eval s5 + ((R + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s5 t := SymState.regsPreserved rdPresX s5 _
  have hmemX : ∀ a, t.getMem a = s5.getMem a := SymState.memEq_of_nil rdMemNilX s5 _
  refine ⟨t, Steps.of_eq (((((hstP.trans hstL).trans hstQ).trans hstA).trans hstI).trans hstX)
    (by simp [rdSymP.res, rdSymQ.res, rdSymX.res, show lebOff 0 = 0 from rfl, pairBytes_length, combBytes_length])
    (by simp [rdSymP.res, rdSymQ.res, rdSymX.res, show lebOff 0 = 0 from rfl, pairBytes_length, combBytes_length]),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymX.res, RegFile.get, E.eval, BinOp.eval, hs5_13]; rfl
  · refine rodataAt_of_words (fun k hk => ?_) (fun j hj => ?_)
    · rw [hmemX, hs5m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        hs4m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hmemQ]
      exact hs2w k hk
    · rw [getByte_of_memEq hmemX]
      by_cases h1 : j < 380
      · have h := hs4out j (by rw [pairBytes_length]; omega)
        rw [hregQ .x12 (by decide), hs2_12, pair_ok, getD_drop_take _ _ _ _ h1,
          show 0xfffb30 + 4 * 0 + j = 0xfffb30 + j by omega] at h
        rw [hs5frame _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
        exact h
      · by_cases h2 : j < 806
        · have h := hs5outA (j - 380) (by rw [combBytes_length]; omega)
          rw [hs4_12', incA_ok, getD_drop_take _ _ _ _ (by omega),
            show 0xfffcac + 2 * 0 + (j - 380) = 0xfffb30 + j by omega,
            show 1420 + (j - 380) = 1040 + j by omega] at h
          exact h
        · have h := hs5outB (j - 806) (by rw [combBytes_length]; omega)
          rw [hs4_15, incB_ok, getD_drop,
            show 0xfffe56 + 2 * 0 + (j - 806) = 0xfffb30 + j by omega,
            show 1846 + (j - 806) = 1040 + j by omega] at h
          exact h
  · intro a ha
    rw [hmemX, hs5m a (by omega), hs4m a (by omega), hmemQ, hs2m a ha, hmemP]
  · have h12 : RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16] s s2 :=
      RegsPreserved.trans hregP hregL (by decide) (by decide)
    have h13 : RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16] s s3 :=
      RegsPreserved.trans h12 hregQ (by decide) (by decide)
    have h14 : RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16] s s4 :=
      RegsPreserved.trans h13 hregA (by decide) (by decide)
    have h15 : RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16] s s5 :=
      RegsPreserved.trans h14 hregI (by decide) (by decide)
    exact RegsPreserved.trans h15 hregX (by decide) (by decide)

/-- The entry `jal ra, rodec`, the decoder, and its tail `j callee` (`6370` steps): the state the
original entry call would reach from a machine holding the table, with `ra`, `sp = DATA_BASE`,
`RodataAt`, and memory below `DATA_BASE` unchanged. -/
theorem rd_call {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x1 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 136#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = 0xfffd00#64) (hleb : LebAt s) :
    ∃ t, Steps image s 6370 6370 t ∧ t.pc = R + 136#64 + signExtend21 offT ∧
      t.getReg .x1 = s.pc + 4#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff720 → t.getMem a = s.getMem a) ∧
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

/-! ### The decoder in the sign image -/

theorem codeAt_SG_rodec : CodeAt signImage 0x3210#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2180).take 34 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 34 (signImage.code.drop 2180)

/-- `j build_l3_heap` (`0x1700`). -/
theorem codeAt_SG_rodecTail : CodeAt signImage 0x3298#64 [0xc68fe06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2214).take 1 = [0xc68fe06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2214)

/-! ### The decoder in the verify image -/

theorem codeAt_VF_rodec : CodeAt verifyImage 0x27a0#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1512).take 34 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 34 (verifyImage.code.drop 1512)

/-- `j unpack_sig` (`0x1bfc`). -/
theorem codeAt_VF_rodecTail : CodeAt verifyImage 0x2828#64 [0xbd4ff06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1546).take 1 = [0xbd4ff06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1546)

end ShrincsGolfCandidate.M167_2832.Machine.Rodec
