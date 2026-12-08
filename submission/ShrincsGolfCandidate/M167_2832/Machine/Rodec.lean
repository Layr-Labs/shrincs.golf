import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` start-up table decoder (`rodec`)

`signImage` and `verifyImage` carry `lebBytes` (864 bytes) instead of the 2296-byte table `rodataBytes`:

* a 440-byte stream for the first 1,048 table bytes (131 dwords): per dword, its value as big-endian
  7-bit groups, bit 7 set on every byte but the last (dword `0` starts with `0x80` padding), then one
  `0x00` byte, a 132nd dword whose only purpose is to leave `a2 = 0`;
* 208 halfwords for the `u16` entries after the dwords, three per halfword: bits `10 .. 14` are the
  increment of the first entry over the running sum, bits `0 .. 4` of the second, bits `5 .. 9` of the
  third; bit 15 makes the first entry `0`, the start of the next cumulative table;
* 8 unused bytes, so that the stream ends where the table ends.

Their `dataBase` (and initial `sp`) is `0xfffca0`. The entry call goes to `rodec`, appended after the
last word, which expands both parts in place into the table at `DATA_BASE = 0xfff700`, leaves
`sp = DATA_BASE` and tail-jumps to the original callee. From there the original proofs apply
(`RodataAt`).

```
rodec:    addi a1, sp, -1440     # a1 = DATA_BASE
          addi a3, sp, -384      # a3 = DATA_BASE + 8 * 132
rodec_dw: li   a2, 0
rodec_b:  lb   a4, 0(sp)
          addi sp, sp, 1
          andi a5, a4, 127
          slli a2, a2, 7
          or   a2, a2, a5
          bltz a4, rodec_b
          sd   a2, 0(a1)
          addi a1, a1, 8
          bltu a1, a3, rodec_dw
          addi a1, a1, -8        # a1 = DATA_BASE + 1048
rodec_hw: lh   a4, 0(sp)
          addi sp, sp, 2
          srli a5, a4, 10
          add  a2, a2, a5
          bgez a4, 1f
          li   a2, 0
1:        sh   a2, 0(a1)
          andi a5, a4, 31
          add  a2, a2, a5
          sh   a2, 2(a1)
          srli a5, a4, 5
          andi a5, a5, 31
          add  a2, a2, a5
          sh   a2, 4(a1)
          addi a1, a1, 6
          bltu a1, sp, rodec_hw
          addi sp, a3, -1056     # sp = DATA_BASE
          j    <callee>
```
The dword stage writes below `0xfffb20`, under the whole image data. Group `g` of the halfword stage
is read at `0xfffe58 + 2 * g` and written at `0xfffb18 + 6 * g`, which ends at or below the halfword
just read; the write pointer meets the read pointer after the last group, which is the exit test.
Cost: `2 + 4 * 132 + 6 * 440 + 1 + 3122 + 1 = 6294` steps and cycles, plus the call and the
tail jump (`6296`).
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

/-- Stream offset of dword `d` (`lebOff 132 = 440`). -/
def lebOffs : List Nat := [
  0, 6, 8, 9, 10, 11, 13, 16, 19, 24, 33, 40, 50, 53, 54, 55, 57, 58, 60, 61,
  62, 63, 65, 68, 71, 76, 85, 92, 102, 105, 106, 107, 109, 110, 112, 113, 114, 115, 117, 120,
  123, 128, 138, 145, 155, 158, 159, 160, 162, 163, 165, 166, 167, 168, 170, 173, 177, 182, 191, 198,
  208, 211, 212, 213, 215, 224, 225, 231, 239, 241, 246, 249, 252, 259, 267, 275, 276, 285, 290, 291,
  292, 301, 305, 306, 307, 316, 318, 319, 320, 321, 322, 323, 324, 333, 335, 336, 337, 346, 348, 349,
  350, 355, 356, 357, 358, 359, 360, 361, 362, 371, 380, 386, 387, 396, 405, 409, 410, 411, 412, 413,
  414, 417, 420, 423, 427, 428, 430, 432, 434, 436, 437, 439, 440
]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

theorem lebBytes_length : lebBytes.length = 864 := by decide +kernel

/-- The image data (stream, pair bytes, combined bytes) sits at `0xfffca0`, the image's `dataBase`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 864, s.getByte (BitVec.ofNat 64 (0xfffca0 + i)) = lebBytes.getD i 0#8

/-- Stream byte `j` as `lb` loads it. -/
def sbyte (j : Nat) : Word := (lebBytes.getD j 0#8).signExtend 64

/-- One `andi`/`slli`/`or` round. -/
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) ||| (sbyte j &&& 127#64)

/-- `accStep` over stream bytes `j .. j + n - 1`. -/
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- Value of stream dword `d`: the table dwords, then the clearing zero. -/
def dwVal (d : Nat) : Word := if d < 131 then rodataWord d else 0#64

theorem dwVal_lt {d : Nat} (h : d < 131) : dwVal d = rodataWord d := if_pos h

/-- Dword `d`: continuation bits and decoded value. -/
abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 440 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = true) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = false ∧
  accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d) = dwVal d

theorem dwOk_all : ∀ d < 132, DwOk d := by decide +kernel

theorem lebOff_130 : lebOff 131 = 439 := by decide
theorem lebOff_131 : lebOff 132 = 440 := by decide

/-- The last stream byte leaves `a5 = 0`. -/
theorem sbyte_459 : sbyte 439 &&& 127#64 = 0#64 := by decide +kernel

private theorem getD_drop (l : List Byte) (n i : Nat) : (l.drop n).getD i 0#8 = l.getD (n + i) 0#8 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem getD_drop_take (l : List Byte) (n m i : Nat) (hi : i < m) :
    ((l.drop n).take m).getD i 0#8 = l.getD (n + i) 0#8 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
    List.getElem?_drop]

/-! ### Memory helpers -/

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfffca0 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfffca0#64 lebBytes) := by
  intro i hi
  have hlen := lebBytes_length
  have h := getByte_writeBytesAsWords_eq s 0xfffca0#64 lebBytes (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffca0#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffca0 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffca0) :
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

/-! ### The `30` decoder words and their blocks -/

def rodecCode : List (BitVec 32) := [
  0xa6010593#32, 0xe8010693#32, 0x00000613#32, 0x00010703#32, 0x00110113#32, 0x07f77793#32,
  0x00761613#32, 0x00f66633#32, 0xfe0746e3#32, 0x00c5b023#32, 0x00858593#32, 0xfcd5eee3#32,
  0xff858593#32, 0x00011703#32, 0x00210113#32, 0x00a75793#32, 0x00f60633#32, 0x00075463#32,
  0x00000613#32, 0x00c59023#32, 0x01f77793#32, 0x00f60633#32, 0x00c59123#32, 0x00575793#32,
  0x01f7f793#32, 0x00f60633#32, 0x00c59223#32, 0x00658593#32, 0xfc25e2e3#32, 0xbe068113#32
]

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 2
private def rdBlkD : List (BitVec 32) := (rodecCode.drop 2).take 1
private def rdBlkB : List (BitVec 32) := (rodecCode.drop 4).take 5
private def rdBlkT : List (BitVec 32) := (rodecCode.drop 9).take 3
private def rdBlkQ : List (BitVec 32) := (rodecCode.drop 12).take 1
private def rdBlkE : List (BitVec 32) := (rodecCode.drop 14).take 4
private def rdBlkZ : List (BitVec 32) := (rodecCode.drop 18).take 1
private def rdBlkF : List (BitVec 32) := (rodecCode.drop 20).take 2
private def rdBlkG : List (BitVec 32) := (rodecCode.drop 23).take 3
private def rdBlkJ : List (BitVec 32) := (rodecCode.drop 27).take 2
private def rdBlkX : List (BitVec 32) := (rodecCode.drop 29).take 1

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 3
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 6
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 4
shrincs_block rdSymQ := symRun {} rdBlkQ 0x1000#64 2
shrincs_block rdSymE := symRun {} rdBlkE 0x1000#64 5
shrincs_block rdSymZ := symRun {} rdBlkZ 0x1000#64 2
shrincs_block rdSymF := symRun {} rdBlkF 0x1000#64 3
shrincs_block rdSymG := symRun {} rdBlkG 0x1000#64 4
shrincs_block rdSymJ := symRun {} rdBlkJ 0x1000#64 3
shrincs_block rdSymX := symRun {} rdBlkX 0x1000#64 2

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepQ : allPcIndep rdBlkQ = true := rfl
private theorem rdIndepE : allPcIndep rdBlkE = true := rfl
private theorem rdIndepZ : allPcIndep rdBlkZ = true := rfl
private theorem rdIndepF : allPcIndep rdBlkF = true := rfl
private theorem rdIndepG : allPcIndep rdBlkG = true := rfl
private theorem rdIndepJ : allPcIndep rdBlkJ = true := rfl
private theorem rdIndepX : allPcIndep rdBlkX = true := rfl
private theorem rdPresP : regFilePreserved [.x11, .x13] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x12] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x12, .x15] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x11] rdSymT.res.st.regs = true := rfl
private theorem rdPresQ : regFilePreserved [.x11] rdSymQ.res.st.regs = true := rfl
private theorem rdPresE : regFilePreserved [.x2, .x12, .x15] rdSymE.res.st.regs = true := rfl
private theorem rdPresZ : regFilePreserved [.x12] rdSymZ.res.st.regs = true := rfl
private theorem rdPresF : regFilePreserved [.x12, .x15] rdSymF.res.st.regs = true := rfl
private theorem rdPresG : regFilePreserved [.x12, .x15] rdSymG.res.st.regs = true := rfl
private theorem rdPresJ : regFilePreserved [.x11] rdSymJ.res.st.regs = true := rfl
private theorem rdPresX : regFilePreserved [.x2] rdSymX.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilQ : rdSymQ.res.st.mem = [] := rfl
private theorem rdMemNilE : rdSymE.res.st.mem = [] := rfl
private theorem rdMemNilZ : rdSymZ.res.st.mem = [] := rfl
private theorem rdMemNilF : rdSymF.res.st.mem = [] := rfl
private theorem rdMemNilG : rdSymG.res.st.mem = [] := rfl
private theorem rdMemNilJ : rdSymJ.res.st.mem = [] := rfl
private theorem rdMemNilX : rdSymX.res.st.mem = [] := rfl

/-! ### Stage 1: the dword stream -/

/-- One stream byte: `lb a4, 0(sp)` and `[addi sp, andi, slli, or, bltz]` (`6` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 440) (hpc : s.pc = R + 12#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffca0 + j)) = lebBytes.getD j 0#8) :
    ∃ t, Steps image s 6 6 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 12#64 else R + 36#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + (j + 1)) ∧
      t.getReg .x12 = accStep (s.getReg .x12) j ∧
      t.getReg .x15 = sbyte j &&& 127#64 ∧
      RegsPreserved [.x2, .x12, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 3 0x00010703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffca0 + j) := by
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
    (e : Nat) (he : e ≤ 440) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = false) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = true) →
      s.pc = R + 12#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffca0 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (6 * (n + 1)) (6 * (n + 1)) t ∧ t.pc = R + 36#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + e) ∧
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


/-- The address `sd a2, 0(a1)` writes for dword `d`. -/
private theorem dw_addr (d : Nat) :
    BitVec.ofNat 64 (0xfff700 + 8 * d) + 0#64 = BitVec.ofNat 64 (0xfff700 + 8 * d) := BitVec.add_zero _

/-- One dword: `li a2, 0`, its bytes, then `[sd, addi, bltu]`. -/
private theorem rd_dword {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 132) (s : MachineState) (hpc : s.pc = R + 8#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + lebOff d))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * d))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 0xfffb20)
    (hbytes : ∀ i, lebOff d ≤ i → i < 440 →
      s.getByte (BitVec.ofNat 64 (0xfffca0 + i)) = lebBytes.getD i 0#8) :
    ∃ t, Steps image s (4 + 6 * (lebOff (d + 1) - lebOff d)) (4 + 6 * (lebOff (d + 1) - lebOff d)) t ∧
      t.pc = (if d + 1 < 132 then R + 8#64 else R + 48#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + lebOff (d + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * (d + 1)) ∧
      t.getReg .x12 = dwVal d ∧
      t.getReg .x15 = sbyte (lebOff (d + 1) - 1) &&& 127#64 ∧
      t.getMem (BitVec.ofNat 64 (0xfff700 + 8 * d)) = dwVal d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfff700 + 8 * d) → t.getMem a = s.getMem a) ∧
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
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * d) := by
    rw [hregB .x11 (by decide), hregD .x11 (by decide), ha1]
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 0xfffb20 := by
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
  have ht11 : t.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * (d + 1)) := by
    rw [ht, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, hs2_11, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have ht2 : t.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + lebOff (d + 1)) := by
    rw [hregT .x2 (by decide), hs2_2]
  refine ⟨t, Steps.of_eq ((hstD.trans hstB).trans hstT) (by simp [rdSymD.res, rdSymT.res]; omega)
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
    simp only [rdSymT.res, memEval, Addr.eval, E.eval, hs2_11, dw_addr d, ↓reduceIte]
    exact hs2_val
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymT.res, memEval, Addr.eval, E.eval, hs2_11, dw_addr d, ha, ↓reduceIte]
    rw [hmemB a, hmemD a]
  · exact (RegsPreserved.trans (c := [.x2, .x11, .x12, .x14, .x15]) hregD hregB (by decide) (by decide)).trans
      hregT (by decide) (by decide)

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 132) (hk' : k < 132) :
    BitVec.ofNat 64 (0xfff700 + 8 * k) ≠ BitVec.ofNat 64 (0xfff700 + 8 * d) :=
  ofNat_ne (by omega) (by omega) (by omega)

/-- A dword store below `0xfffb38` leaves the image data bytes alone. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d < 132)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfff700 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : i < 864) :
    t.getByte (BitVec.ofNat 64 (0xfffca0 + i)) = s.getByte (BitVec.ofNat 64 (0xfffca0 + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 131`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n d (s : MachineState), d + n = 131 → s.pc = R + 8#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + lebOff d) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * d) →
      s.getReg .x13 = BitVec.ofNat 64 0xfffb20 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff700 + 8 * k)) = rodataWord k) →
      (∀ i, lebOff d ≤ i → i < 864 →
        s.getByte (BitVec.ofNat 64 (0xfffca0 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (4 * (n + 1) + 6 * (440 - lebOff d)) (4 * (n + 1) + 6 * (440 - lebOff d)) t ∧
        t.pc = R + 48#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + 440) ∧
        t.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * 132) ∧
        t.getReg .x12 = 0#64 ∧ t.getReg .x15 = 0#64 ∧
        (∀ k < 131, t.getMem (BitVec.ofNat 64 (0xfff700 + 8 * k)) = rodataWord k) ∧
        (∀ i, 440 ≤ i → i < 864 →
          t.getByte (BitVec.ofNat 64 (0xfffca0 + i)) = lebBytes.getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfff700 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 ha3 hwords hbytes
    obtain rfl : d = 131 := by omega
    obtain ⟨t, hst, htpc, ht2, ht11, ht12, ht15, _, htm, hreg⟩ := rd_dword hcode 131 (by decide) s hpc hsp ha1 ha3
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

/-! ### Stage 2: the halfword groups -/

/-- The halfword `lh` loads from the bytes `lo`, `hi`. -/
def hwW (lo hi : Byte) : Word := (hi ++ lo : BitVec 16).signExtend 64

/-- The three running sums of one group: the first restarts at `0` when bit 15 is set. -/
def g1 (acc h : Word) : Word := if BitVec.slt h 0#64 = true then 0#64 else acc + (h >>> 10)
def g2 (acc h : Word) : Word := g1 acc h + (h &&& 31#64)
def g3 (acc h : Word) : Word := g2 acc h + ((h >>> 5) &&& 31#64)

/-- The table bytes the groups in `l` write, from the running sum `acc`. -/
def grpOut : Word → List Byte → List Byte
  | acc, lo :: hi :: l =>
    (g1 acc (hwW lo hi)).truncate 8 :: ((g1 acc (hwW lo hi)) >>> 8).truncate 8 ::
    (g2 acc (hwW lo hi)).truncate 8 :: ((g2 acc (hwW lo hi)) >>> 8).truncate 8 ::
    (g3 acc (hwW lo hi)).truncate 8 :: ((g3 acc (hwW lo hi)) >>> 8).truncate 8 ::
    grpOut (g3 acc (hwW lo hi)) l
  | _, _ => []

/-- Steps of the groups in `l`: `16` for a group that restarts the sum, `15` otherwise. -/
def grpCost : List Byte → Nat
  | lo :: hi :: l => (if BitVec.slt (hwW lo hi) 0#64 = true then 16 else 15) + grpCost l
  | _ => 0

def hwBytes : List Byte := (lebBytes.drop 440).take 416

theorem hwBytes_length : hwBytes.length = 416 := by decide +kernel

/-- From a cleared sum the groups rebuild table bytes `1048 ..`. -/
theorem grp_ok : grpOut 0#64 hwBytes = rodataBytes.drop 1048 := by decide +kernel

theorem grpCost_all : grpCost hwBytes = 3122 := by decide +kernel

/-- One `lh` step (sign-extended halfword load). -/
theorem Steps.of_lh {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LH rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LH rd rs1 off)) =
      some ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
/-- A halfword of an aligned dword is its two bytes. -/
private theorem extract_hw (w : Word) (p : Nat) (hp : p = 0 ∨ p = 2 ∨ p = 4 ∨ p = 6) :
    extractHalfword w (p / 2) = extractByte w (p + 1) ++ extractByte w p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases hp with rfl | rfl | rfl | rfl <;>
    simp only [extractHalfword, extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    (iterate 16 (
      cases i
      case zero => simp (config := { decide := true })
      rename_i i)
     omega)

/-- On an even address `lh` reads the two bytes there. -/
private theorem getHalfword_bytes (s : MachineState) (A : Nat) (even : A % 2 = 0) (bound : A + 1 < 2 ^ 64) :
    s.getHalfword (BitVec.ofNat 64 A) =
      s.getByte (BitVec.ofNat 64 (A + 1)) ++ s.getByte (BitVec.ofNat 64 A) := by
  have ha : (BitVec.ofNat 64 A).toNat = A := bv_ofNat_toNat_of_lt (by omega)
  have hb : (BitVec.ofNat 64 (A + 1)).toNat = A + 1 := bv_ofNat_toNat_of_lt bound
  have aligned : alignToDword (BitVec.ofNat 64 (A + 1)) = alignToDword (BitVec.ofNat 64 A) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, alignToDword_toNat, ha, hb]
    omega
  have offsets : byteOffset (BitVec.ofNat 64 (A + 1)) = byteOffset (BitVec.ofNat 64 A) + 1 := by
    rw [byteOffset_eq, byteOffset_eq, ha, hb]; omega
  have positions : byteOffset (BitVec.ofNat 64 A) = 0 ∨ byteOffset (BitVec.ofNat 64 A) = 2 ∨
      byteOffset (BitVec.ofNat 64 A) = 4 ∨ byteOffset (BitVec.ofNat 64 A) = 6 := by
    rw [byteOffset_eq, ha]; omega
  unfold MachineState.getHalfword MachineState.getByte
  rw [aligned, offsets]
  exact extract_hw _ _ positions

/-- A table byte from its decoded dword. -/
private theorem byte_of_word {t : MachineState} (k b : Nat) (hk : k < 132) (hb : b < 8)
    (h : t.getMem (BitVec.ofNat 64 (0xfff700 + 8 * k)) = rodataWord k) :
    t.getByte (BitVec.ofNat 64 (0xfff700 + (8 * k + b))) = rodataBytes.getD (8 * k + b) 0#8 := by
  have h1 := getByte_aligned_eq t DATA_BASE (by rw [DATA_BASE_toNat]; decide) k b hb
    (by rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
  have hw : DATA_BASE + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (0xfff700 + 8 * k) := bv_ofNat_add _ _
  rw [hw, h] at h1
  have h2 : t.getByte (BitVec.ofNat 64 (0xfff700 + (8 * k + b))) = extractByte (rodataWord k) b := h1
  rw [h2]
  unfold rodataWord
  rw [extractByte_bytesToWordLE _ _ hb, List.getElem?_take_of_lt hb, List.getElem?_drop,
    List.getD_eq_getElem?_getD]
  rfl

/-- `RodataAt` from the `2296` rebuilt table bytes. -/
theorem rodataAt_of_bytes {t : MachineState}
    (h : ∀ i < 2296, t.getByte (BitVec.ofNat 64 (0xfff700 + i)) = rodataBytes.getD i 0#8) : RodataAt t := by
  intro i hi
  rw [show DATA_BASE + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfff700 + i) from bv_ofNat_add _ _]
  exact h i (by omega)

set_option maxHeartbeats 2000000 in
/-- One group: `lh a4, 0(sp)`, `[addi sp, srli, add, bgez]`, `li a2, 0` when bit 15 is set, `sh`,
`[andi, add]`, `sh`, `[srli, andi, add]`, `sh`, and `[addi a1, bltu]`. -/
private theorem grp_entry {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (g : Nat) (hg : g < 208) (b0 b1 : Byte) (hpc : s.pc = R + 52#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffe58 + 2 * g))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 6 * g))
    (hb0 : s.getByte (BitVec.ofNat 64 (0xfffe58 + 2 * g)) = b0)
    (hb1 : s.getByte (BitVec.ofNat 64 (0xfffe58 + 2 * g + 1)) = b1) :
    ∃ t, Steps image s (if BitVec.slt (hwW b0 b1) 0#64 = true then 16 else 15)
        (if BitVec.slt (hwW b0 b1) 0#64 = true then 16 else 15) t ∧
      t.pc = (if g + 1 < 208 then R + 52#64 else R + 116#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffe58 + 2 * (g + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 6 * (g + 1)) ∧
      t.getReg .x12 = g3 (s.getReg .x12) (hwW b0 b1) ∧
      t.getByte (BitVec.ofNat 64 (0xfffb18 + 6 * g)) = (g1 (s.getReg .x12) (hwW b0 b1)).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffb18 + 6 * g + 1)) = ((g1 (s.getReg .x12) (hwW b0 b1)) >>> 8).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffb18 + 6 * g + 2)) = (g2 (s.getReg .x12) (hwW b0 b1)).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffb18 + 6 * g + 3)) = ((g2 (s.getReg .x12) (hwW b0 b1)) >>> 8).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffb18 + 6 * g + 4)) = (g3 (s.getReg .x12) (hwW b0 b1)).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffb18 + 6 * g + 5)) = ((g3 (s.getReg .x12) (hwW b0 b1)) >>> 8).truncate 8 ∧
      (∀ a : Word, a.toNat < 0xfffb18 + 6 * g ∨ 0xfffb18 + 6 * g + 6 ≤ a.toNat → t.getByte a = s.getByte a) ∧
      (∀ a : Word, a.toNat < 0xfffb18 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  -- `lh a4, 0(sp)`
  have hf : fetch image s = some (.base (.LH .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 13 0x00011703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffe58 + 2 * g) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 2 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hlh := Steps.of_lh hf hv
  set s1 := (s.setReg .x14 ((s.getHalfword (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 14) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_14 : s1.getReg .x14 = hwW b0 b1 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr,
      getHalfword_bytes s _ (by omega) (by omega), hb0, hb1]
    rfl
  have hs1_ne : ∀ r, r ≠ .x14 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- `[addi sp, sp, 2; srli a5, a4, 10; add a2, a2, a5; bgez a4, +8]`
  have hstE := symRun_reloc rdSymE rdIndepE (CodeAt.sub hcode 14 4 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymE.res, Oblig.all])
  set s2 := rdSymE.res.st.toState s1 (rdSymE.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with hs2
  have hregE : RegsPreserved [.x2, .x12, .x15] s1 s2 := SymState.regsPreserved rdPresE s1 _
  have hmemE : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilE s1 _
  have hs2pc : s2.pc = (if BitVec.slt (hwW b0 b1) 0#64 = true then R + 72#64 else R + 76#64) := by
    rw [hs2, SymState.toState_pc]
    simp only [rdSymE.res, E.eval, CmpOp.eval, hs1_14]
    by_cases hc : BitVec.slt (hwW b0 b1) 0#64 = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; bv_omega
    · simp only [hc, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  have hs2_2 : s2.getReg .x2 = BitVec.ofNat 64 (0xfffe58 + 2 * (g + 1)) := by
    rw [hs2, SymState.toState_getReg]
    simp only [rdSymE.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hs2_12 : s2.getReg .x12 = s.getReg .x12 + (hwW b0 b1 >>> 10) := by
    rw [hs2, SymState.toState_getReg]
    have h12 : (rdSymE.res.st.regs.get .x12).eval s1 = s1.getReg .x12 + (s1.getReg .x14 >>> 10) := rfl
    rw [h12, hs1_ne .x12 (by decide), hs1_14]
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 6 * g) := by
    rw [hregE .x11 (by decide), hs1_ne .x11 (by decide), ha1]
  have hs2_14 : s2.getReg .x14 = hwW b0 b1 := by rw [hregE .x14 (by decide), hs1_14]
  -- `li a2, 0` when bit 15 is set
  have hZ : ∃ s3, Steps image s2 (if BitVec.slt (hwW b0 b1) 0#64 = true then 1 else 0)
        (if BitVec.slt (hwW b0 b1) 0#64 = true then 1 else 0) s3 ∧
      s3.pc = R + 76#64 ∧ s3.getReg .x12 = g1 (s.getReg .x12) (hwW b0 b1) ∧
      (∀ r, r ≠ .x12 → s3.getReg r = s2.getReg r) ∧ (∀ a, s3.getMem a = s2.getMem a) := by
    by_cases hc : BitVec.slt (hwW b0 b1) 0#64 = true
    · have hpc2 : s2.pc = R + BitVec.ofNat 64 (4 * 18) := by rw [hs2pc, if_pos hc]
      have hstZ := symRun_reloc rdSymZ rdIndepZ (CodeAt.sub hcode 18 1 (by decide)) s2 hpc2
        (by simp [Result.obligs, rdSymZ.res, Oblig.all])
      refine ⟨rdSymZ.res.st.toState s2 (rdSymZ.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)),
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [if_pos hc]; exact Steps.of_eq hstZ rfl rfl
      · rw [SymState.toState_pc]; simp only [rdSymZ.res, E.eval]; bv_omega
      · rw [SymState.toState_getReg]; unfold g1; rw [if_pos hc]; simp [rdSymZ.res, RegFile.get, E.eval]
      · intro r hr
        exact SymState.regsPreserved rdPresZ s2 _ r (fun h => hr (List.mem_singleton.mp h))
      · exact SymState.memEq_of_nil rdMemNilZ s2 _
    · refine ⟨s2, ?_, ?_, ?_, fun _ _ => rfl, fun _ => rfl⟩
      · rw [if_neg hc]; exact Steps.refl _
      · rw [hs2pc, if_neg hc]
      · rw [hs2_12]; unfold g1; rw [if_neg hc]
  obtain ⟨s3, hst3, hs3pc, hs3_12, hs3r, hs3m⟩ := hZ
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 6 * g) := by
    rw [hs3r .x11 (by decide), hs2_11]
  have hs3_14 : s3.getReg .x14 = hwW b0 b1 := by rw [hs3r .x14 (by decide), hs2_14]
  have hs3_2 : s3.getReg .x2 = BitVec.ofNat 64 (0xfffe58 + 2 * (g + 1)) := by
    rw [hs3r .x2 (by decide), hs2_2]
  -- `sh a2, 0(a1)`
  obtain ⟨s4, hst4, hs4pc, hs4r, hs4lo, hs4hi, hs4o, hs4m⟩ :=
    sh_step (A := 0xfffb18 + 6 * g) (v := g1 (s.getReg .x12) (hwW b0 b1))
      (show fetch image s3 = some (.base (.SH .x11 .x12 0#12)) by
        rw [CodeAt.fetch_at hcode 19 0x00c59023#32 rfl s3 (by rw [hs3pc])]; rfl)
      (by rw [hs3_11, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero])
      (by omega) (by unfold MEMORY_BYTES; omega) hs3_12
  -- `[andi a5, a4, 31; add a2, a2, a5]`
  have hs4pc' : s4.pc = R + BitVec.ofNat 64 (4 * 20) := by rw [hs4pc, hs3pc]; bv_omega
  have hstF := symRun_reloc rdSymF rdIndepF (CodeAt.sub hcode 20 2 (by decide)) s4 hs4pc'
    (by simp [Result.obligs, rdSymF.res, Oblig.all])
  set s5 := rdSymF.res.st.toState s4 (rdSymF.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 20)) - 0x1000#64)) with hs5
  have hregF : RegsPreserved [.x12, .x15] s4 s5 := SymState.regsPreserved rdPresF s4 _
  have hmemF : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilF s4 _
  have hs5pc : s5.pc = R + 88#64 := by
    rw [hs5, SymState.toState_pc]; simp only [rdSymF.res, E.eval]; bv_omega
  have hs5_12 : s5.getReg .x12 = g2 (s.getReg .x12) (hwW b0 b1) := by
    rw [hs5, SymState.toState_getReg]
    have h12 : (rdSymF.res.st.regs.get .x12).eval s4 = s4.getReg .x12 + (s4.getReg .x14 &&& 31#64) := rfl
    rw [h12, hs4r, hs4r, hs3_12, hs3_14]; rfl
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 6 * g) := by
    rw [hregF .x11 (by decide), hs4r, hs3_11]
  have hs5_14 : s5.getReg .x14 = hwW b0 b1 := by rw [hregF .x14 (by decide), hs4r, hs3_14]
  have hs5_2 : s5.getReg .x2 = BitVec.ofNat 64 (0xfffe58 + 2 * (g + 1)) := by
    rw [hregF .x2 (by decide), hs4r, hs3_2]
  -- `sh a2, 2(a1)`
  obtain ⟨s6, hst6, hs6pc, hs6r, hs6lo, hs6hi, hs6o, hs6m⟩ :=
    sh_step (A := 0xfffb18 + 6 * g + 2) (v := g2 (s.getReg .x12) (hwW b0 b1))
      (show fetch image s5 = some (.base (.SH .x11 .x12 2#12)) by
        rw [CodeAt.fetch_at hcode 22 0x00c59123#32 rfl s5 (by rw [hs5pc])]; rfl)
      (by rw [hs5_11, show signExtend12 2#12 = 2#64 from rfl, bv_ofNat_add])
      (by omega) (by unfold MEMORY_BYTES; omega) hs5_12
  -- `[srli a5, a4, 5; andi a5, a5, 31; add a2, a2, a5]`
  have hs6pc' : s6.pc = R + BitVec.ofNat 64 (4 * 23) := by rw [hs6pc, hs5pc]; bv_omega
  have hstG := symRun_reloc rdSymG rdIndepG (CodeAt.sub hcode 23 3 (by decide)) s6 hs6pc'
    (by simp [Result.obligs, rdSymG.res, Oblig.all])
  set s7 := rdSymG.res.st.toState s6 (rdSymG.res.pc.eval s6 + ((R + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hs7
  have hregG : RegsPreserved [.x12, .x15] s6 s7 := SymState.regsPreserved rdPresG s6 _
  have hmemG : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil rdMemNilG s6 _
  have hs7pc : s7.pc = R + 104#64 := by
    rw [hs7, SymState.toState_pc]; simp only [rdSymG.res, E.eval]; bv_omega
  have hs7_12 : s7.getReg .x12 = g3 (s.getReg .x12) (hwW b0 b1) := by
    rw [hs7, SymState.toState_getReg]
    have h12 : (rdSymG.res.st.regs.get .x12).eval s6 =
        s6.getReg .x12 + ((s6.getReg .x14 >>> 5) &&& 31#64) := rfl
    rw [h12, hs6r, hs6r, hs5_12, hs5_14]; rfl
  have hs7_11 : s7.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 6 * g) := by
    rw [hregG .x11 (by decide), hs6r, hs5_11]
  have hs7_2 : s7.getReg .x2 = BitVec.ofNat 64 (0xfffe58 + 2 * (g + 1)) := by
    rw [hregG .x2 (by decide), hs6r, hs5_2]
  -- `sh a2, 4(a1)`
  obtain ⟨s8, hst8, hs8pc, hs8r, hs8lo, hs8hi, hs8o, hs8m⟩ :=
    sh_step (A := 0xfffb18 + 6 * g + 4) (v := g3 (s.getReg .x12) (hwW b0 b1))
      (show fetch image s7 = some (.base (.SH .x11 .x12 4#12)) by
        rw [CodeAt.fetch_at hcode 26 0x00c59223#32 rfl s7 (by rw [hs7pc])]; rfl)
      (by rw [hs7_11, show signExtend12 4#12 = 4#64 from rfl, bv_ofNat_add])
      (by omega) (by unfold MEMORY_BYTES; omega) hs7_12
  -- `[addi a1, a1, 6; bltu a1, sp, rodec_hw]`
  have hs8pc' : s8.pc = R + BitVec.ofNat 64 (4 * 27) := by rw [hs8pc, hs7pc]; bv_omega
  have hstJ := symRun_reloc rdSymJ rdIndepJ (CodeAt.sub hcode 27 2 (by decide)) s8 hs8pc'
    (by simp [Result.obligs, rdSymJ.res, Oblig.all])
  set t := rdSymJ.res.st.toState s8 (rdSymJ.res.pc.eval s8 + ((R + BitVec.ofNat 64 (4 * 27)) - 0x1000#64)) with ht
  have hregJ : RegsPreserved [.x11] s8 t := SymState.regsPreserved rdPresJ s8 _
  have hmemJ : ∀ a, t.getMem a = s8.getMem a := SymState.memEq_of_nil rdMemNilJ s8 _
  have hs8_11 : s8.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 6 * g) := by rw [hs8r, hs7_11]
  have hs8_2 : s8.getReg .x2 = BitVec.ofNat 64 (0xfffe58 + 2 * (g + 1)) := by rw [hs8r, hs7_2]
  refine ⟨t, Steps.of_eq
      ((((((((hlh.trans hstE).trans hst3).trans hst4).trans hstF).trans hst6).trans hstG).trans hst8).trans hstJ)
      (by by_cases hc : BitVec.slt (hwW b0 b1) 0#64 = true <;>
            simp [hc, rdSymE.res, rdSymF.res, rdSymG.res, rdSymJ.res])
      (by by_cases hc : BitVec.slt (hwW b0 b1) 0#64 = true <;>
            simp [hc, rdSymE.res, rdSymF.res, rdSymG.res, rdSymJ.res]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymJ.res, E.eval, CmpOp.eval, BinOp.eval, hs8_11, hs8_2, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfffb18 + 6 * g + 6)) (BitVec.ofNat 64 (0xfffe58 + 2 * (g + 1))) =
        decide (g + 1 < 208) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : g + 1 < 208
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregJ .x2 (by decide), hs8_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymJ.res, RegFile.get, E.eval, BinOp.eval, hs8_11, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [hregJ .x12 (by decide), hs8r, hs7_12]
  · rw [getByte_of_memEq hmemJ,
      hs8o _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      getByte_of_memEq hmemG,
      hs6o _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      getByte_of_memEq hmemF, hs4lo]
  · rw [getByte_of_memEq hmemJ,
      hs8o _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      getByte_of_memEq hmemG,
      hs6o _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      getByte_of_memEq hmemF, hs4hi]
  · rw [getByte_of_memEq hmemJ,
      hs8o _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      getByte_of_memEq hmemG, hs6lo]
  · rw [getByte_of_memEq hmemJ,
      hs8o _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      getByte_of_memEq hmemG, hs6hi]
  · rw [getByte_of_memEq hmemJ, hs8lo]
  · rw [getByte_of_memEq hmemJ, hs8hi]
  · intro a ha
    rw [getByte_of_memEq hmemJ, hs8o a (by omega) (by omega), getByte_of_memEq hmemG,
      hs6o a (by omega) (by omega), getByte_of_memEq hmemF, hs4o a (by omega) (by omega),
      getByte_of_memEq hs3m, getByte_of_memEq hmemE, getByte_of_memEq hs1_mem]
  · intro a ha
    rw [hmemJ, hs8m a (by omega), hmemG, hs6m a (by omega), hmemF, hs4m a (by omega), hs3m, hmemE, hs1_mem]
  · intro r hr
    rw [hregJ r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs8r,
      hregG r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs6r,
      hregF r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs4r,
      hs3r r (fun h => hr (by rw [h]; simp)),
      hregE r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]

/-- Groups `g .. 207`, `l` being their stream bytes. -/
private theorem grp_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ (n g : Nat) (l : List Byte) (s : MachineState), g + n + 1 = 208 → l.length = 2 * (n + 1) →
      s.pc = R + 52#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffe58 + 2 * g) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 6 * g) →
      (∀ i < l.length, s.getByte (BitVec.ofNat 64 (0xfffe58 + 2 * g + i)) = l.getD i 0#8) →
      ∃ t, Steps image s (grpCost l) (grpCost l) t ∧ t.pc = R + 116#64 ∧
        (∀ i < 6 * (n + 1), t.getByte (BitVec.ofNat 64 (0xfffb18 + 6 * g + i)) =
          (grpOut (s.getReg .x12) l).getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfffb18 + 6 * g → t.getByte a = s.getByte a) ∧
        (∀ a : Word, a.toNat < 0xfffb18 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  intro n
  induction n with
  | zero =>
    intro g l s hgn hlen hpc hsp ha1 hbytes
    rcases l with _ | ⟨b0, _ | ⟨b1, l'⟩⟩
    · have h0 : 0 = 2 * (0 + 1) := hlen
      omega
    · have h0 : 1 = 2 * (0 + 1) := hlen
      omega
    have hl' : l' = [] := by
      have h0 : l'.length + 1 + 1 = 2 * (0 + 1) := hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hl'
    obtain ⟨t, hst, htpc, _, _, _, hq0, hq1, hq2, hq3, hq4, hq5, hfr, hm, hreg⟩ :=
      grp_entry hcode s g (by omega) b0 b1 hpc hsp ha1 (hbytes 0 (Nat.succ_pos _))
        (hbytes 1 (Nat.succ_lt_succ (Nat.succ_pos _)))
    refine ⟨t, Steps.of_eq hst rfl rfl, by rw [htpc, if_neg (by omega)], ?_, fun a ha => hfr a (Or.inl ha), hm, hreg⟩
    intro i hi'
    rcases i with _ | _ | _ | _ | _ | _ | i
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3
    · exact hq4
    · exact hq5
    · omega
  | succ n ih =>
    intro g l s hgn hlen hpc hsp ha1 hbytes
    rcases l with _ | ⟨b0, _ | ⟨b1, l'⟩⟩
    · have h0 : 0 = 2 * (n + 1 + 1) := hlen
      omega
    · have h0 : 1 = 2 * (n + 1 + 1) := hlen
      omega
    have hl' : l'.length = 2 * (n + 1) := by
      have h0 : l'.length + 1 + 1 = 2 * (n + 1 + 1) := hlen
      omega
    obtain ⟨t1, hst1, ht1pc, ht1_2, ht1_11, ht1_12, hq0, hq1, hq2, hq3, hq4, hq5, hfr1, hm1, hreg1⟩ :=
      grp_entry hcode s g (by omega) b0 b1 hpc hsp ha1 (hbytes 0 (Nat.succ_pos _))
        (hbytes 1 (Nat.succ_lt_succ (Nat.succ_pos _)))
    have ht1pc' : t1.pc = R + 52#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, htout, htfr, htm, hreg⟩ := ih (g + 1) l' t1 (by omega) hl' ht1pc' ht1_2 ht1_11
      (fun i hi' => by
        rw [show 0xfffe58 + 2 * (g + 1) + i = 0xfffe58 + 2 * g + (i + 2) by omega,
          hfr1 _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
        exact hbytes (i + 2) (by show i + 2 < l'.length + 1 + 1; omega))
    refine ⟨t, Steps.of_eq (hst1.trans hst) rfl rfl, htpc, ?_, ?_,
      fun a ha => by rw [htm a ha, hm1 a ha], hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    · intro i hi'
      rcases i with _ | _ | _ | _ | _ | _ | i
      · exact (htfr _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans hq0
      · exact (htfr _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans hq1
      · exact (htfr _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans hq2
      · exact (htfr _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans hq3
      · exact (htfr _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans hq4
      · exact (htfr _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans hq5
      · have h := htout i (by omega)
        rw [ht1_12, show 0xfffb18 + 6 * (g + 1) + i = 0xfffb18 + 6 * g + (i + 6) by omega] at h
        exact h
    · intro a ha
      rw [htfr a (by omega), hfr1 a (Or.inl ha)]

/-! ### The whole decoder -/

/-- `rodec` from its entry `R` to `R + 120` (`6294` steps): `sp = DATA_BASE`, `RodataAt`, memory
below `DATA_BASE` unchanged, only `sp`, `a1`, `a2`, `a3`, `a4`, `a5` written. -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffca0#64) (hleb : LebAt s) :
    ∃ t, Steps image s 6294 6294 t ∧ t.pc = R + 120#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff700 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15] s t := by
  -- `addi a1, sp, -1440; addi a3, sp, -384`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 2 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 8#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x11, .x13] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 0xfffb20 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  -- the dword stream
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2_11, hs2_12, _, hs2w, hs2tail, hs2m, hregL⟩ :=
    rd_loop hcode 131 0 s1 rfl hs1pc
      (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_11 hs1_13 (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i h2)
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 0xfffb20 := by rw [hregL .x13 (by decide), hs1_13]
  -- `addi a1, a1, -8`
  have hstQ := symRun_reloc rdSymQ rdIndepQ (CodeAt.sub hcode 12 1 (by decide)) s2
    (by rw [hs2pc]) (by simp [Result.obligs, rdSymQ.res, Oblig.all])
  set s3 := rdSymQ.res.st.toState s2 (rdSymQ.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs3
  have hs3pc : s3.pc = R + 52#64 := by
    rw [hs3, SymState.toState_pc]; simp only [rdSymQ.res, E.eval]; bv_omega
  have hregQ : RegsPreserved [.x11] s2 s3 := SymState.regsPreserved rdPresQ s2 _
  have hmemQ : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilQ s2 _
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 6 * 0) := by
    rw [hs3, SymState.toState_getReg]; simp only [rdSymQ.res, RegFile.get, E.eval, BinOp.eval, hs2_11]; rfl
  have hs3_12 : s3.getReg .x12 = 0#64 := by rw [hregQ .x12 (by decide), hs2_12]
  -- the halfword groups
  obtain ⟨s4, hstG, hs4pc, hs4out, hs4fr, hs4m, hregG⟩ :=
    grp_loop hcode 207 0 hwBytes s3 rfl (by rw [hwBytes_length]) hs3pc
      (by rw [hregQ .x2 (by decide), hs2_2]) hs3_11
      (fun i hi' => by
        rw [hwBytes_length] at hi'
        have h := hs2tail (440 + i) (by omega) (by omega)
        rw [show 0xfffca0 + (440 + i) = 0xfffe58 + 2 * 0 + i by omega] at h
        rw [getByte_of_memEq hmemQ, h]
        exact (getD_drop_take lebBytes 440 416 i hi').symm)
  have hs4_13 : s4.getReg .x13 = BitVec.ofNat 64 0xfffb20 := by
    rw [hregG .x13 (by decide), hregQ .x13 (by decide), hs2_13]
  -- `addi sp, a3, -1056`
  have hstX := symRun_reloc rdSymX rdIndepX (CodeAt.sub hcode 29 1 (by decide)) s4
    (by rw [hs4pc]) (by simp [Result.obligs, rdSymX.res, Oblig.all])
  set t := rdSymX.res.st.toState s4 (rdSymX.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s4 t := SymState.regsPreserved rdPresX s4 _
  have hmemX : ∀ a, t.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilX s4 _
  refine ⟨t, Steps.of_eq ((((hstP.trans hstL).trans hstQ).trans hstG).trans hstX)
    (by simp [rdSymP.res, rdSymQ.res, rdSymX.res, show lebOff 0 = 0 from rfl, grpCost_all])
    (by simp [rdSymP.res, rdSymQ.res, rdSymX.res, show lebOff 0 = 0 from rfl, grpCost_all]),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymX.res, RegFile.get, E.eval, BinOp.eval, hs4_13]; rfl
  · refine rodataAt_of_bytes (fun i hi' => ?_)
    rw [getByte_of_memEq hmemX]
    by_cases h1 : i < 1048
    · rw [hs4fr _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), getByte_of_memEq hmemQ]
      have h := byte_of_word (t := s2) (i / 8) (i % 8) (by omega) (Nat.mod_lt _ (by decide))
        (hs2w (i / 8) (by omega))
      rw [show 8 * (i / 8) + i % 8 = i by omega] at h
      exact h
    · have h := hs4out (i - 1048) (by omega)
      rw [hs3_12, grp_ok, getD_drop, show 0xfffb18 + 6 * 0 + (i - 1048) = 0xfff700 + i by omega,
        show 1048 + (i - 1048) = i by omega] at h
      exact h
  · intro a ha
    rw [hmemX, hs4m a (by omega), hmemQ, hs2m a ha, hmemP]
  · have h12 : RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15] s s2 :=
      RegsPreserved.trans hregP hregL (by decide) (by decide)
    have h13 : RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15] s s3 :=
      RegsPreserved.trans h12 hregQ (by decide) (by decide)
    have h14 : RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15] s s4 :=
      RegsPreserved.trans h13 hregG (by decide) (by decide)
    exact RegsPreserved.trans h14 hregX (by decide) (by decide)

/-- The entry `jal ra, rodec`, the decoder, and its tail `j callee` (`6296` steps): the state the
original entry call would reach from a machine holding the table, with `ra`, `sp = DATA_BASE`,
`RodataAt`, and memory below `DATA_BASE` unchanged. -/
theorem rd_call {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x1 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 120#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = 0xfffca0#64) (hleb : LebAt s) :
    ∃ t, Steps image s 6296 6296 t ∧ t.pc = R + 120#64 + signExtend21 offT ∧
      t.getReg .x1 = s.pc + 4#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff700 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x11, .x12, .x13, .x14, .x15] s t := by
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

theorem codeAt_SG_rodec : CodeAt signImage 0x3520#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2376).take 30 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 30 (signImage.code.drop 2376)

theorem codeAt_SG_rodecTail : CodeAt signImage 0x3598#64 [0xa90fe06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2406).take 1 = [0xa90fe06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2406)

/-! ### The decoder in the verify image -/

theorem codeAt_VF_rodec : CodeAt verifyImage 0x2918#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1606).take 30 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 30 (verifyImage.code.drop 1606)

theorem codeAt_VF_rodecTail : CodeAt verifyImage 0x2990#64 [0xb3cff06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1636).take 1 = [0xb3cff06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1636)

end ShrincsGolfCandidate.M167_2832.Machine.Rodec
