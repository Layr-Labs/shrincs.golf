import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` start-up rodata decoder (`rodec`)

`signImage` and `verifyImage` carry `lebBytes` (1,200 bytes) instead of the 2,624-byte table
`rodataBytes`:

* a 453-byte stream for the first 1,048 table bytes (131 dwords): per dword, its value as big-endian
  7-bit groups, bit 7 set on every byte but the last (dword `0` starts with six `0x80` padding bytes);
* 403 bytes for the two cumulative `u16` tables of 403 and 213 entries (table bytes 1,048 .. 2,279).
  Byte `k` holds, in its low three bits, the increment of entry `k` of the long table and, in its
  high five bits, the increment of entry `k - 190` of the short one (zero for `k < 190`). The long
  table's one increment of 8 (entry 90) is coded as 7 there and 2 (instead of 1) at entry 91, so only
  the low byte of entry 90 comes out one short; a single `sb` puts it right afterwards;
* the last 344 table bytes (the third cumulative table) verbatim, already where they belong.

Their `dataBase` (and initial `sp`) is `0xfffb50`. The entry call goes to `rodec`, appended after
the last word, which expands the first two parts in place into the table at `DATA_BASE = 0xfff5c0`,
leaves `sp = DATA_BASE` and tail-jumps to the original callee. From there the original proofs apply
(`RodataAt`).

```
rodec:    addi a1, sp, -1424     # a1 = DATA_BASE
          addi a3, sp, -376      # a3 = DATA_BASE + 1048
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
          li   a2, 0             # running value of the long table
          li   a6, 0             # running value of the short table
          addi a1, a1, 426       # a1 = where the short table's entry k - 190 goes
inc:      lbu  a4, 0(sp)
          addi sp, sp, 1
          andi a5, a4, 7
          add  a2, a2, a5
          srli a4, a4, 3
          add  a6, a6, a4
          srli a5, a2, 8
          srli a4, a6, 8
          sb   a2, -426(a1)
          sb   a5, -425(a1)
          sb   a6, 0(a1)
          sb   a4, 1(a1)
          addi a1, a1, 2
          bltu a1, sp, inc
          li   a4, 178
          sb   a4, 180(a3)       # low byte of the long table's entry 90
          addi sp, a3, -1048     # sp = DATA_BASE
          j    <callee>
```
The dword stage writes below `0xfff9d8`, under the whole image data. In the increment stage byte `k`
is read at `0xfffd15 + k`; the long table's entry `k` is written at `0xfff9d8 + 2 * k` and the short
table's running value at `0xfffb82 + 2 * k`, 426 bytes ahead. For `k < 190` that second write is a
zero inside the long table, 213 entries ahead of where the long table is being written, and the
long table overwrites it later; from `k = 190` on it is entry `k - 190` of the short table. Both
write pointers stay at or below the byte just read, and `a1` passes the read pointer exactly after
the last increment byte (at `0xfffea8`, where the verbatim tail starts), which is the exit test.
Cost: `2 + 4 * 131 + 6 * 453 + 3 + 14 * 403 + 2 + 1 = 8892` steps and cycles, plus the call and the
tail jump (`8894`).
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

/-- Stream offset of dword `d` (`lebOff 131 = 453`). -/
def lebOffs : List Nat := [
  0, 15, 17, 18, 19, 20, 22, 25, 28, 33, 43, 50, 60, 63, 64, 65, 67, 68, 70, 71,
  72, 73, 75, 78, 81, 86, 96, 103, 113, 116, 117, 118, 120, 121, 123, 124, 125, 126, 128, 131,
  134, 139, 148, 155, 165, 168, 169, 170, 172, 173, 175, 176, 177, 178, 180, 183, 186, 191, 201, 208,
  218, 221, 222, 223, 225, 233, 234, 239, 247, 249, 254, 257, 259, 266, 274, 282, 283, 292, 298, 299,
  300, 309, 315, 316, 317, 326, 329, 330, 331, 332, 333, 334, 335, 344, 348, 349, 350, 359, 362, 363,
  364, 369, 370, 371, 372, 373, 374, 375, 376, 385, 394, 401, 402, 411, 420, 425, 426, 427, 428, 429,
  430, 433, 436, 439, 442, 443, 445, 447, 449, 451, 452, 453
]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

theorem lebBytes_length : lebBytes.length = 1200 := by decide +kernel

/-- The image data (stream, then the increment bytes) sits at `0xfffb50`, the image's `dataBase`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 1200, s.getByte (BitVec.ofNat 64 (0xfffb50 + i)) = lebBytes.getD i 0#8

/-- Stream byte `j` as `lb` loads it. -/
def sbyte (j : Nat) : Word := (lebBytes.getD j 0#8).signExtend 64

/-- One `andi`/`slli`/`or` round. -/
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) ||| (sbyte j &&& 127#64)

/-- `accStep` over stream bytes `j .. j + n - 1`. -/
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- Dword `d`: continuation bits and decoded value. -/
abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 453 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = true) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = false ∧
  accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d) = rodataWord d

theorem dwOk_all : ∀ d < 131, DwOk d := by decide +kernel

theorem lebOff_130 : lebOff 130 = 452 := by decide
theorem lebOff_131 : lebOff 131 = 453 := by decide

/-! ### Increment data facts -/

/-- The long table's running value after increment byte `b`: its low three bits are added. -/
def incStep0 (acc : Word) (b : Byte) : Word := acc + (b.zeroExtend 64 &&& 7#64)

/-- The short table's running value after increment byte `b`: its high five bits are added. -/
def incStepM (acc : Word) (b : Byte) : Word := acc + (b.zeroExtend 64 >>> 3)

/-- The bytes the `inc` loop writes at `a1 - 426` for the increment bytes `l` from running value `acc`. -/
def incOut0 (acc : Word) : List Byte → List Byte
  | [] => []
  | b :: l => (incStep0 acc b).truncate 8 :: (incStep0 acc b >>> 8).truncate 8 :: incOut0 (incStep0 acc b) l

/-- The bytes it writes at `a1`. -/
def incOutM (acc : Word) : List Byte → List Byte
  | [] => []
  | b :: l => (incStepM acc b).truncate 8 :: (incStepM acc b >>> 8).truncate 8 :: incOutM (incStepM acc b) l

/-- The 403 increment bytes. -/
def incBytes : List Byte := (lebBytes.drop 453).take 403

theorem incBytes_length : incBytes.length = 403 := by
  unfold incBytes; rw [List.length_take, List.length_drop, lebBytes_length] <;> omega

theorem incBytes_getD (i : Nat) (hi : i < 403) : incBytes.getD i 0#8 = lebBytes.getD (453 + i) 0#8 := by
  unfold incBytes
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop]

/-- The low fields rebuild the long table (403 entries), but for the low byte of entry 90 ... -/
theorem inc0_lo : (incOut0 0#64 incBytes).take 180 = (rodataBytes.drop 1048).take 180 := by
  decide +kernel

theorem inc0_hi : (incOut0 0#64 incBytes).drop 181 = (rodataBytes.drop 1229).take 625 := by
  decide +kernel

/-- ... which the `sb` after the loop writes. -/
theorem fix_byte : rodataBytes.getD 1228 0#8 = (178#64 : Word).truncate 8 := by
  decide +kernel

/-- The high fields rebuild the short table (213 entries) after 190 zero entries. -/
theorem incM_ok : (incOutM 0#64 incBytes).drop 380 = (rodataBytes.drop 1854).take 426 := by
  decide +kernel

/-- The last 344 table bytes are the data's last 344 bytes. -/
theorem raw_ok : lebBytes.drop 856 = rodataBytes.drop 2280 := by
  decide +kernel

/-! ### Memory helpers -/

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfffb50 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfffb50#64 lebBytes) := by
  intro i hi
  have hlen := lebBytes_length
  have h := getByte_writeBytesAsWords_eq s 0xfffb50#64 lebBytes (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffb50#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffb50 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffb50) :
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

/-! ### `lb` and `sb` from a register base -/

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

/-- `sb rs2, off(rs1)` with the address and the stored value known. -/
private theorem sb_step {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    {A : Nat} {v : Word}
    (hf : fetch image s = some (.base (.SB rs1 rs2 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A) (hlt : A < 0x1000000)
    (hv : s.getReg rs2 = v) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      t.getByte (BitVec.ofNat 64 A) = v.truncate 8 ∧
      (∀ a, a ≠ BitVec.ofNat 64 A → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa ≠ alignToDword (BitVec.ofNat 64 A) → t.getMem wa = s.getMem wa) := by
  have hv' : accessValid (s.getReg rs1 + signExtend12 off) 1 = true := by
    rw [hA]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst := Steps.of_sb hf hv'
  rw [hA, hv] at hst
  refine ⟨_, hst, rfl, fun r => ?_, ?_, fun a ha => ?_, fun wa hwa => ?_⟩
  · rw [MachineState.getReg_setPC]; cases r <;> rfl
  · rw [getByte_of_memEq (fun a => MachineState.getMem_setPC)]; exact getByte_setByte_eq _ _ _
  · rw [getByte_of_memEq (fun a => MachineState.getMem_setPC)]; exact getByte_setByte_ne _ _ _ _ ha
  · rw [MachineState.getMem_setPC]; exact getMem_setByte_ne _ _ _ _ hwa

/-! ### The `32` decoder words and their blocks -/

def rodecCode : List (BitVec 32) := [
  0xa7010593#32, 0xe8810693#32, 0x00000613#32, 0x00010703#32, 0x00110113#32, 0x07f77793#32,
  0x00761613#32, 0x00f66633#32, 0xfe0746e3#32, 0x00c5b023#32, 0x00858593#32, 0xfcd5eee3#32,
  0x00000613#32, 0x00000813#32, 0x1aa58593#32, 0x00014703#32, 0x00110113#32, 0x00777793#32,
  0x00f60633#32, 0x00375713#32, 0x00e80833#32, 0x00865793#32, 0x00885713#32, 0xe4c58b23#32,
  0xe4f58ba3#32, 0x01058023#32, 0x00e580a3#32, 0x00258593#32, 0xfc25e6e3#32, 0x0b200713#32,
  0x0ae68a23#32, 0xbe868113#32
]

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 2
private def rdBlkD : List (BitVec 32) := (rodecCode.drop 2).take 1
private def rdBlkB : List (BitVec 32) := (rodecCode.drop 4).take 5
private def rdBlkT : List (BitVec 32) := (rodecCode.drop 9).take 3
private def rdBlkQ : List (BitVec 32) := (rodecCode.drop 12).take 3
private def rdBlkA : List (BitVec 32) := (rodecCode.drop 16).take 7
private def rdBlkC : List (BitVec 32) := (rodecCode.drop 27).take 2
private def rdBlkF : List (BitVec 32) := (rodecCode.drop 29).take 1
private def rdBlkX : List (BitVec 32) := (rodecCode.drop 31).take 1

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 3
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 6
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 4
shrincs_block rdSymQ := symRun {} rdBlkQ 0x1000#64 4
shrincs_block rdSymA := symRun {} rdBlkA 0x1000#64 8
shrincs_block rdSymC := symRun {} rdBlkC 0x1000#64 3
shrincs_block rdSymF := symRun {} rdBlkF 0x1000#64 2
shrincs_block rdSymX := symRun {} rdBlkX 0x1000#64 2

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepQ : allPcIndep rdBlkQ = true := rfl
private theorem rdIndepA : allPcIndep rdBlkA = true := rfl
private theorem rdIndepC : allPcIndep rdBlkC = true := rfl
private theorem rdIndepF : allPcIndep rdBlkF = true := rfl
private theorem rdIndepX : allPcIndep rdBlkX = true := rfl
private theorem rdPresP : regFilePreserved [.x11, .x13] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x12] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x12, .x15] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x11] rdSymT.res.st.regs = true := rfl
private theorem rdPresQ : regFilePreserved [.x11, .x12, .x16] rdSymQ.res.st.regs = true := rfl
private theorem rdPresA : regFilePreserved [.x2, .x12, .x14, .x15, .x16] rdSymA.res.st.regs = true := rfl
private theorem rdPresC : regFilePreserved [.x11] rdSymC.res.st.regs = true := rfl
private theorem rdPresF : regFilePreserved [.x14] rdSymF.res.st.regs = true := rfl
private theorem rdPresX : regFilePreserved [.x2] rdSymX.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilQ : rdSymQ.res.st.mem = [] := rfl
private theorem rdMemNilA : rdSymA.res.st.mem = [] := rfl
private theorem rdMemNilC : rdSymC.res.st.mem = [] := rfl
private theorem rdMemNilF : rdSymF.res.st.mem = [] := rfl
private theorem rdMemNilX : rdSymX.res.st.mem = [] := rfl

/-! ### Stage 1: the dword stream -/

/-- One stream byte: `lb a4, 0(sp)` and `[addi sp, andi, slli, or, bltz]` (`6` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 453) (hpc : s.pc = R + 12#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffb50 + j)) = lebBytes.getD j 0#8) :
    ∃ t, Steps image s 6 6 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 12#64 else R + 36#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + (j + 1)) ∧
      t.getReg .x12 = accStep (s.getReg .x12) j ∧
      RegsPreserved [.x2, .x12, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 3 0x00010703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffb50 + j) := by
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
  refine ⟨t, Steps.of_eq (hlb.trans hst) (by simp [rdSymB.res]) (by simp [rdSymB.res]), ?_, ?_, ?_, ?_, ?_⟩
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
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilB s1 _ a, hs1_mem]

/-- The bytes of one dword, from stream offset `j` to its end `e`. -/
private theorem rd_bytes {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (e : Nat) (he : e ≤ 453) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = false) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = true) →
      s.pc = R + 12#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffb50 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (6 * (n + 1)) (6 * (n + 1)) t ∧ t.pc = R + 36#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + e) ∧
        t.getReg .x12 = accFrom (s.getReg .x12) j (n + 1) ∧
        RegsPreserved [.x2, .x12, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht12, hreg, hmem⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hl : BitVec.slt (sbyte j) 0#64 = false := by rw [show j = e - 1 by omega]; exact hlast
    refine ⟨t, hst, by rw [htpc, hl]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht12]; rfl, hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht112, hreg1, hmem1⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = R + 12#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht12', hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht12', ht112]; rfl

/-- One dword: `li a2, 0`, its bytes, then `[sd, addi, bltu]`. -/
private theorem rd_dword {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 131) (s : MachineState) (hpc : s.pc = R + 8#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + lebOff d))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * d))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 0xfff9d8)
    (hbytes : ∀ i, lebOff d ≤ i → i < 453 →
      s.getByte (BitVec.ofNat 64 (0xfffb50 + i)) = lebBytes.getD i 0#8) :
    ∃ t, Steps image s (4 + 6 * (lebOff (d + 1) - lebOff d)) (4 + 6 * (lebOff (d + 1) - lebOff d)) t ∧
      t.pc = (if d + 1 < 131 then R + 8#64 else R + 48#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + lebOff (d + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xfff5c0 + 8 * d)) = rodataWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfff5c0 + 8 * d) → t.getMem a = s.getMem a) ∧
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
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_12, hregB, hmemB⟩ :=
    rd_bytes hcode (lebOff (d + 1)) hle hlast (lebOff (d + 1) - lebOff d - 1) (lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * d) := by
    rw [hregB .x11 (by decide), hregD .x11 (by decide), ha1]
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 0xfff9d8 := by
    rw [hregB .x13 (by decide), hregD .x13 (by decide), ha3]
  -- `[sd a2, 0(a1); addi a1, a1, 8; bltu a1, a3, rodec_dw]`
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 9 3 (by decide)) s2
    (by rw [hs2pc]) (by
      simp only [Result.obligs, rdSymT.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_11, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymT.res.st.toState s2 (rdSymT.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 9)) - 0x1000#64)) with ht
  have hregT : RegsPreserved [.x11] s2 t := SymState.regsPreserved rdPresT s2 _
  have ht11 : t.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * (d + 1)) := by
    rw [ht, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, hs2_11, bv_ofNat_add]
    congr 1
  have ht2 : t.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + lebOff (d + 1)) := by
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
    rw [hs2_12, hs1_12, show lebOff (d + 1) - lebOff d - 1 + 1 = lebOff (d + 1) - lebOff d by omega, hval]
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
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfff5c0 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : i < 1200) :
    t.getByte (BitVec.ofNat 64 (0xfffb50 + i)) = s.getByte (BitVec.ofNat 64 (0xfffb50 + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 130`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n d (s : MachineState), d + n = 130 → s.pc = R + 8#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + lebOff d) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * d) →
      s.getReg .x13 = BitVec.ofNat 64 0xfff9d8 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff5c0 + 8 * k)) = rodataWord k) →
      (∀ i, lebOff d ≤ i → i < 1200 →
        s.getByte (BitVec.ofNat 64 (0xfffb50 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (4 * (n + 1) + 6 * (453 - lebOff d)) (4 * (n + 1) + 6 * (453 - lebOff d)) t ∧
        t.pc = R + 48#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffb50 + 453) ∧
        t.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * 131) ∧
        (∀ k < 131, t.getMem (BitVec.ofNat 64 (0xfff5c0 + 8 * k)) = rodataWord k) ∧
        (∀ i, 453 ≤ i → i < 1200 →
          t.getByte (BitVec.ofNat 64 (0xfffb50 + i)) = lebBytes.getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfff5c0 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 ha3 hwords hbytes
    obtain rfl : d = 130 := by omega
    obtain ⟨t, hst, htpc, ht2, ht11, htw, htm, hreg⟩ := rd_dword hcode 130 (by decide) s hpc hsp ha1 ha3
      (fun i h1 h2 => hbytes i h1 (by omega))
    refine ⟨t, Steps.of_eq hst (by rw [lebOff_130, lebOff_131]) (by rw [lebOff_130, lebOff_131]),
      by rw [htpc]; rfl, by rw [ht2, lebOff_131], ht11, ?_, ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = 130
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro i h1 h2
      rw [data_byte_of_store (by decide) htm i h2]
      exact hbytes i (by rw [lebOff_130]; omega) h2
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 ha3 hwords hbytes
    obtain ⟨hlt, hle, _, _, _⟩ := dwOk_all d (by omega)
    obtain ⟨t1, hst1, ht1pc, ht12, ht111, ht1w, ht1m, hreg1⟩ := rd_dword hcode d (by omega) s hpc hsp ha1 ha3
      (fun i h1 h2 => hbytes i h1 (by omega))
    have ht1pc' : t1.pc = R + 8#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht2, ht11, htw, httail, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht111
      (by rw [hreg1 .x13 (by decide), ha3])
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (dw_addr_ne hkd (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        rw [data_byte_of_store (by omega) ht1m i h2]
        exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ht11, htw, httail, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

/-! ### Stage 2: the increments -/

/-- One increment byte: `lbu a4, 0(sp)`, `[addi sp, andi, add, srli, add, srli, srli]`, the four
`sb`, and `[addi a1, bltu]` (`14` steps). -/
private theorem inc_entry {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (k : Nat) (hk : k < 403) (b : Byte) (hpc : s.pc = R + 60#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd15 + k))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfffb82 + 2 * k))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffd15 + k)) = b) :
    ∃ t, Steps image s 14 14 t ∧
      t.pc = (if k + 1 < 403 then R + 60#64 else R + 116#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffd15 + (k + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfffb82 + 2 * (k + 1)) ∧
      t.getReg .x12 = incStep0 (s.getReg .x12) b ∧
      t.getReg .x16 = incStepM (s.getReg .x16) b ∧
      t.getByte (BitVec.ofNat 64 (0xfff9d8 + 2 * k)) = (incStep0 (s.getReg .x12) b).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfff9d8 + 2 * k + 1)) = (incStep0 (s.getReg .x12) b >>> 8).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffb82 + 2 * k)) = (incStepM (s.getReg .x16) b).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffb82 + 2 * k + 1)) = (incStepM (s.getReg .x16) b >>> 8).truncate 8 ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (0xfff9d8 + 2 * k) → a ≠ BitVec.ofNat 64 (0xfff9d8 + 2 * k + 1) →
        a ≠ BitVec.ofNat 64 (0xfffb82 + 2 * k) → a ≠ BitVec.ofNat 64 (0xfffb82 + 2 * k + 1) →
        t.getByte a = s.getByte a) ∧
      (∀ a : Word, a.toNat < 0xfff9d8 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15, .x16] s t := by
  -- `lbu a4, 0(sp)`
  have hf : fetch image s = some (.base (.LBU .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 15 0x00014703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffd15 + k) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := Steps.of_lbu hf hv
  set s1 := (s.setReg .x14 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 16) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_14 : s1.getReg .x14 = b.zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]
  have hs1_ne : ∀ r, r ≠ .x14 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- `[addi sp, sp, 1; andi a5, a4, 7; add a2, a2, a5; srli a4, a4, 3; add a6, a6, a4; srli a5, a2, 8; srli a4, a6, 8]`
  have hstA := symRun_reloc rdSymA rdIndepA (CodeAt.sub hcode 16 7 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymA.res, Oblig.all])
  set s2 := rdSymA.res.st.toState s1 (rdSymA.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hs2
  have hregA : RegsPreserved [.x2, .x12, .x14, .x15, .x16] s1 s2 := SymState.regsPreserved rdPresA s1 _
  have hmemA : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilA s1 _
  have hs2pc : s2.pc = R + 92#64 := by
    rw [hs2, SymState.toState_pc]; simp only [rdSymA.res, E.eval]; bv_omega
  have hs2_2 : s2.getReg .x2 = BitVec.ofNat 64 (0xfffd15 + (k + 1)) := by
    rw [hs2, SymState.toState_getReg]
    simp only [rdSymA.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  have hs2_12 : s2.getReg .x12 = incStep0 (s.getReg .x12) b := by
    rw [hs2, SymState.toState_getReg]
    simp only [rdSymA.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x12 (by decide), hs1_14]
    rfl
  have hs2_16 : s2.getReg .x16 = incStepM (s.getReg .x16) b := by
    rw [hs2, SymState.toState_getReg]
    simp only [rdSymA.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x16 (by decide), hs1_14]
    rfl
  have hs2_15 : s2.getReg .x15 = incStep0 (s.getReg .x12) b >>> 8 := by
    rw [hs2, SymState.toState_getReg]
    simp only [rdSymA.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x12 (by decide), hs1_14]
    rfl
  have hs2_14 : s2.getReg .x14 = incStepM (s.getReg .x16) b >>> 8 := by
    rw [hs2, SymState.toState_getReg]
    simp only [rdSymA.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x16 (by decide), hs1_14]
    rfl
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfffb82 + 2 * k) := by
    rw [hregA .x11 (by decide), hs1_ne .x11 (by decide), ha1]
  -- `sb a2, -426(a1)`
  obtain ⟨s3, hst3, hs3pc, hs3r, hs3b, hs3o, hs3m⟩ :=
    sb_step (A := 0xfff9d8 + 2 * k) (v := incStep0 (s.getReg .x12) b)
      (show fetch image s2 = some (.base (.SB .x11 .x12 0xe56#12)) by
        rw [CodeAt.fetch_at hcode 23 0xe4c58b23#32 rfl s2 (by rw [hs2pc])]; rfl)
      (by rw [hs2_11, show signExtend12 0xe56#12 = 18446744073709551190#64 from rfl]; bv_omega) (by omega) hs2_12
  -- `sb a5, -425(a1)`
  obtain ⟨s4, hst4, hs4pc, hs4r, hs4b, hs4o, hs4m⟩ :=
    sb_step (A := 0xfff9d8 + 2 * k + 1) (v := incStep0 (s.getReg .x12) b >>> 8)
      (show fetch image s3 = some (.base (.SB .x11 .x15 0xe57#12)) by
        rw [CodeAt.fetch_at hcode 24 0xe4f58ba3#32 rfl s3 (by rw [hs3pc, hs2pc]; bv_omega)]; rfl)
      (by rw [hs3r, hs2_11, show signExtend12 0xe57#12 = 18446744073709551191#64 from rfl]; bv_omega) (by omega)
      (by rw [hs3r, hs2_15])
  -- `sb a6, 0(a1)`
  obtain ⟨s5, hst5, hs5pc, hs5r, hs5b, hs5o, hs5m⟩ :=
    sb_step (A := 0xfffb82 + 2 * k) (v := incStepM (s.getReg .x16) b)
      (show fetch image s4 = some (.base (.SB .x11 .x16 0#12)) by
        rw [CodeAt.fetch_at hcode 25 0x01058023#32 rfl s4 (by rw [hs4pc, hs3pc, hs2pc]; bv_omega)]; rfl)
      (by rw [hs4r, hs3r, hs2_11, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]) (by omega)
      (by rw [hs4r, hs3r, hs2_16])
  -- `sb a4, 1(a1)`
  obtain ⟨s6, hst6, hs6pc, hs6r, hs6b, hs6o, hs6m⟩ :=
    sb_step (A := 0xfffb82 + 2 * k + 1) (v := incStepM (s.getReg .x16) b >>> 8)
      (show fetch image s5 = some (.base (.SB .x11 .x14 1#12)) by
        rw [CodeAt.fetch_at hcode 26 0x00e580a3#32 rfl s5 (by rw [hs5pc, hs4pc, hs3pc, hs2pc]; bv_omega)]; rfl)
      (by rw [hs5r, hs4r, hs3r, hs2_11, show signExtend12 1#12 = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]) (by omega)
      (by rw [hs5r, hs4r, hs3r, hs2_14])
  -- `[addi a1, a1, 2; bltu a1, sp, inc]`
  have hs6pc' : s6.pc = R + BitVec.ofNat 64 (4 * 27) := by rw [hs6pc, hs5pc, hs4pc, hs3pc, hs2pc]; bv_omega
  have hstC := symRun_reloc rdSymC rdIndepC (CodeAt.sub hcode 27 2 (by decide)) s6 hs6pc'
    (by simp [Result.obligs, rdSymC.res, Oblig.all])
  set t := rdSymC.res.st.toState s6 (rdSymC.res.pc.eval s6 + ((R + BitVec.ofNat 64 (4 * 27)) - 0x1000#64)) with ht
  have hregC : RegsPreserved [.x11] s6 t := SymState.regsPreserved rdPresC s6 _
  have hmemC : ∀ a, t.getMem a = s6.getMem a := SymState.memEq_of_nil rdMemNilC s6 _
  have hs6_11 : s6.getReg .x11 = BitVec.ofNat 64 (0xfffb82 + 2 * k) := by rw [hs6r, hs5r, hs4r, hs3r, hs2_11]
  have hs6_2 : s6.getReg .x2 = BitVec.ofNat 64 (0xfffd15 + (k + 1)) := by rw [hs6r, hs5r, hs4r, hs3r, hs2_2]
  have hne01 : BitVec.ofNat 64 (0xfff9d8 + 2 * k) ≠ BitVec.ofNat 64 (0xfff9d8 + 2 * k + 1) :=
    ofNat_ne (by omega) (by omega) (by omega)
  have hne02 : BitVec.ofNat 64 (0xfff9d8 + 2 * k) ≠ BitVec.ofNat 64 (0xfffb82 + 2 * k) :=
    ofNat_ne (by omega) (by omega) (by omega)
  have hne03 : BitVec.ofNat 64 (0xfff9d8 + 2 * k) ≠ BitVec.ofNat 64 (0xfffb82 + 2 * k + 1) :=
    ofNat_ne (by omega) (by omega) (by omega)
  have hne12 : BitVec.ofNat 64 (0xfff9d8 + 2 * k + 1) ≠ BitVec.ofNat 64 (0xfffb82 + 2 * k) :=
    ofNat_ne (by omega) (by omega) (by omega)
  have hne13 : BitVec.ofNat 64 (0xfff9d8 + 2 * k + 1) ≠ BitVec.ofNat 64 (0xfffb82 + 2 * k + 1) :=
    ofNat_ne (by omega) (by omega) (by omega)
  have hne23 : BitVec.ofNat 64 (0xfffb82 + 2 * k) ≠ BitVec.ofNat 64 (0xfffb82 + 2 * k + 1) :=
    ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨t, Steps.of_eq ((((((hlb.trans hstA).trans hst3).trans hst4).trans hst5).trans hst6).trans hstC)
    (by simp [rdSymA.res, rdSymC.res]) (by simp [rdSymA.res, rdSymC.res]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymC.res, E.eval, CmpOp.eval, BinOp.eval, hs6_11, hs6_2, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfffb82 + 2 * k + 2)) (BitVec.ofNat 64 (0xfffd15 + (k + 1))) =
        decide (k + 1 < 403) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : k + 1 < 403
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregC .x2 (by decide), hs6_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymC.res, RegFile.get, E.eval, BinOp.eval, hs6_11, bv_ofNat_add]
    congr 1
  · rw [hregC .x12 (by decide), hs6r, hs5r, hs4r, hs3r, hs2_12]
  · rw [hregC .x16 (by decide), hs6r, hs5r, hs4r, hs3r, hs2_16]
  · rw [getByte_of_memEq hmemC, hs6o _ hne03, hs5o _ hne02, hs4o _ hne01, hs3b]
  · rw [getByte_of_memEq hmemC, hs6o _ hne13, hs5o _ hne12, hs4b]
  · rw [getByte_of_memEq hmemC, hs6o _ hne23, hs5b]
  · rw [getByte_of_memEq hmemC, hs6b]
  · intro a h0 h1 h2 h3
    rw [getByte_of_memEq hmemC, hs6o a h3, hs5o a h2, hs4o a h1, hs3o a h0, getByte_of_memEq hmemA,
      getByte_of_memEq hs1_mem]
  · intro a ha
    rw [hmemC, hs6m a (fun h => by rw [h, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at ha; omega),
      hs5m a (fun h => by rw [h, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at ha; omega),
      hs4m a (fun h => by rw [h, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at ha; omega),
      hs3m a (fun h => by rw [h, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at ha; omega),
      hmemA, hs1_mem]
  · intro r hr
    rw [hregC r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs6r, hs5r, hs4r, hs3r,
      hregA r (fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h <;> subst h <;> decide)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]

/-- Bytes `k .. 402`, `l` being the increment bytes left. The long table's entries `k ..` end up at
`0xfff9d8 + 2 * k ..`; of what is written 426 bytes ahead, the part from `0xfffcfe` on (the short
table) stays. -/
private theorem inc_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ (l : List Byte) (k : Nat) (s : MachineState), k + l.length = 403 → l ≠ [] →
      s.pc = R + 60#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd15 + k) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfffb82 + 2 * k) →
      (∀ i < l.length, s.getByte (BitVec.ofNat 64 (0xfffd15 + k + i)) = l.getD i 0#8) →
      ∃ t, Steps image s (14 * l.length) (14 * l.length) t ∧ t.pc = R + 116#64 ∧
        (∀ j < 2 * l.length, t.getByte (BitVec.ofNat 64 (0xfff9d8 + 2 * k + j)) =
          (incOut0 (s.getReg .x12) l).getD j 0#8) ∧
        (∀ j < 2 * l.length, 380 ≤ 2 * k + j → t.getByte (BitVec.ofNat 64 (0xfffb82 + 2 * k + j)) =
          (incOutM (s.getReg .x16) l).getD j 0#8) ∧
        (∀ a : Word, a.toNat < 0xfff9d8 + 2 * k ∨ (0xfffcfe ≤ a.toNat ∧ a.toNat < 0xfffb82 + 2 * k) ∨ 0xfffea8 ≤ a.toNat →
          t.getByte a = s.getByte a) ∧
        (∀ a : Word, a.toNat < 0xfff9d8 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15, .x16] s t := by
  intro l
  induction l with
  | nil => intro k s _ hne; exact absurd rfl hne
  | cons b l ih =>
    intro k s hkl _ hpc hsp ha1 hbytes
    have hlen : k + (l.length + 1) = 403 := hkl
    obtain ⟨t1, hst1, ht1pc, ht1_2, ht1_11, ht1_12, ht1_16, ht1lo, ht1hi, ht1loM, ht1hiM, ht1o, ht1m, hreg1⟩ :=
      inc_entry hcode s k (by omega) b hpc hsp ha1 (hbytes 0 (Nat.succ_pos _))
    have hframe : ∀ a : Word, a.toNat < 0xfff9d8 + 2 * k ∨ (0xfffcfe ≤ a.toNat ∧ a.toNat < 0xfffb82 + 2 * k) ∨ 0xfffea8 ≤ a.toNat →
        t1.getByte a = s.getByte a := fun a ha =>
      ht1o a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
        (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
        (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
        (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
    by_cases hl : l = []
    · subst hl
      have hk : k = 402 := by have h : k + (0 + 1) = 403 := hlen; omega
      refine ⟨t1, Steps.of_eq hst1 (by simp) (by simp), by rw [ht1pc, if_neg (by omega)], ?_, ?_, hframe, ht1m, hreg1⟩
      · intro j hj
        have hj2 : j < 2 := hj
        rcases j with _ | _ | j
        · exact ht1lo
        · exact ht1hi
        · omega
      · intro j hj _
        have hj2 : j < 2 := hj
        rcases j with _ | _ | j
        · exact ht1loM
        · exact ht1hiM
        · omega
    · have hlpos : 0 < l.length := by
        cases l with
        | nil => exact absurd rfl hl
        | cons _ _ => exact Nat.succ_pos _
      have ht1pc' : t1.pc = R + 60#64 := by rw [ht1pc, if_pos (by omega)]
      obtain ⟨t, hst, htpc, htout, htoutM, htlow, htm, hreg⟩ := ih (k + 1) t1 (by omega) hl ht1pc' ht1_2 ht1_11
        (fun i hi => by
          rw [show 0xfffd15 + (k + 1) + i = 0xfffd15 + k + (i + 1) by omega,
            ht1o (BitVec.ofNat 64 (0xfffd15 + k + (i + 1))) (ofNat_ne (by omega) (by omega) (by omega))
              (ofNat_ne (by omega) (by omega) (by omega)) (ofNat_ne (by omega) (by omega) (by omega))
              (ofNat_ne (by omega) (by omega) (by omega))]
          exact hbytes (i + 1) (Nat.succ_lt_succ hi))
      refine ⟨t, Steps.of_eq (hst1.trans hst) (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega),
        htpc, ?_, ?_, ?_, fun a ha => by rw [htm a ha, ht1m a ha],
        hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
      · intro j hj
        have hj' : j < 2 * (l.length + 1) := hj
        rcases j with _ | _ | j
        · exact (htlow (BitVec.ofNat 64 (0xfff9d8 + 2 * k))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1lo
        · exact (htlow (BitVec.ofNat 64 (0xfff9d8 + 2 * k + 1))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1hi
        · have h := htout j (by omega)
          rw [ht1_12, show 0xfff9d8 + 2 * (k + 1) + j = 0xfff9d8 + 2 * k + (j + 1 + 1) by omega] at h
          exact h
      · intro j hj hge
        have hj' : j < 2 * (l.length + 1) := hj
        rcases j with _ | _ | j
        · exact (htlow (BitVec.ofNat 64 (0xfffb82 + 2 * k))
            (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1loM
        · exact (htlow (BitVec.ofNat 64 (0xfffb82 + 2 * k + 1))
            (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1hiM
        · have h := htoutM j (by omega) (by omega)
          rw [ht1_16, show 0xfffb82 + 2 * (k + 1) + j = 0xfffb82 + 2 * k + (j + 1 + 1) by omega] at h
          exact h
      · intro a ha
        rw [htlow a (by omega), hframe a ha]

/-! ### The whole decoder -/

/-- `rodec` from its entry `R` to `R + 128` (`8892` steps): `sp = DATA_BASE`, `RodataAt`, memory
below `DATA_BASE` unchanged, only `sp`, `a1`, `a2`, `a3`, `a4`, `a5`, `a6` written. -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffb50#64) (hleb : LebAt s) :
    ∃ t, Steps image s 8892 8892 t ∧ t.pc = R + 128#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff5c0 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16] s t := by
  -- `addi a1, sp, -1424; addi a3, sp, -376`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 2 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 8#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x11, .x13] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (0xfff5c0 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 0xfff9d8 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  -- the dword stream
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2_11, hs2w, hs2tail, hs2m, hregL⟩ := rd_loop hcode 130 0 s1 rfl hs1pc
    (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_11 hs1_13 (fun k hk => absurd hk (Nat.not_lt_zero k))
    (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i h2)
  -- `li a2, 0; li a6, 0; addi a1, a1, 426`
  have hstQ := symRun_reloc rdSymQ rdIndepQ (CodeAt.sub hcode 12 3 (by decide)) s2
    (by rw [hs2pc]) (by simp [Result.obligs, rdSymQ.res, Oblig.all])
  set s2q := rdSymQ.res.st.toState s2 (rdSymQ.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs2q
  have hregQ : RegsPreserved [.x11, .x12, .x16] s2 s2q := SymState.regsPreserved rdPresQ s2 _
  have hmemQ : ∀ a, s2q.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilQ s2 _
  have hs2qpc : s2q.pc = R + 60#64 := by
    rw [hs2q, SymState.toState_pc]; simp only [rdSymQ.res, E.eval]; bv_omega
  have hs2q_12 : s2q.getReg .x12 = 0#64 := by
    rw [hs2q, SymState.toState_getReg]; simp [rdSymQ.res, RegFile.get, E.eval]
  have hs2q_16 : s2q.getReg .x16 = 0#64 := by
    rw [hs2q, SymState.toState_getReg]; simp [rdSymQ.res, RegFile.get, E.eval]
  have hs2q_11 : s2q.getReg .x11 = BitVec.ofNat 64 (0xfffb82 + 2 * 0) := by
    rw [hs2q, SymState.toState_getReg]; simp only [rdSymQ.res, RegFile.get, E.eval, BinOp.eval, hs2_11]; rfl
  -- the increments
  obtain ⟨s3, hstI, hs3pc, hs3out0, hs3outM, hs3low, hs3m, hregI⟩ := inc_loop hcode incBytes 0 s2q
    (by rw [incBytes_length]) (fun h => by have h2 := incBytes_length; rw [h] at h2; exact absurd h2 (by decide))
    hs2qpc (by rw [hregQ .x2 (by decide), hs2_2]) hs2q_11
    (fun i hi => by
      rw [incBytes_length] at hi
      have h := hs2tail (453 + i) (by omega) (by omega)
      rw [show 0xfffb50 + (453 + i) = 0xfffd15 + 0 + i by omega] at h
      rw [getByte_of_memEq hmemQ, h, incBytes_getD i hi])
  have hs3_13 : s3.getReg .x13 = BitVec.ofNat 64 0xfff9d8 := by
    rw [hregI .x13 (by decide), hregQ .x13 (by decide), hregL .x13 (by decide), hs1_13]
  -- `li a4, 178`
  have hstF := symRun_reloc rdSymF rdIndepF (CodeAt.sub hcode 29 1 (by decide)) s3
    (by rw [hs3pc]) (by simp [Result.obligs, rdSymF.res, Oblig.all])
  set s4 := rdSymF.res.st.toState s3 (rdSymF.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hs4
  have hregF : RegsPreserved [.x14] s3 s4 := SymState.regsPreserved rdPresF s3 _
  have hmemF : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilF s3 _
  have hs4pc : s4.pc = R + 120#64 := by
    rw [hs4, SymState.toState_pc]; simp only [rdSymF.res, E.eval]; bv_omega
  have hs4_14 : s4.getReg .x14 = 178#64 := by
    rw [hs4, SymState.toState_getReg]; simp [rdSymF.res, RegFile.get, E.eval]
  have hs4_13 : s4.getReg .x13 = BitVec.ofNat 64 0xfff9d8 := by rw [hregF .x13 (by decide), hs3_13]
  -- `sb a4, 180(a3)`
  obtain ⟨s5, hst5, hs5pc, hs5r, hs5b, hs5o, hs5m⟩ :=
    sb_step (A := 0xfffa8c) (v := 178#64)
      (show fetch image s4 = some (.base (.SB .x13 .x14 180#12)) by
        rw [CodeAt.fetch_at hcode 30 0x0ae68a23#32 rfl s4 (by rw [hs4pc])]; rfl)
      (by rw [hs4_13]; decide) (by omega) hs4_14
  have hs5pc' : s5.pc = R + BitVec.ofNat 64 (4 * 31) := by rw [hs5pc, hs4pc]; bv_omega
  have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 0xfff9d8 := by rw [hs5r, hs4_13]
  -- `addi sp, a3, -1048`
  have hstX := symRun_reloc rdSymX rdIndepX (CodeAt.sub hcode 31 1 (by decide)) s5
    hs5pc' (by simp [Result.obligs, rdSymX.res, Oblig.all])
  set t := rdSymX.res.st.toState s5 (rdSymX.res.pc.eval s5 + ((R + BitVec.ofNat 64 (4 * 31)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s5 t := SymState.regsPreserved rdPresX s5 _
  have hmemX : ∀ a, t.getMem a = s5.getMem a := SymState.memEq_of_nil rdMemNilX s5 _
  refine ⟨t, Steps.of_eq ((((((hstP.trans hstL).trans hstQ).trans hstI).trans hstF).trans hst5).trans hstX)
    (by simp [rdSymP.res, rdSymQ.res, rdSymF.res, rdSymX.res, show lebOff 0 = 0 from rfl, incBytes_length])
    (by simp [rdSymP.res, rdSymQ.res, rdSymF.res, rdSymX.res, show lebOff 0 = 0 from rfl, incBytes_length]),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymX.res, RegFile.get, E.eval, BinOp.eval, hs5_13]; rfl
  · refine rodataAt_of_words (fun k hk => ?_) (fun j hj => ?_)
    · rw [hmemX, hs5m _ (fun h => by
          have h' := congrArg BitVec.toNat h
          rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
          omega),
        hmemF, hs3m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hmemQ]
      exact hs2w k hk
    · rw [getByte_of_memEq hmemX]
      by_cases hfix : j = 180
      · subst hfix
        rw [show 0xfff9d8 + 180 = 0xfffa8c from rfl, hs5b, ← fix_byte]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [hs5o _ (ofNat_ne (by omega) (by omega) (by omega)), getByte_of_memEq hmemF]
      by_cases hj8 : j < 806
      · have h := hs3out0 j (by rw [incBytes_length]; omega)
        rw [hs2q_12, show 0xfff9d8 + 2 * 0 + j = 0xfff9d8 + j by omega] at h
        rw [h]
        by_cases hlo : j < 180
        · have e1 : (incOut0 0#64 incBytes).getD j 0#8 = ((incOut0 0#64 incBytes).take 180).getD j 0#8 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlo]
          rw [e1, inc0_lo, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlo]
        · have e1 : (incOut0 0#64 incBytes).getD j 0#8 = ((incOut0 0#64 incBytes).drop 181).getD (j - 181) 0#8 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
              show 181 + (j - 181) = j by omega]
          rw [e1, inc0_hi, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (show j - 181 < 625 by omega), List.getElem?_drop, List.getElem?_drop,
            show 1229 + (j - 181) = 1048 + j by omega]
      · by_cases hjM : j < 1232
        · have h := hs3outM (j - 426) (by rw [incBytes_length]; omega) (by omega)
          rw [hs2q_16, show 0xfffb82 + 2 * 0 + (j - 426) = 0xfff9d8 + j by omega] at h
          have e : (incOutM 0#64 incBytes).getD (j - 426) 0#8 =
              ((incOutM 0#64 incBytes).drop 380).getD (j - 806) 0#8 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
              show 380 + (j - 806) = j - 426 by omega]
          rw [h, e, incM_ok, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_take_of_lt (show j - 806 < 426 by omega), List.getElem?_drop,
            List.getElem?_drop, show 1854 + (j - 806) = 1048 + j by omega]
        · have h := hs2tail (856 + (j - 1232)) (by omega) (by omega)
          rw [show 0xfffb50 + (856 + (j - 1232)) = 0xfff9d8 + j by omega] at h
          rw [hs3low _ (Or.inr (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))),
            getByte_of_memEq hmemQ, h]
          have e : lebBytes.getD (856 + (j - 1232)) 0#8 = (lebBytes.drop 856).getD (j - 1232) 0#8 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
          rw [e, raw_ok, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
            List.getElem?_drop, show 2280 + (j - 1232) = 1048 + j by omega]
  · intro a ha
    rw [hmemX, hs5m a (fun h => by rw [h, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at ha; omega),
      hmemF, hs3m a (by omega), hmemQ, hs2m a ha, hmemP]
  · have hreg5 : RegsPreserved [] s4 s5 := fun r _ => hs5r r
    exact RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15, .x16])
      (RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15, .x16])
        (RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15, .x16])
          (RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15, .x16])
            (RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15, .x16])
              (RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15, .x16]) hregP hregL (by decide) (by decide))
              hregQ (by decide) (by decide))
            hregI (by decide) (by decide))
          hregF (by decide) (by decide))
        hreg5 (by decide) (by decide)) hregX (by decide) (by decide)

/-- The entry `jal ra, rodec`, the decoder, and its tail `j callee` (`8894` steps): the state the
original entry call would reach from a machine holding the table, with `ra`, `sp = DATA_BASE`,
`RodataAt`, and memory below `DATA_BASE` unchanged. -/
theorem rd_call {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x1 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 128#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = 0xfffb50#64) (hleb : LebAt s) :
    ∃ t, Steps image s 8894 8894 t ∧ t.pc = R + 128#64 + signExtend21 offT ∧
      t.getReg .x1 = s.pc + 4#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff5c0 → t.getMem a = s.getMem a) ∧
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

theorem codeAt_SG_rodec : CodeAt signImage 0x3218#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2182).take 32 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 32 (signImage.code.drop 2182)

/-- `j build_l3_heap` (`0x1700`). -/
theorem codeAt_SG_rodecTail : CodeAt signImage 0x3298#64 [0xc68fe06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2214).take 1 = [0xc68fe06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2214)

/-! ### The decoder in the verify image -/

theorem codeAt_VF_rodec : CodeAt verifyImage 0x27a8#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1514).take 32 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 32 (verifyImage.code.drop 1514)

/-- `j unpack_sig` (`0x1bfc`). -/
theorem codeAt_VF_rodecTail : CodeAt verifyImage 0x2828#64 [0xbd4ff06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1546).take 1 = [0xbd4ff06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1546)

end ShrincsGolfCandidate.M167_2832.Machine.Rodec
