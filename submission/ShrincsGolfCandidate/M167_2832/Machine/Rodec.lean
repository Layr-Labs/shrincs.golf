import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` start-up rodata decoder (`rodec`)

`signImage` and `verifyImage` carry `lebBytes` (864 bytes) instead of the 2,272-byte table
`rodataBytes`:

* a 461-byte stream for the first 1,040 table bytes (130 dwords): per dword, its value as big-endian
  7-bit groups, bit 7 set on every byte but the last (dword `0` starts with `0x80` padding);
* 403 bytes for the two cumulative `u16` tables (403 and 213 entries, the last 1,232 table bytes).
  Byte `k` holds, in its low three bits, the increment of entry `k` of the long table and, in its
  high five bits, the increment of entry `k - 190` of the short one (zero for `k < 190`).

Their `dataBase` (and initial `sp`) is `0xfffca0`. The entry call goes to `rodec`, appended after
the last word, which expands both parts in place into the table at `DATA_BASE = 0xfff720`, leaves
`sp = DATA_BASE` and tail-jumps to the original callee. From there the original proofs apply
(`RodataAt`).

```
rodec:    addi a1, sp, -1408     # a1 = DATA_BASE
          addi a3, sp, -368      # a3 = DATA_BASE + 1040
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
          sh   a2, -426(a1)
          sh   a6, 0(a1)
          addi a1, a1, 2
          bltu a1, sp, inc
          addi sp, a3, -1040     # sp = DATA_BASE
          j    <callee>
```
The dword stage writes below `0xfffb30`, under the whole image data. In the increment stage byte `k`
is read at `0xfffe6d + k`; the long table's entry `k` is written at `0xfffb30 + 2 * k` and the short
table's running value at `0xfffcda + 2 * k`, 426 bytes ahead. For `k < 190` that second write is a
zero inside the long table, 213 entries ahead of where the long table is being written, and the
long table overwrites it later; from `k = 190` on it is entry `k - 190` of the short table. Both
write pointers stay at or below the byte just read, and `a1` passes the read pointer exactly after
the last byte, which is the exit test. Cost: `2 + 4 * 130 + 6 * 461 + 3 + 10 * 403 + 1 = 7322` steps
and cycles, plus the call and the tail jump (`7324`).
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

/-- Stream offset of dword `d` (`lebOff 130 = 461`). -/
def lebOffs : List Nat := [
  0, 12, 14, 15, 16, 17, 19, 22, 25, 30, 40, 47, 57, 60, 61, 62, 64, 65, 67, 68,
  69, 70, 72, 75, 78, 83, 93, 100, 110, 113, 114, 115, 117, 118, 120, 121, 122, 123, 125, 128,
  131, 136, 146, 153, 163, 166, 167, 168, 170, 171, 173, 174, 175, 176, 178, 181, 185, 190, 200, 207,
  217, 220, 221, 222, 224, 232, 242, 247, 255, 257, 262, 265, 267, 274, 282, 290, 291, 300, 306, 307,
  308, 317, 323, 324, 325, 334, 337, 338, 339, 340, 341, 342, 343, 352, 356, 357, 358, 367, 370, 371,
  372, 377, 378, 379, 380, 381, 382, 383, 384, 393, 402, 409, 410, 419, 428, 433, 434, 435, 436, 437,
  438, 441, 444, 447, 451, 452, 454, 456, 458, 460, 461
]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

theorem lebBytes_length : lebBytes.length = 864 := by decide +kernel

/-- The image data (stream, then the increment bytes) sits at `0xfffca0`, the image's `dataBase`. -/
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

/-- Dword `d`: continuation bits and decoded value. -/
abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 461 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = true) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = false ∧
  accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d) = rodataWord d

theorem dwOk_all : ∀ d < 130, DwOk d := by decide +kernel

theorem lebOff_129 : lebOff 129 = 460 := by decide
theorem lebOff_130 : lebOff 130 = 461 := by decide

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

/-- The low fields rebuild the long table (403 entries). -/
theorem inc0_ok : incOut0 0#64 (lebBytes.drop 461) = (rodataBytes.drop 1040).take 806 := by
  decide +kernel

/-- The high fields rebuild the short table (213 entries) after 190 zero entries. -/
theorem incM_ok : (incOutM 0#64 (lebBytes.drop 461)).drop 380 = rodataBytes.drop 1846 := by
  decide +kernel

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

/-- `RodataAt` from the `130` decoded dwords and the `1232` rebuilt table bytes. -/
theorem rodataAt_of_words {t : MachineState}
    (h : ∀ k < 130, t.getMem (BitVec.ofNat 64 (0xfff720 + 8 * k)) = rodataWord k)
    (htail : ∀ j < 1232,
      t.getByte (BitVec.ofNat 64 (0xfffb30 + j)) = (rodataBytes.drop 1040).getD j 0#8) : RodataAt t := by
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
    rw [show 0xfffb30 + (i - 1040) = 0xfff720 + i by omega, List.getD_eq_getElem?_getD,
      List.getElem?_drop, show 1040 + (i - 1040) = i by omega] at h1
    rw [show DATA_BASE + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfff720 + i) from bv_ofNat_add _ _, h1,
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

/-- For an even byte offset, the halfword update writes the low and high
bytes of the source register into two consecutive little-endian lanes. -/
private theorem replaceHalfword_bytes (w v : Word) (p : Nat) (hp : p < 8) (he : p % 2 = 0) :
    replaceHalfword w (p / 2) (v.truncate 16) =
      replaceByte (replaceByte w p (v.truncate 8)) (p+1) ((v >>> 8).truncate 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [replaceByte_getLsbD _ (p+1) _ (by omega) i hi,
      replaceByte_getLsbD _ p _ hp i hi]
  have hmask (j : Nat) (hj : j < 64) : (0xffff#64).getLsbD j = decide (j < 16) := by
    change (BitVec.ofNat 64 (2 ^ 16 - 1)).getLsbD j = _
    rw [BitVec.getLsbD_ofNat]
    simp only [hj, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  have hpos : p / 2 * 16 = p * 8 := by omega
  unfold replaceHalfword
  simp only [hpos, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  rw [hmask _ (by omega)]
  by_cases lo : i < p * 8
  · simp [lo, show ¬ (p*8 ≤ i) by omega, show ¬ ((p+1)*8 ≤ i) by omega]
  · have ge : p*8 ≤ i := by omega
    by_cases first : i < p*8 + 8
    · simp [lo, ge, first, show ¬ ((p+1)*8 ≤ i) by omega,
        show i-p*8 < 8 by omega, show i-p*8 < 16 by omega, show i-p*8 < 64 by omega]
    · by_cases second : i < (p+1)*8 + 8
      · simp [lo, second, show (p+1)*8 ≤ i by omega,
          show i-((p+1)*8) < 8 by omega, show i-p*8 < 16 by omega,
          show i-p*8 < 64 by omega, show 8+(i-((p+1)*8)) = i-p*8 by omega]
      · simp [lo, ge, first, second, show (p+1)*8 ≤ i by omega,
          show ¬ (i-p*8 < 16) by omega]

/-- The two lanes belong to the same aligned doubleword. No other word changes. -/
private theorem halfword_mem (s : MachineState) (A : Nat) (v : Word)
    (bound : A + 2 ≤ MEMORY_BYTES) (even : A % 2 = 0) :
    ∀ a, (s.setHalfword (BitVec.ofNat 64 A) (v.truncate 16)).getMem a =
      ((s.setByte (BitVec.ofNat 64 A) (v.truncate 8)).setByte (BitVec.ofNat 64 (A+1))
        ((v >>> 8).truncate 8)).getMem a := by
  have limit : A + 2 ≤ 2^24 := bound
  have base : (BitVec.ofNat 64 A).toNat = A := bv_ofNat_toNat_of_lt (by omega)
  have succ : (BitVec.ofNat 64 (A+1)).toNat = A+1 := bv_ofNat_toNat_of_lt (by omega)
  have sameWord : alignToDword (BitVec.ofNat 64 (A+1)) = alignToDword (BitVec.ofNat 64 A) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, alignToDword_toNat, base, succ]; omega
  have lane : byteOffset (BitVec.ofNat 64 (A+1)) = byteOffset (BitVec.ofNat 64 A) + 1 := by
    rw [byteOffset_eq, byteOffset_eq, base, succ]; omega
  have laneEven : byteOffset (BitVec.ofNat 64 A) % 2 = 0 := by
    rw [byteOffset_eq, base]; omega
  intro a
  simp only [MachineState.setHalfword, MachineState.setByte, sameWord, lane,
    MachineState.getMem_setMem_eq]
  by_cases ha : a = alignToDword (BitVec.ofNat 64 A)
  · subst a
    simpa only [MachineState.getMem_setMem_eq] using
      replaceHalfword_bytes (s.getMem (alignToDword (BitVec.ofNat 64 A))) v
        (byteOffset (BitVec.ofNat 64 A)) (byteOffset_lt_8 _) laneEven
  · simp only [MachineState.getMem_setMem_ne ha]

/-- One successful aligned SH, with the two byte observations and the memory frame
used by the decoder invariant. -/
private theorem sh_step {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    {A : Nat} {v : Word}
    (hf : fetch image s = some (.base (.SH rs1 rs2 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A)
    (bound : A + 2 ≤ MEMORY_BYTES) (even : A % 2 = 0) (hv : s.getReg rs2 = v) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      t.getByte (BitVec.ofNat 64 A) = v.truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (A+1)) = (v >>> 8).truncate 8 ∧
      (∀ a, a ≠ BitVec.ofNat 64 A → a ≠ BitVec.ofNat 64 (A+1) → t.getByte a = s.getByte a) ∧
      (∀ a : Word, a ≠ alignToDword (BitVec.ofNat 64 A) → t.getMem a = s.getMem a) := by
  have limit : A + 2 ≤ 2^24 := bound
  have valid : accessValid (s.getReg rs1 + signExtend12 off) 2 = true := by
    rw [hA]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · exact bound
    · exact even
  let t := (s.setHalfword (BitVec.ofNat 64 A) (v.truncate 16)).setPC (s.pc + 4)
  have hs : ordinaryStep s (.base (.SH rs1 rs2 off)) = some t := by
    rw [classify_sound (m := .store .h rs1 rs2 (signExtend12 off)) rfl s]
    rw [hA] at valid
    simp only [Micro.exec, StoreKind.width, valid, if_true, StoreKind.write, hA, hv, t]
  have frame := halfword_mem s A v bound even
  have bytes := getByte_of_memEq (s := (s.setByte (BitVec.ofNat 64 A) (v.truncate 8)).setByte
      (BitVec.ofNat 64 (A+1)) ((v >>> 8).truncate 8)) (t := t)
    (fun a => (MachineState.getMem_setPC).trans (frame a))
  refine ⟨t, Steps.step hf hs (Steps.refl _), rfl, fun r => ?_, ?_, ?_, ?_, ?_⟩
  · change ((s.setHalfword _ _).setPC _).getReg r = _
    rw [MachineState.getReg_setPC]; cases r <;> rfl
  · rw [bytes, getByte_setByte_ne _ _ _ _ (ofNat_ne (by omega) (by omega) (by omega)),
      getByte_setByte_eq]
  · rw [bytes, getByte_setByte_eq]
  · intro a h0 h1; rw [bytes, getByte_setByte_ne _ _ _ _ h1, getByte_setByte_ne _ _ _ _ h0]
  · intro a ha; exact MachineState.getMem_setMem_ne ha

/-! ### The `26` decoder words and their blocks -/

def rodecCode : List (BitVec 32) := [
  0xa8010593#32, 0xe9010693#32, 0x00000613#32, 0x00010703#32, 0x00110113#32, 0x07f77793#32,
  0x00761613#32, 0x00f66633#32, 0xfe0746e3#32, 0x00c5b023#32, 0x00858593#32, 0xfcd5eee3#32,
  0x00000613#32, 0x00000813#32, 0x1aa58593#32, 0x00014703#32, 0x00110113#32, 0x00777793#32,
  0x00f60633#32, 0x00375713#32, 0x00e80833#32, 0xe4c59b23#32,
  0x01059023#32, 0x00258593#32, 0xfc25eee3#32, 0xbf068113#32
]

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 2
private def rdBlkD : List (BitVec 32) := (rodecCode.drop 2).take 1
private def rdBlkB : List (BitVec 32) := (rodecCode.drop 4).take 5
private def rdBlkT : List (BitVec 32) := (rodecCode.drop 9).take 3
private def rdBlkQ : List (BitVec 32) := (rodecCode.drop 12).take 3
private def rdBlkA : List (BitVec 32) := (rodecCode.drop 16).take 5
private def rdBlkC : List (BitVec 32) := (rodecCode.drop 23).take 2
private def rdBlkX : List (BitVec 32) := (rodecCode.drop 25).take 1

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 3
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 6
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 4
shrincs_block rdSymQ := symRun {} rdBlkQ 0x1000#64 4
shrincs_block rdSymA := symRun {} rdBlkA 0x1000#64 6
shrincs_block rdSymC := symRun {} rdBlkC 0x1000#64 3
shrincs_block rdSymX := symRun {} rdBlkX 0x1000#64 2

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepQ : allPcIndep rdBlkQ = true := rfl
private theorem rdIndepA : allPcIndep rdBlkA = true := rfl
private theorem rdIndepC : allPcIndep rdBlkC = true := rfl
private theorem rdIndepX : allPcIndep rdBlkX = true := rfl
private theorem rdPresP : regFilePreserved [.x11, .x13] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x12] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x12, .x15] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x11] rdSymT.res.st.regs = true := rfl
private theorem rdPresQ : regFilePreserved [.x11, .x12, .x16] rdSymQ.res.st.regs = true := rfl
private theorem rdPresA : regFilePreserved [.x2, .x12, .x14, .x15, .x16] rdSymA.res.st.regs = true := rfl
private theorem rdPresC : regFilePreserved [.x11] rdSymC.res.st.regs = true := rfl
private theorem rdPresX : regFilePreserved [.x2] rdSymX.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilQ : rdSymQ.res.st.mem = [] := rfl
private theorem rdMemNilA : rdSymA.res.st.mem = [] := rfl
private theorem rdMemNilC : rdSymC.res.st.mem = [] := rfl
private theorem rdMemNilX : rdSymX.res.st.mem = [] := rfl

/-! ### Stage 1: the dword stream -/

/-- One stream byte: `lb a4, 0(sp)` and `[addi sp, andi, slli, or, bltz]` (`6` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 461) (hpc : s.pc = R + 12#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffca0 + j)) = lebBytes.getD j 0#8) :
    ∃ t, Steps image s 6 6 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 12#64 else R + 36#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + (j + 1)) ∧
      t.getReg .x12 = accStep (s.getReg .x12) j ∧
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
    (e : Nat) (he : e ≤ 461) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = false) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = true) →
      s.pc = R + 12#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffca0 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (6 * (n + 1)) (6 * (n + 1)) t ∧ t.pc = R + 36#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + e) ∧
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
    (d : Nat) (hd : d < 130) (s : MachineState) (hpc : s.pc = R + 8#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + lebOff d))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfff720 + 8 * d))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 0xfffb30)
    (hbytes : ∀ i, lebOff d ≤ i → i < 461 →
      s.getByte (BitVec.ofNat 64 (0xfffca0 + i)) = lebBytes.getD i 0#8) :
    ∃ t, Steps image s (4 + 6 * (lebOff (d + 1) - lebOff d)) (4 + 6 * (lebOff (d + 1) - lebOff d)) t ∧
      t.pc = (if d + 1 < 130 then R + 8#64 else R + 48#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + lebOff (d + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfff720 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xfff720 + 8 * d)) = rodataWord d ∧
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
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_12, hregB, hmemB⟩ :=
    rd_bytes hcode (lebOff (d + 1)) hle hlast (lebOff (d + 1) - lebOff d - 1) (lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfff720 + 8 * d) := by
    rw [hregB .x11 (by decide), hregD .x11 (by decide), ha1]
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 0xfffb30 := by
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
  have ht11 : t.getReg .x11 = BitVec.ofNat 64 (0xfff720 + 8 * (d + 1)) := by
    rw [ht, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, hs2_11, bv_ofNat_add]
    congr 1
  have ht2 : t.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + lebOff (d + 1)) := by
    rw [hregT .x2 (by decide), hs2_2]
  refine ⟨t, Steps.of_eq ((hstD.trans hstB).trans hstT) (by simp [rdSymD.res, rdSymT.res]; omega)
    (by simp [rdSymD.res, rdSymT.res]; omega), ?_, ht2, ht11, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, hs2_11, hs2_13, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfff720 + 8 * d + 8)) (BitVec.ofNat 64 0xfffb30) =
        decide (d + 1 < 130) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : d + 1 < 130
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

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 130) (hk' : k < 130) :
    BitVec.ofNat 64 (0xfff720 + 8 * k) ≠ BitVec.ofNat 64 (0xfff720 + 8 * d) :=
  ofNat_ne (by omega) (by omega) (by omega)

/-- A dword store below `0xfffb30` leaves the image data bytes alone. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d < 130)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfff720 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : i < 864) :
    t.getByte (BitVec.ofNat 64 (0xfffca0 + i)) = s.getByte (BitVec.ofNat 64 (0xfffca0 + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 129`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n d (s : MachineState), d + n = 129 → s.pc = R + 8#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + lebOff d) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfff720 + 8 * d) →
      s.getReg .x13 = BitVec.ofNat 64 0xfffb30 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff720 + 8 * k)) = rodataWord k) →
      (∀ i, lebOff d ≤ i → i < 864 →
        s.getByte (BitVec.ofNat 64 (0xfffca0 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (4 * (n + 1) + 6 * (461 - lebOff d)) (4 * (n + 1) + 6 * (461 - lebOff d)) t ∧
        t.pc = R + 48#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffca0 + 461) ∧
        t.getReg .x11 = BitVec.ofNat 64 (0xfff720 + 8 * 130) ∧
        (∀ k < 130, t.getMem (BitVec.ofNat 64 (0xfff720 + 8 * k)) = rodataWord k) ∧
        (∀ i, 461 ≤ i → i < 864 →
          t.getByte (BitVec.ofNat 64 (0xfffca0 + i)) = lebBytes.getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfff720 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 ha3 hwords hbytes
    obtain rfl : d = 129 := by omega
    obtain ⟨t, hst, htpc, ht2, ht11, htw, htm, hreg⟩ := rd_dword hcode 129 (by decide) s hpc hsp ha1 ha3
      (fun i h1 h2 => hbytes i h1 (by omega))
    refine ⟨t, Steps.of_eq hst (by rw [lebOff_129, lebOff_130]) (by rw [lebOff_129, lebOff_130]),
      by rw [htpc]; rfl, by rw [ht2, lebOff_130], ht11, ?_, ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = 129
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro i h1 h2
      rw [data_byte_of_store (by decide) htm i h2]
      exact hbytes i (by rw [lebOff_129]; omega) h2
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

/-- One increment byte: `lbu a4, 0(sp)`, `[addi sp, andi, add, srli, add]`, two aligned
`sh` instructions, and `[addi a1, bltu]` (`10` steps). -/
private theorem inc_entry {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (k : Nat) (hk : k < 403) (b : Byte) (hpc : s.pc = R + 60#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffe6d + k))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfffcda + 2 * k))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffe6d + k)) = b) :
    ∃ t, Steps image s 10 10 t ∧
      t.pc = (if k + 1 < 403 then R + 60#64 else R + 100#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffe6d + (k + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfffcda + 2 * (k + 1)) ∧
      t.getReg .x12 = incStep0 (s.getReg .x12) b ∧
      t.getReg .x16 = incStepM (s.getReg .x16) b ∧
      t.getByte (BitVec.ofNat 64 (0xfffb30 + 2 * k)) = (incStep0 (s.getReg .x12) b).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffb30 + 2 * k + 1)) = (incStep0 (s.getReg .x12) b >>> 8).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffcda + 2 * k)) = (incStepM (s.getReg .x16) b).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffcda + 2 * k + 1)) = (incStepM (s.getReg .x16) b >>> 8).truncate 8 ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (0xfffb30 + 2 * k) → a ≠ BitVec.ofNat 64 (0xfffb30 + 2 * k + 1) →
        a ≠ BitVec.ofNat 64 (0xfffcda + 2 * k) → a ≠ BitVec.ofNat 64 (0xfffcda + 2 * k + 1) →
        t.getByte a = s.getByte a) ∧
      (∀ a : Word, a.toNat < 0xfffb30 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15, .x16] s t := by
  -- `lbu a4, 0(sp)`
  have hf : fetch image s = some (.base (.LBU .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 15 0x00014703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffe6d + k) := by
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
  -- `[addi sp, sp, 1; andi a5, a4, 7; add a2, a2, a5; srli a4, a4, 3; add a6, a6, a4]`
  have hstA := symRun_reloc rdSymA rdIndepA (CodeAt.sub hcode 16 5 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymA.res, Oblig.all])
  set s2 := rdSymA.res.st.toState s1 (rdSymA.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hs2
  have hregA : RegsPreserved [.x2, .x12, .x14, .x15, .x16] s1 s2 := SymState.regsPreserved rdPresA s1 _
  have hmemA : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilA s1 _
  have hs2pc : s2.pc = R + 84#64 := by
    rw [hs2, SymState.toState_pc]; simp only [rdSymA.res, E.eval]; bv_omega
  have hs2_2 : s2.getReg .x2 = BitVec.ofNat 64 (0xfffe6d + (k + 1)) := by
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
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfffcda + 2 * k) := by
    rw [hregA .x11 (by decide), hs1_ne .x11 (by decide), ha1]
  -- Halfword destinations are even at every iteration, including the final one.
  obtain ⟨s3, hst3, hs3pc, hs3r, hs3lo, hs3hi, hs3o, hs3m⟩ :=
    sh_step (A := 0xfffb30 + 2 * k) (v := incStep0 (s.getReg .x12) b)
      (show fetch image s2 = some (.base (.SH .x11 .x12 0xe56#12)) by
        rw [CodeAt.fetch_at hcode 21 0xe4c59b23#32 rfl s2 (by rw [hs2pc])]; rfl)
      (by rw [hs2_11, show signExtend12 0xe56#12 = 18446744073709551190#64 from rfl]; bv_omega)
      (by unfold MEMORY_BYTES; omega) (by omega) hs2_12
  obtain ⟨s6, hst6, hs6pc, hs6r, hs6lo, hs6hi, hs6o, hs6m⟩ :=
    sh_step (A := 0xfffcda + 2 * k) (v := incStepM (s.getReg .x16) b)
      (show fetch image s3 = some (.base (.SH .x11 .x16 0#12)) by
        rw [CodeAt.fetch_at hcode 22 0x01059023#32 rfl s3 (by rw [hs3pc, hs2pc]; bv_omega)]; rfl)
      (by rw [hs3r, hs2_11, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero])
      (by unfold MEMORY_BYTES; omega) (by omega) (by rw [hs3r, hs2_16])
  -- `[addi a1, a1, 2; bltu a1, sp, inc]`
  have hs6pc' : s6.pc = R + BitVec.ofNat 64 (4 * 23) := by rw [hs6pc, hs3pc, hs2pc]; bv_omega
  have hstC := symRun_reloc rdSymC rdIndepC (CodeAt.sub hcode 23 2 (by decide)) s6 hs6pc'
    (by simp [Result.obligs, rdSymC.res, Oblig.all])
  set t := rdSymC.res.st.toState s6 (rdSymC.res.pc.eval s6 + ((R + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with ht
  have hregC : RegsPreserved [.x11] s6 t := SymState.regsPreserved rdPresC s6 _
  have hmemC : ∀ a, t.getMem a = s6.getMem a := SymState.memEq_of_nil rdMemNilC s6 _
  have hs6_11 : s6.getReg .x11 = BitVec.ofNat 64 (0xfffcda + 2 * k) := by rw [hs6r, hs3r, hs2_11]
  have hs6_2 : s6.getReg .x2 = BitVec.ofNat 64 (0xfffe6d + (k + 1)) := by rw [hs6r, hs3r, hs2_2]
  have hne02 : BitVec.ofNat 64 (0xfffb30 + 2 * k) ≠ BitVec.ofNat 64 (0xfffcda + 2 * k) :=
    ofNat_ne (by omega) (by omega) (by omega)
  have hne03 : BitVec.ofNat 64 (0xfffb30 + 2 * k) ≠ BitVec.ofNat 64 (0xfffcda + 2 * k + 1) :=
    ofNat_ne (by omega) (by omega) (by omega)
  have hne12 : BitVec.ofNat 64 (0xfffb30 + 2 * k + 1) ≠ BitVec.ofNat 64 (0xfffcda + 2 * k) :=
    ofNat_ne (by omega) (by omega) (by omega)
  have hne13 : BitVec.ofNat 64 (0xfffb30 + 2 * k + 1) ≠ BitVec.ofNat 64 (0xfffcda + 2 * k + 1) :=
    ofNat_ne (by omega) (by omega) (by omega)
  refine ⟨t, Steps.of_eq ((((hlb.trans hstA).trans hst3).trans hst6).trans hstC)
    (by simp [rdSymA.res, rdSymC.res]) (by simp [rdSymA.res, rdSymC.res]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymC.res, E.eval, CmpOp.eval, BinOp.eval, hs6_11, hs6_2, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfffcda + 2 * k + 2)) (BitVec.ofNat 64 (0xfffe6d + (k + 1))) =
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
  · rw [hregC .x12 (by decide), hs6r, hs3r, hs2_12]
  · rw [hregC .x16 (by decide), hs6r, hs3r, hs2_16]
  · rw [getByte_of_memEq hmemC, hs6o _ hne02 hne03, hs3lo]
  · rw [getByte_of_memEq hmemC, hs6o _ hne12 hne13, hs3hi]
  · rw [getByte_of_memEq hmemC, hs6lo]
  · rw [getByte_of_memEq hmemC, hs6hi]
  · intro a h0 h1 h2 h3
    rw [getByte_of_memEq hmemC, hs6o a h2 h3, hs3o a h0 h1, getByte_of_memEq hmemA,
      getByte_of_memEq hs1_mem]
  · intro a ha
    rw [hmemC, hs6m a (fun h => by rw [h, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at ha; omega),
      hs3m a (fun h => by rw [h, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at ha; omega),
      hmemA, hs1_mem]
  · intro r hr
    rw [hregC r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs6r, hs3r,
      hregA r (fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h | h <;> subst h <;> decide)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]

/-- Bytes `k .. 402`, `l` being the increment bytes left. The long table's entries `k ..` end up at
`0xfffb30 + 2 * k ..`; of what is written 426 bytes ahead, the part from `0xfffe56` on (the short
table) stays. -/
private theorem inc_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ (l : List Byte) (k : Nat) (s : MachineState), k + l.length = 403 → l ≠ [] →
      s.pc = R + 60#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffe6d + k) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfffcda + 2 * k) →
      (∀ i < l.length, s.getByte (BitVec.ofNat 64 (0xfffe6d + k + i)) = l.getD i 0#8) →
      ∃ t, Steps image s (10 * l.length) (10 * l.length) t ∧ t.pc = R + 100#64 ∧
        (∀ j < 2 * l.length, t.getByte (BitVec.ofNat 64 (0xfffb30 + 2 * k + j)) =
          (incOut0 (s.getReg .x12) l).getD j 0#8) ∧
        (∀ j < 2 * l.length, 380 ≤ 2 * k + j → t.getByte (BitVec.ofNat 64 (0xfffcda + 2 * k + j)) =
          (incOutM (s.getReg .x16) l).getD j 0#8) ∧
        (∀ a : Word, a.toNat < 0xfffb30 + 2 * k ∨ (0xfffe56 ≤ a.toNat ∧ a.toNat < 0xfffcda + 2 * k) →
          t.getByte a = s.getByte a) ∧
        (∀ a : Word, a.toNat < 0xfffb30 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15, .x16] s t := by
  intro l
  induction l with
  | nil => intro k s _ hne; exact absurd rfl hne
  | cons b l ih =>
    intro k s hkl _ hpc hsp ha1 hbytes
    have hlen : k + (l.length + 1) = 403 := hkl
    obtain ⟨t1, hst1, ht1pc, ht1_2, ht1_11, ht1_12, ht1_16, ht1lo, ht1hi, ht1loM, ht1hiM, ht1o, ht1m, hreg1⟩ :=
      inc_entry hcode s k (by omega) b hpc hsp ha1 (hbytes 0 (Nat.succ_pos _))
    have hframe : ∀ a : Word, a.toNat < 0xfffb30 + 2 * k ∨ (0xfffe56 ≤ a.toNat ∧ a.toNat < 0xfffcda + 2 * k) →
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
          rw [show 0xfffe6d + (k + 1) + i = 0xfffe6d + k + (i + 1) by omega,
            ht1o (BitVec.ofNat 64 (0xfffe6d + k + (i + 1))) (ofNat_ne (by omega) (by omega) (by omega))
              (ofNat_ne (by omega) (by omega) (by omega)) (ofNat_ne (by omega) (by omega) (by omega))
              (ofNat_ne (by omega) (by omega) (by omega))]
          exact hbytes (i + 1) (Nat.succ_lt_succ hi))
      refine ⟨t, Steps.of_eq (hst1.trans hst) (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega),
        htpc, ?_, ?_, ?_, fun a ha => by rw [htm a ha, ht1m a ha],
        hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
      · intro j hj
        have hj' : j < 2 * (l.length + 1) := hj
        rcases j with _ | _ | j
        · exact (htlow (BitVec.ofNat 64 (0xfffb30 + 2 * k))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1lo
        · exact (htlow (BitVec.ofNat 64 (0xfffb30 + 2 * k + 1))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1hi
        · have h := htout j (by omega)
          rw [ht1_12, show 0xfffb30 + 2 * (k + 1) + j = 0xfffb30 + 2 * k + (j + 1 + 1) by omega] at h
          exact h
      · intro j hj hge
        have hj' : j < 2 * (l.length + 1) := hj
        rcases j with _ | _ | j
        · exact (htlow (BitVec.ofNat 64 (0xfffcda + 2 * k))
            (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1loM
        · exact (htlow (BitVec.ofNat 64 (0xfffcda + 2 * k + 1))
            (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1hiM
        · have h := htoutM j (by omega) (by omega)
          rw [ht1_16, show 0xfffcda + 2 * (k + 1) + j = 0xfffcda + 2 * k + (j + 1 + 1) by omega] at h
          exact h
      · intro a ha
        rw [htlow a (by omega), hframe a ha]

/-! ### The whole decoder -/

/-- `rodec` from its entry `R` to `R + 104` (`7322` steps): `sp = DATA_BASE`, `RodataAt`, memory
below `DATA_BASE` unchanged, only `sp`, `a1`, `a2`, `a3`, `a4`, `a5`, `a6` written. -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffca0#64) (hleb : LebAt s) :
    ∃ t, Steps image s 7322 7322 t ∧ t.pc = R + 104#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff720 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16] s t := by
  -- `addi a1, sp, -1408; addi a3, sp, -368`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 2 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 8#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x11, .x13] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (0xfff720 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 0xfffb30 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  -- the dword stream
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2_11, hs2w, hs2tail, hs2m, hregL⟩ := rd_loop hcode 129 0 s1 rfl hs1pc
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
  have hs2q_11 : s2q.getReg .x11 = BitVec.ofNat 64 (0xfffcda + 2 * 0) := by
    rw [hs2q, SymState.toState_getReg]; simp only [rdSymQ.res, RegFile.get, E.eval, BinOp.eval, hs2_11]; rfl
  -- the increments
  have hlenI : (lebBytes.drop 461).length = 403 := by rw [List.length_drop, lebBytes_length]
  obtain ⟨s3, hstI, hs3pc, hs3out0, hs3outM, _, hs3m, hregI⟩ := inc_loop hcode (lebBytes.drop 461) 0 s2q
    (by rw [hlenI]) (fun h => by have h2 := hlenI; rw [h] at h2; exact absurd h2 (by decide)) hs2qpc
    (by rw [hregQ .x2 (by decide), hs2_2]) hs2q_11
    (fun i hi => by
      rw [hlenI] at hi
      have h := hs2tail (461 + i) (by omega) (by omega)
      rw [show 0xfffca0 + (461 + i) = 0xfffe6d + 0 + i by omega] at h
      rw [getByte_of_memEq hmemQ, h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop])
  have hs3_13 : s3.getReg .x13 = BitVec.ofNat 64 0xfffb30 := by
    rw [hregI .x13 (by decide), hregQ .x13 (by decide), hregL .x13 (by decide), hs1_13]
  -- `addi sp, a3, -1040`
  have hstX := symRun_reloc rdSymX rdIndepX (CodeAt.sub hcode 25 1 (by decide)) s3
    (by rw [hs3pc]) (by simp [Result.obligs, rdSymX.res, Oblig.all])
  set t := rdSymX.res.st.toState s3 (rdSymX.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s3 t := SymState.regsPreserved rdPresX s3 _
  have hmemX : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilX s3 _
  refine ⟨t, Steps.of_eq ((((hstP.trans hstL).trans hstQ).trans hstI).trans hstX)
    (by simp [rdSymP.res, rdSymQ.res, rdSymX.res, show lebOff 0 = 0 from rfl, hlenI])
    (by simp [rdSymP.res, rdSymQ.res, rdSymX.res, show lebOff 0 = 0 from rfl, hlenI]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymX.res, RegFile.get, E.eval, BinOp.eval, hs3_13]; rfl
  · refine rodataAt_of_words (fun k hk => ?_) (fun j hj => ?_)
    · rw [hmemX, hs3m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hmemQ]; exact hs2w k hk
    · rw [getByte_of_memEq hmemX]
      by_cases hj8 : j < 806
      · have h := hs3out0 j (by rw [hlenI]; omega)
        rw [hs2q_12, inc0_ok, show 0xfffb30 + 2 * 0 + j = 0xfffb30 + j by omega] at h
        rw [h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj8]
      · have h := hs3outM (j - 426) (by rw [hlenI]; omega) (by omega)
        rw [hs2q_16, show 0xfffcda + 2 * 0 + (j - 426) = 0xfffb30 + j by omega] at h
        have e : (incOutM 0#64 (lebBytes.drop 461)).getD (j - 426) 0#8 =
            ((incOutM 0#64 (lebBytes.drop 461)).drop 380).getD (j - 806) 0#8 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
            show 380 + (j - 806) = j - 426 by omega]
        rw [h, e, incM_ok, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
          List.getElem?_drop, show 1846 + (j - 806) = 1040 + j by omega]
  · intro a ha; rw [hmemX, hs3m a (by omega), hmemQ, hs2m a ha, hmemP]
  · exact RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15, .x16])
      (RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15, .x16])
        (RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15, .x16])
          (RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15, .x16]) hregP hregL (by decide) (by decide))
          hregQ (by decide) (by decide))
        hregI (by decide) (by decide)) hregX (by decide) (by decide)

/-- The entry `jal ra, rodec`, the decoder, and its tail `j callee` (`7324` steps): the state the
original entry call would reach from a machine holding the table, with `ra`, `sp = DATA_BASE`,
`RodataAt`, and memory below `DATA_BASE` unchanged. -/
theorem rd_call {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x1 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 104#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = 0xfffca0#64) (hleb : LebAt s) :
    ∃ t, Steps image s 7324 7324 t ∧ t.pc = R + 104#64 + signExtend21 offT ∧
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
  have h : (signImage.code.drop 2180).take 26 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 26 (signImage.code.drop 2180)

/-- `j build_l3_heap` (`0x1700`). -/
theorem codeAt_SG_rodecTail : CodeAt signImage 0x3278#64 [0xc88fe06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2206).take 1 = [0xc88fe06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2206)

/-! ### The decoder in the verify image -/

theorem codeAt_VF_rodec : CodeAt verifyImage 0x27a0#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1512).take 26 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 26 (verifyImage.code.drop 1512)

/-- `j unpack_sig` (`0x1bfc`). -/
theorem codeAt_VF_rodecTail : CodeAt verifyImage 0x2808#64 [0xbf4ff06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1538).take 1 = [0xbf4ff06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1538)

end ShrincsGolfCandidate.M167_2832.Machine.Rodec
