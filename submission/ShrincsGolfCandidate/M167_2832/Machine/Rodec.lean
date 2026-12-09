import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` start-up table decoder (`rodec`)

Port of the decoder of entry b5e8e3c8 (`Machine/Rodec.lean` there) to the images of entry 5f53475c:
`signImage` and `verifyImage` carry `lebBytes` (999 bytes) instead of `imgDataBytes`
(`ckptBytes ++ rodataBytes`, 2,680 bytes):

* a 687-byte stream for the first 1,432 bytes of `imgDataBytes` (179 dwords: the 384-byte
  checkpoint table and the first 1,048 table bytes). Each is a big-endian string of 7-bit groups;
  the last byte has bit 7 set. Read with `lb`, the last byte counts as `group - 128`, so the
  accumulator ends as `D = groups - 128`. `D + 96` in `-32 .. -1` means "copy the dword that many
  places back"; otherwise `D + 96` is the dword itself;
* 312 increment bytes for the three cumulative `u16` tables of 312, 168 and 144 entries. Byte `k`
  holds, in its low three bits, the step to entry `k` of the long table and, in its high five bits,
  the step from entry `k` to entry `k + 1` of the other two tables taken together. The running value
  of those two is reduced modulo 2,048 before each step, which takes it from the middle table's last
  entry, 2,048, to the last table's first, 0. The last step takes it to 512, the long table's last
  entry: the two running values are equal there and at no earlier byte.

Their `dataBase` (and initial `sp`) is `0xfffc10`. The entry call goes to `rodec`, appended after
the last word, which expands the data in place into the tables at `CKPT_BASE = 0xfff580` and
`DATA_BASE = 0xfff700`, leaves `sp = CKPT_BASE` and tail-jumps to the original callee. `a6` and
`a7` must be zero on entry. From there the original proofs apply (`CkptAt`, `RodataAt`).

```
rodec:    addi a3, sp, -248      # a3 = CKPT_BASE + 1432 = 0xfffb18
          addi a1, a3, -1432     # a1 = CKPT_BASE
rodec_dw: li   a2, 0
rodec_b:  lb   a4, 0(sp)
          addi sp, sp, 1
          slli a2, a2, 7
          add  a2, a2, a4
          bgez a4, rodec_b
          addi a5, a2, 96
          bltu a5, a4, store     # a copy has one byte, so a2 = a4 and a5 = a4 + 96 does not wrap
          slli a5, a5, 3
          add  a5, a5, a1
          ld   a5, 0(a5)
store:    sd   a5, 0(a1)
          addi a1, a1, 8
          bltu a1, a3, rodec_dw
inc:      lbu  a4, 0(sp)
          addi sp, sp, 1
          andi a5, a4, 7
          add  a6, a6, a5        # running value of the long table
          sh   a6, 0(a1)
          sh   a7, 624(a1)
          srli a4, a4, 3
          andi a7, a7, 2047
          add  a7, a7, a4        # next value of the other two
          addi a1, a1, 2
          bne  a6, a7, inc       # equal only after the last byte
          addi sp, a3, -1432     # sp = CKPT_BASE (a3 is kept by the increment stage)
          j    <callee>
```
The dword stage writes below `0xfffb18`, under the image data. In the increment stage byte `k` is
read at `0xfffebf + k`, and the two running values are written at `0xfffb18 + 2 * k` and
`0xfffd88 + 2 * k`. The second write pointer only passes the read pointer after the last byte
(`0xfffebf` is the lowest read base for which this holds).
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

/-- Stream offset of dword `d` (`lebOff 179 = 687`). -/
def lebOffs : List Nat := [
  0, 1, 2, 12, 14, 23, 27, 37, 42, 52, 58, 68, 74, 83, 90, 100, 107, 117, 124, 133,
  140, 150, 157, 167, 174, 183, 190, 199, 206, 216, 223, 233, 240, 241, 242, 251, 255, 264, 270, 280,
  287, 297, 304, 314, 321, 331, 338, 347, 354, 355, 357, 358, 359, 360, 362, 365, 368, 373, 383, 384,
  394, 397, 398, 399, 401, 402, 403, 404, 405, 406, 407, 408, 411, 412, 413, 414, 415, 416, 417, 418,
  420, 421, 423, 424, 425, 426, 428, 431, 434, 439, 448, 455, 465, 468, 469, 470, 472, 473, 475, 476,
  477, 478, 479, 480, 483, 484, 485, 486, 487, 488, 489, 491, 493, 502, 503, 509, 517, 519, 524, 527,
  530, 537, 545, 553, 554, 563, 568, 569, 570, 579, 583, 584, 585, 594, 596, 597, 598, 599, 600, 601,
  602, 611, 613, 614, 615, 624, 626, 627, 628, 633, 634, 635, 636, 637, 638, 639, 640, 641, 650, 656,
  657, 658, 659, 663, 664, 665, 666, 667, 668, 671, 674, 677, 680, 681, 682, 683, 684, 685, 686, 687
]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

/-- How many dwords back dword `d` is copied from; `0` for a literal. -/
def cpDists : List Nat := [
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 27, 0,
  0, 0, 0, 0, 16, 16, 2, 16, 16, 16, 16, 0, 16, 16, 16, 16, 16, 16, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 0, 0, 16, 0, 0, 32,
  32, 32, 32, 0, 32, 32, 32, 32, 32, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 10, 0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 2, 1, 1,
  0, 0, 3, 1, 0, 0, 3, 1, 0, 2, 1, 1, 16, 2, 1, 1, 28, 0, 0, 4,
  28, 1, 0, 4, 12, 2, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 11
]

def cpDist (d : Nat) : Nat := cpDists.getD d 0

theorem lebBytes_length : lebBytes.length = 999 := by decide +kernel

/-- The image data (stream, then the increment bytes) sits at `0xfffc10`, the image's `dataBase`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 999, s.getByte (BitVec.ofNat 64 (0xfffc10 + i)) = lebBytes.getD i 0#8

/-- Stream byte `j` as `lb` loads it. -/
def sbyte (j : Nat) : Word := (lebBytes.getD j 0#8).signExtend 64

/-- One `slli`/`add` round. -/
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) + sbyte j

/-- `accStep` over stream bytes `j .. j + n - 1`. -/
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- The dwords the first stage writes: the first 179 dwords of `imgDataBytes`. -/
abbrev decWord (d : Nat) : Word := bytesToWordLE ((imgDataBytes.drop (8 * d)).take 8)

/-- `a2` after the bytes of dword `d`. -/
def dwAcc (d : Nat) : Word := accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d)

/-- Dword `d`: last-byte marks, and the literal or the copy. -/
abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 687 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = false) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = true ∧
  (if cpDist d = 0 then
    BitVec.ult (dwAcc d + 96#64) (sbyte (lebOff (d + 1) - 1)) = true ∧ dwAcc d + 96#64 = decWord d
  else
    BitVec.ult (dwAcc d + 96#64) (sbyte (lebOff (d + 1) - 1)) = false ∧ cpDist d ≤ d ∧
      ((dwAcc d + 96#64) <<< 3) + BitVec.ofNat 64 (0xfff580 + 8 * d) = BitVec.ofNat 64 (0xfff580 + 8 * (d - cpDist d)) ∧
      decWord (d - cpDist d) = decWord d)

theorem dwOk_all : ∀ d < 179, DwOk d := by decide +kernel

theorem lebOff_179 : lebOff 179 = 687 := by decide +kernel

/-- Steps for dword `d`, and for dwords `d .. d + n - 1`. -/
def dwSteps (d : Nat) : Nat := 6 + 5 * (lebOff (d + 1) - lebOff d) + if cpDist d = 0 then 0 else 3

def dwStepsFrom (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dwSteps d + dwStepsFrom (d + 1) n

theorem dwStepsFrom_all : dwStepsFrom 0 179 = 4701 := by decide +kernel

/-! ### Increment data facts -/

/-- The long table's running value after increment byte `b`: its low three bits are added. -/
def incStep0 (acc : Word) (b : Byte) : Word := acc + (b.zeroExtend 64 &&& 7#64)

/-- The other running value: reduced modulo 2,048, then the high five bits of `b` are added. -/
def incStepM (acc : Word) (b : Byte) : Word := (acc &&& 2047#64) + (b.zeroExtend 64 >>> 3)

/-- The bytes the `inc` loop writes at `a1` for the increment bytes `l` from running value `acc`. -/
def incOut0 (acc : Word) : List Byte → List Byte
  | [] => []
  | b :: l => (incStep0 acc b).truncate 8 :: (incStep0 acc b >>> 8).truncate 8 :: incOut0 (incStep0 acc b) l

/-- The bytes it writes at `a1 + 624`: each value is stored before its step. -/
def incOutM (acc : Word) : List Byte → List Byte
  | [] => []
  | b :: l => acc.truncate 8 :: (acc >>> 8).truncate 8 :: incOutM (incStepM acc b) l

/-- The two running values differ until the last byte and are equal there: the `inc` loop's exit test. -/
def incExit (acc accM : Word) : List Byte → Bool
  | [] => true
  | b :: l => (incStep0 acc b == incStepM accM b) == l.isEmpty && incExit (incStep0 acc b) (incStepM accM b) l

/-- The 312 increment bytes. -/
def incBytes : List Byte := lebBytes.drop 687

theorem incBytes_length : incBytes.length = 312 := by
  unfold incBytes; rw [List.length_drop, lebBytes_length]

theorem incBytes_getD (i : Nat) : incBytes.getD i 0#8 = lebBytes.getD (687 + i) 0#8 := by
  unfold incBytes; rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD]

theorem incExit_ok : incExit 0#64 0#64 incBytes = true := by decide +kernel

/-- The long table. -/
theorem inc0_ok : incOut0 0#64 incBytes = (rodataBytes.drop 1048).take 624 := by
  decide +kernel

/-- The other two tables. -/
theorem incM_ok : incOutM 0#64 incBytes = rodataBytes.drop 1672 := by
  decide +kernel

/-! ### Memory helpers -/

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfffc10 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfffc10#64 lebBytes) := by
  intro i hi
  have hlen := lebBytes_length
  have h := getByte_writeBytesAsWords_eq s 0xfffc10#64 lebBytes (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffc10#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffc10 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffc10) :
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

/-- Byte `n < 1432` of `imgDataBytes` from the `179` decoded dwords. -/
theorem img_byte_of_words {t : MachineState}
    (h : ∀ k < 179, t.getMem (BitVec.ofNat 64 (0xfff580 + 8 * k)) = decWord k) (n : Nat) (hn : n < 1432) :
    t.getByte (BitVec.ofNat 64 (0xfff580 + n)) = imgDataBytes.getD n 0#8 := by
  have hb : n % 8 < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq t CKPT_BASE (by rw [CKPT_BASE_toNat]; decide) (n / 8) (n % 8) hb
    (by rw [CKPT_BASE_toNat]; unfold CKPT_LO; omega)
  have ha : BitVec.ofNat 64 (CKPT_BASE.toNat + (8 * (n / 8) + n % 8)) = BitVec.ofNat 64 (0xfff580 + n) := by
    rw [CKPT_BASE_toNat, show 8 * (n / 8) + n % 8 = n by omega]
  have hw : CKPT_BASE + BitVec.ofNat 64 (8 * (n / 8)) = BitVec.ofNat 64 (0xfff580 + 8 * (n / 8)) :=
    bv_ofNat_add _ _
  rw [ha, hw, h (n / 8) (by omega)] at h1
  rw [h1]
  show extractByte (bytesToWordLE ((imgDataBytes.drop (8 * (n / 8))).take 8)) (n % 8) = _
  rw [extractByte_bytesToWordLE _ _ hb, List.getElem?_take_of_lt hb, List.getElem?_drop,
    List.getD_eq_getElem?_getD, show 8 * (n / 8) + n % 8 = n by omega]
  rfl

/-- `RodataAt` and `CkptAt` from the `179` decoded dwords and the `1248` rebuilt table bytes. -/
theorem tables_of_words {t : MachineState}
    (h : ∀ k < 179, t.getMem (BitVec.ofNat 64 (0xfff580 + 8 * k)) = decWord k)
    (htail : ∀ j < 1248,
      t.getByte (BitVec.ofNat 64 (0xfffb18 + j)) = (rodataBytes.drop 1048).getD j 0#8) :
    RodataAt t ∧ CkptAt t := by
  have hcl := ckptBytes_length
  have hrl := rodataBytes_length
  constructor
  · intro i hi
    have haddr : DATA_BASE + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfff580 + (384 + i)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE]; omega
    rw [haddr]
    by_cases hlo : i < 1048
    · rw [img_byte_of_words h (384 + i) (by omega)]
      simp only [imgDataBytes, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega : ckptBytes.length ≤ 384 + i), hcl, Nat.add_sub_cancel_left]
    · have h1 := htail (i - 1048) (by omega)
      rw [show 0xfffb18 + (i - 1048) = 0xfff580 + (384 + i) by omega, List.getD_eq_getElem?_getD,
        List.getElem?_drop, show 1048 + (i - 1048) = i by omega] at h1
      rw [h1, List.getD_eq_getElem?_getD]
  · intro i hi
    rw [show CKPT_BASE + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfff580 + i) from bv_ofNat_add _ _,
      img_byte_of_words h i (by omega)]
    simp only [imgDataBytes, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : i < ckptBytes.length)]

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

/-! ### `ld` and `sh` from a register base -/

private theorem ld_step {image : Image} {s : MachineState} {rd rs1 : Reg} {A : Nat} (hrd : rd ≠ .x0)
    (hf : fetch image s = some (.base (.LD rd rs1 0#12)))
    (hA : s.getReg rs1 = BitVec.ofNat 64 A) (hlt : A + 8 ≤ 0x1000000) (h8 : A % 8 = 0) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ t.getReg rd = s.getMem (BitVec.ofNat 64 A) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hA' : s.getReg rs1 + signExtend12 0#12 = BitVec.ofNat 64 A := by
    rw [hA, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg rs1 + signExtend12 0#12) 8 = true := by
    rw [hA']
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8
  have hs : ordinaryStep s (.base (.LD rd rs1 0#12)) =
      some ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 0#12))).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .d rd rs1 (signExtend12 0#12)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, Steps.step hf hs (Steps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA']
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem extractByte_replaceHalfword (w : Word) (hp bp : Nat) (hhp : hp < 4) (hbp : bp < 8)
    (h : BitVec 16) :
    extractByte (replaceHalfword w hp h) bp =
      if bp = 2 * hp then h.truncate 8
      else if bp = 2 * hp + 1 then (h >>> 8).truncate 8
      else extractByte w bp := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk : bp * 8 + i < 64 := by omega
  have hsh : (0xFFFF#64 : Word).getLsbD (bp * 8 + i - hp * 16) = decide (bp * 8 + i - hp * 16 < 16) := by
    rw [show (0xFFFF#64 : Word) = BitVec.ofNat 64 (2 ^ 16 - 1) from rfl, BitVec.getLsbD_ofNat]
    simp only [show bp * 8 + i - hp * 16 < 64 by omega, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  by_cases h0 : bp = 2 * hp
  · rw [if_pos h0]
    have h65 : (0xFFFF#64 : Word).getLsbD i = true := by
      rw [← show bp * 8 + i - hp * 16 = i by omega, hsh]; simp; omega
    simp [extractByte, replaceHalfword, BitVec.truncate, BitVec.zeroExtend,
      hi, hk, show ¬(bp * 8 + i < hp * 16) by omega,
      show bp * 8 + i - hp * 16 = i by omega, show i < 64 by omega, h65]
  · rw [if_neg h0]
    by_cases h1 : bp = 2 * hp + 1
    · rw [if_pos h1]
      have h65 : (0xFFFF#64 : Word).getLsbD (8 + i) = true := by
        rw [← show bp * 8 + i - hp * 16 = 8 + i by omega, hsh]; simp; omega
      simp [extractByte, replaceHalfword, BitVec.truncate, BitVec.zeroExtend,
        hi, hk, show ¬(bp * 8 + i < hp * 16) by omega,
        show bp * 8 + i - hp * 16 = 8 + i by omega, show 8 + i < 64 by omega, h65]
    · rw [if_neg h1]
      by_cases hlt : bp * 8 + i < hp * 16
      · simp [extractByte, replaceHalfword, BitVec.truncate, BitVec.zeroExtend, hi, hk, hlt]
      · have hge : ¬(bp * 8 + i - hp * 16 < 16) := by omega
        have h65f : (0xFFFF#64 : Word).getLsbD (bp * 8 + i - hp * 16) = false := by
          rw [hsh]; simp [hge]
        have hzero : h.getLsbD (bp * 8 + i - hp * 16) = false := by
          rw [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt h) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp only [extractByte, replaceHalfword, BitVec.truncate, BitVec.zeroExtend,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
          BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not,
          hi, hk, hlt, h65f, hzero, decide_true, decide_false,
          Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_false, Bool.or_false]

private theorem getByte_setHalfword (s : MachineState) (a : Word) (h : BitVec 16)
    (ha2 : a.toNat % 2 = 0) (_haLt : a.toNat + 2 ≤ 2 ^ 64) (b : Word) :
    (s.setHalfword a h).getByte b =
      if b = a then h.truncate 8
      else if b = a + 1#64 then (h >>> 8).truncate 8
      else s.getByte b := by
  have ha1_toNat : (a + 1#64).toNat = a.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hbo_a : byteOffset a < 8 ∧ byteOffset a % 2 = 0 := by rw [byteOffset_eq]; omega
  have hbo_b : byteOffset b < 8 := by rw [byteOffset_eq]; omega
  have ha_split : a.toNat = (alignToDword a).toNat + byteOffset a := by rw [alignToDword_toNat, byteOffset_eq]; omega
  have hb_split : b.toNat = (alignToDword b).toNat + byteOffset b := by rw [alignToDword_toNat, byteOffset_eq]; omega
  unfold MachineState.getByte MachineState.setHalfword
  by_cases hwa : alignToDword b = alignToDword a
  · rw [hwa, MachineState.getMem_setMem_eq,
      extractByte_replaceHalfword _ _ _ (by omega) hbo_b h]
    have hwa_nat : (alignToDword b).toNat = (alignToDword a).toNat := congrArg BitVec.toNat hwa
    have h2 : 2 * (byteOffset a / 2) = byteOffset a := by omega
    rw [h2]
    by_cases h0 : byteOffset b = byteOffset a
    · have hba : b = a := BitVec.eq_of_toNat_eq (by omega)
      rw [if_pos h0, if_pos hba]
    · have hne0 : b ≠ a := fun hba => h0 (by rw [hba])
      rw [if_neg h0, if_neg hne0]
      by_cases h1 : byteOffset b = byteOffset a + 1
      · have hba1 : b = a + 1#64 := BitVec.eq_of_toNat_eq (by omega)
        rw [if_pos h1, if_pos hba1]
      · have hne1 : b ≠ a + 1#64 := fun hba1 => h1 (by have := congrArg BitVec.toNat hba1; omega)
        rw [if_neg h1, if_neg hne1]
  · rw [MachineState.getMem_setMem_ne hwa]
    have hne0 : b ≠ a := fun hba => hwa (by rw [hba])
    have hne1 : b ≠ a + 1#64 := fun hba1 => hwa (by
      apply BitVec.eq_of_toNat_eq
      rw [hba1, alignToDword_toNat, alignToDword_toNat, ha1_toNat]; omega)
    rw [if_neg hne0, if_neg hne1]

/-- `sh rs2, off(rs1)` with the address and the stored value known. -/
private theorem sh_step {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    {A : Nat} {v : Word}
    (hf : fetch image s = some (.base (.SH rs1 rs2 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A) (hlt : A + 2 ≤ 0x1000000) (h2 : A % 2 = 0)
    (hv : s.getReg rs2 = v) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      t.getByte (BitVec.ofNat 64 A) = v.truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (A + 1)) = (v >>> 8).truncate 8 ∧
      (∀ a, a ≠ BitVec.ofNat 64 A → a ≠ BitVec.ofNat 64 (A + 1) → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa ≠ alignToDword (BitVec.ofNat 64 A) → t.getMem wa = s.getMem wa) := by
  have hAn : (BitVec.ofNat 64 A).toNat = A := bv_ofNat_toNat_of_lt (by omega)
  have hv' : accessValid (s.getReg rs1 + signExtend12 off) 2 = true := by
    rw [hA]
    apply accessValid_of_nat
    · rw [hAn]; unfold MEMORY_BYTES; omega
    · rw [hAn]; exact h2
  have hs : ordinaryStep s (.base (.SH rs1 rs2 off)) =
      some ((s.setHalfword (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 16)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv', execInstrBr]
  have hst := Steps.step hf hs (Steps.refl _)
  rw [hA, hv] at hst
  have hb := getByte_setHalfword s (BitVec.ofNat 64 A) (v.truncate 16) (by rw [hAn]; exact h2) (by rw [hAn]; omega)
  rw [show BitVec.ofNat 64 A + 1#64 = BitVec.ofNat 64 (A + 1) from bv_ofNat_add A 1] at hb
  refine ⟨_, hst, rfl, fun r => ?_, ?_, ?_, fun a h0 h1 => ?_, fun wa hwa => ?_⟩
  · rw [MachineState.getReg_setPC]; cases r <;> rfl
  · rw [getByte_of_memEq (fun a => MachineState.getMem_setPC), hb, if_pos rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi, show i < 16 by omega]
  · rw [getByte_of_memEq (fun a => MachineState.getMem_setPC), hb,
      if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi, show 8 + i < 16 by omega]
  · rw [getByte_of_memEq (fun a => MachineState.getMem_setPC), hb, if_neg h0, if_neg h1]
  · rw [MachineState.getMem_setPC]; exact MachineState.getMem_setMem_ne hwa

/-! ### The `28` decoder words and their blocks -/

def rodecCode : List (BitVec 32) := [
  0xf0810693#32, 0xa6868593#32, 0x00000613#32, 0x00010703#32, 0x00110113#32, 0x00761613#32,
  0x00e60633#32, 0xfe0758e3#32, 0x06060793#32, 0x00e7e863#32, 0x00379793#32, 0x00b787b3#32,
  0x0007b783#32, 0x00f5b023#32, 0x00858593#32, 0xfcd5e6e3#32, 0x00014703#32, 0x00110113#32,
  0x00777793#32, 0x00f80833#32, 0x01059023#32, 0x27159823#32, 0x00375713#32, 0x7ff8f893#32,
  0x00e888b3#32, 0x00258593#32, 0xfd181ce3#32, 0xa6868113#32
]

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 2
private def rdBlkD : List (BitVec 32) := (rodecCode.drop 2).take 1
private def rdBlkB : List (BitVec 32) := (rodecCode.drop 4).take 4
private def rdBlkT : List (BitVec 32) := (rodecCode.drop 8).take 2
private def rdBlkC : List (BitVec 32) := (rodecCode.drop 10).take 2
private def rdBlkW : List (BitVec 32) := (rodecCode.drop 13).take 3
private def rdBlkA : List (BitVec 32) := (rodecCode.drop 17).take 3
private def rdBlkN : List (BitVec 32) := (rodecCode.drop 22).take 5
private def rdBlkX : List (BitVec 32) := (rodecCode.drop 27).take 1

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 3
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 5
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 3
shrincs_block rdSymC := symRun {} rdBlkC 0x1000#64 3
shrincs_block rdSymW := symRun {} rdBlkW 0x1000#64 4
shrincs_block rdSymA := symRun {} rdBlkA 0x1000#64 4
shrincs_block rdSymN := symRun {} rdBlkN 0x1000#64 6
shrincs_block rdSymX := symRun {} rdBlkX 0x1000#64 2

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepC : allPcIndep rdBlkC = true := rfl
private theorem rdIndepW : allPcIndep rdBlkW = true := rfl
private theorem rdIndepA : allPcIndep rdBlkA = true := rfl
private theorem rdIndepN : allPcIndep rdBlkN = true := rfl
private theorem rdIndepX : allPcIndep rdBlkX = true := rfl
private theorem rdPresP : regFilePreserved [.x11, .x13] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x12] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x12] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x15] rdSymT.res.st.regs = true := rfl
private theorem rdPresC : regFilePreserved [.x15] rdSymC.res.st.regs = true := rfl
private theorem rdPresW : regFilePreserved [.x11] rdSymW.res.st.regs = true := rfl
private theorem rdPresA : regFilePreserved [.x2, .x15, .x16] rdSymA.res.st.regs = true := rfl
private theorem rdPresN : regFilePreserved [.x11, .x14, .x17] rdSymN.res.st.regs = true := rfl
private theorem rdPresX : regFilePreserved [.x2] rdSymX.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilT : rdSymT.res.st.mem = [] := rfl
private theorem rdMemNilC : rdSymC.res.st.mem = [] := rfl
private theorem rdMemNilA : rdSymA.res.st.mem = [] := rfl
private theorem rdMemNilN : rdSymN.res.st.mem = [] := rfl
private theorem rdMemNilX : rdSymX.res.st.mem = [] := rfl

/-! ### Stage 1: the dword stream -/

/-- One stream byte: `lb a4, 0(sp)` and `[addi sp, slli, add, bgez]` (`5` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 687) (hpc : s.pc = R + 12#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffc10 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffc10 + j)) = lebBytes.getD j 0#8) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 32#64 else R + 12#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffc10 + (j + 1)) ∧
      t.getReg .x12 = accStep (s.getReg .x12) j ∧
      t.getReg .x14 = sbyte j ∧
      RegsPreserved [.x2, .x12, .x14] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 3 0x00010703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffc10 + j) := by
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
  have hst := symRun_reloc rdSymB rdIndepB (CodeAt.sub hcode 4 4 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymB.res, Oblig.all])
  set t := rdSymB.res.st.toState s1 (rdSymB.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with ht
  have hregB : RegsPreserved [.x2, .x12] s1 t := SymState.regsPreserved rdPresB s1 _
  refine ⟨t, Steps.of_eq (hlb.trans hst) (by simp [rdSymB.res]) (by simp [rdSymB.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymB.res, E.eval, CmpOp.eval, hs1_14]
    by_cases hc : BitVec.slt (sbyte j) 0#64 = true
    · simp only [hc, ↓reduceIte, Bool.not_true, Bool.false_eq_true]; bv_omega
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, ↓reduceIte, Bool.not_false, Bool.false_eq_true]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x12 (by decide), hs1_14]
    rfl
  · rw [hregB .x14 (by decide), hs1_14]
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilB s1 _ a, hs1_mem]

/-- The bytes of one dword, from stream offset `j` to its end `e`. -/
private theorem rd_bytes {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (e : Nat) (he : e ≤ 687) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = true) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = false) →
      s.pc = R + 12#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffc10 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffc10 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (5 * (n + 1)) (5 * (n + 1)) t ∧ t.pc = R + 32#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffc10 + e) ∧
        t.getReg .x12 = accFrom (s.getReg .x12) j (n + 1) ∧
        t.getReg .x14 = sbyte (e - 1) ∧
        RegsPreserved [.x2, .x12, .x14] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje _ hpc hsp hbytes
    obtain ⟨t, hst, htpc, ht2, ht12, ht14, hreg, hmem⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have hje' : j = e - 1 := by omega
    refine ⟨t, hst, by rw [htpc, hje', hlast]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht12]; rfl,
      by rw [ht14, hje'], hreg, hmem⟩
  | succ n ih =>
    intro j s hje hmsb hpc hsp hbytes
    obtain ⟨t1, hst1, ht1pc, ht12, ht112, _, hreg1, hmem1⟩ :=
      rd_byte hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega))
    have ht1pc' : t1.pc = R + 12#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, hst, htpc, ht2, ht12', ht14, hreg, hmem⟩ := ih (j + 1) t1 (by omega)
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_, ht14,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht12', ht112]; rfl

/-- From the last byte to the store: `a5` is dword `d`, a literal (`2` steps) or a copy (`5`). -/
private theorem rd_value {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 179) (s : MachineState) (hpc : s.pc = R + 32#64)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfff580 + 8 * d))
    (ha2 : s.getReg .x12 = dwAcc d) (ha4 : s.getReg .x14 = sbyte (lebOff (d + 1) - 1))
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff580 + 8 * k)) = decWord k) :
    ∃ t, Steps image s (2 + if cpDist d = 0 then 0 else 3) (2 + if cpDist d = 0 then 0 else 3) t ∧
      t.pc = R + 52#64 ∧ t.getReg .x15 = decWord d ∧ RegsPreserved [.x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, _, _, _, hval⟩ := dwOk_all d hd
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 8 2 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymT.res, Oblig.all])
  set s1 := rdSymT.res.st.toState s (rdSymT.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with hs1
  have hregT : RegsPreserved [.x15] s s1 := SymState.regsPreserved rdPresT s _
  have hmemT : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilT s _
  have hs1_15 : s1.getReg .x15 = dwAcc d + 96#64 := by
    rw [hs1, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, ha2]
  have hs1pc : s1.pc = if BitVec.ult (dwAcc d + 96#64) (sbyte (lebOff (d + 1) - 1)) = true
      then R + 52#64 else R + 40#64 := by
    rw [hs1, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, ha2, ha4]
    by_cases hc : BitVec.ult (dwAcc d + 96#64) (sbyte (lebOff (d + 1) - 1)) = true
    · simp only [hc, ↓reduceIte]; bv_omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega
  by_cases hcp : cpDist d = 0
  · rw [if_pos hcp] at hval
    rw [if_pos hval.1] at hs1pc
    exact ⟨s1, Steps.of_eq hstT (by simp [rdSymT.res, hcp]) (by simp [rdSymT.res, hcp]), hs1pc,
      by rw [hs1_15, hval.2], hregT, hmemT⟩
  · rw [if_neg hcp] at hval
    obtain ⟨hlt, hle, haddr, hw⟩ := hval
    rw [hlt, if_neg (by decide)] at hs1pc
    have hstC := symRun_reloc rdSymC rdIndepC (CodeAt.sub hcode 10 2 (by decide)) s1
      (by rw [hs1pc]) (by simp [Result.obligs, rdSymC.res, Oblig.all])
    set s2 := rdSymC.res.st.toState s1 (rdSymC.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hs2
    have hregC : RegsPreserved [.x15] s1 s2 := SymState.regsPreserved rdPresC s1 _
    have hmemC : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilC s1 _
    have hs2pc : s2.pc = R + 48#64 := by
      rw [hs2, SymState.toState_pc]; simp only [rdSymC.res, E.eval]; bv_omega
    have hs2_15 : s2.getReg .x15 = BitVec.ofNat 64 (0xfff580 + 8 * (d - cpDist d)) := by
      rw [← haddr, hs2, SymState.toState_getReg]
      simp only [rdSymC.res, RegFile.get, E.eval, BinOp.eval, hs1_15, hregT .x11 (by decide), ha1]
      rfl
    obtain ⟨s3, hst3, hs3pc, hs3_15, hs3r, hs3m⟩ := ld_step (A := 0xfff580 + 8 * (d - cpDist d)) (by decide)
      (show fetch image s2 = some (.base (.LD .x15 .x15 0#12)) by
        rw [CodeAt.fetch_at hcode 12 0x0007b783#32 rfl s2 (by rw [hs2pc])]; rfl)
      hs2_15 (by omega) (by omega)
    refine ⟨s3, Steps.of_eq ((hstT.trans hstC).trans hst3) (by simp [rdSymT.res, rdSymC.res, hcp])
      (by simp [rdSymT.res, rdSymC.res, hcp]), by rw [hs3pc, hs2pc]; bv_omega, ?_, ?_, ?_⟩
    · rw [hs3_15, hmemC, hmemT, hwords _ (by omega), hw]
    · intro r hr
      rw [hs3r r (fun h => hr (by rw [h]; simp)), hregC r hr, hregT r hr]
    · intro a; rw [hs3m, hmemC, hmemT]

/-- One dword: `li a2, 0`, its bytes, its value, then `[sd, addi, bltu]`. -/
private theorem rd_dword {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 179) (s : MachineState) (hpc : s.pc = R + 8#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffc10 + lebOff d))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfff580 + 8 * d))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 0xfffb18)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff580 + 8 * k)) = decWord k)
    (hbytes : ∀ i, lebOff d ≤ i → i < 687 →
      s.getByte (BitVec.ofNat 64 (0xfffc10 + i)) = lebBytes.getD i 0#8) :
    ∃ t, Steps image s (dwSteps d) (dwSteps d) t ∧
      t.pc = (if d + 1 < 179 then R + 8#64 else R + 64#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffc10 + lebOff (d + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfff580 + 8 * (d + 1)) ∧
      t.getReg .x12 = dwAcc d ∧ t.getReg .x15 = decWord d ∧
      t.getMem (BitVec.ofNat 64 (0xfff580 + 8 * d)) = decWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfff580 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  obtain ⟨hlt, hle, hmsb, hlast, _⟩ := dwOk_all d hd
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
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_12, hs2_14, hregB, hmemB⟩ :=
    rd_bytes hcode (lebOff (d + 1)) hle hlast (lebOff (d + 1) - lebOff d - 1) (lebOff d) s1 (by omega)
      (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
      (by rw [hregD .x2 (by decide), hsp])
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  rw [hs1_12, show lebOff (d + 1) - lebOff d - 1 + 1 = lebOff (d + 1) - lebOff d by omega] at hs2_12
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfff580 + 8 * d) := by
    rw [hregB .x11 (by decide), hregD .x11 (by decide), ha1]
  -- the value
  obtain ⟨s3, hstV, hs3pc, hs3_15, hregV, hmemV⟩ := rd_value hcode d hd s2 hs2pc hs2_11 hs2_12 hs2_14
    (fun k hk => by rw [hmemB, hmemD]; exact hwords k hk)
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (0xfff580 + 8 * d) := by rw [hregV .x11 (by decide), hs2_11]
  have hs3_13 : s3.getReg .x13 = BitVec.ofNat 64 0xfffb18 := by
    rw [hregV .x13 (by decide), hregB .x13 (by decide), hregD .x13 (by decide), ha3]
  -- `[sd a5, 0(a1); addi a1, a1, 8; bltu a1, a3, rodec_dw]`
  have hstW := symRun_reloc rdSymW rdIndepW (CodeAt.sub hcode 13 3 (by decide)) s3
    (by rw [hs3pc]) (by
      simp only [Result.obligs, rdSymW.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_11, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymW.res.st.toState s3 (rdSymW.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with ht
  have hregW : RegsPreserved [.x11] s3 t := SymState.regsPreserved rdPresW s3 _
  refine ⟨t, Steps.of_eq (((hstD.trans hstB).trans hstV).trans hstW)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega)
    (by simp only [rdSymD.res, rdSymW.res, dwSteps]; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymW.res, E.eval, CmpOp.eval, BinOp.eval, hs3_11, hs3_13, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfff580 + 8 * d + 8)) (BitVec.ofNat 64 0xfffb18) =
        decide (d + 1 < 179) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : d + 1 < 179
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregW .x2 (by decide), hregV .x2 (by decide), hs2_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymW.res, RegFile.get, E.eval, BinOp.eval, hs3_11, bv_ofNat_add]
    congr 1
  · rw [hregW .x12 (by decide), hregV .x12 (by decide), hs2_12]; rfl
  · rw [hregW .x15 (by decide), hs3_15]
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_11, BitVec.add_zero, ↓reduceIte, hs3_15]
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymW.res, memEval, Addr.eval, E.eval, hs3_11, BitVec.add_zero, ha, ↓reduceIte]
    rw [hmemV a, hmemB a, hmemD a]
  · exact ((RegsPreserved.trans (c := [.x2, .x11, .x12, .x14, .x15]) hregD hregB (by decide) (by decide)).trans
      hregV (c := [.x2, .x11, .x12, .x14, .x15]) (by decide) (by decide)).trans hregW (by decide) (by decide)

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 179) (hk' : k < 179) :
    BitVec.ofNat 64 (0xfff580 + 8 * k) ≠ BitVec.ofNat 64 (0xfff580 + 8 * d) :=
  ofNat_ne (by omega) (by omega) (by omega)

/-- A dword store below `0xfffb18` leaves the image data bytes alone. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d < 179)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfff580 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : i < 999) :
    t.getByte (BitVec.ofNat 64 (0xfffc10 + i)) = s.getByte (BitVec.ofNat 64 (0xfffc10 + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 178`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n d (s : MachineState), d + n = 178 → s.pc = R + 8#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffc10 + lebOff d) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfff580 + 8 * d) →
      s.getReg .x13 = BitVec.ofNat 64 0xfffb18 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff580 + 8 * k)) = decWord k) →
      (∀ i, lebOff d ≤ i → i < 999 →
        s.getByte (BitVec.ofNat 64 (0xfffc10 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (dwStepsFrom d (n + 1)) (dwStepsFrom d (n + 1)) t ∧
        t.pc = R + 64#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffc10 + 687) ∧
        t.getReg .x11 = BitVec.ofNat 64 (0xfff580 + 8 * 179) ∧
        (∀ k < 179, t.getMem (BitVec.ofNat 64 (0xfff580 + 8 * k)) = decWord k) ∧
        (∀ i, 687 ≤ i → i < 999 →
          t.getByte (BitVec.ofNat 64 (0xfffc10 + i)) = lebBytes.getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfff580 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 ha3 hwords hbytes
    obtain rfl : d = 178 := by omega
    obtain ⟨hlt, hle, _⟩ := dwOk_all 178 (by decide)
    obtain ⟨t, hst, htpc, ht2, ht11, _, _, htw, htm, hreg⟩ := rd_dword hcode 178 (by decide) s hpc hsp ha1 ha3
      hwords (fun i h1 h2 => hbytes i h1 (by omega))
    refine ⟨t, hst, by rw [htpc]; rfl, by rw [ht2, lebOff_179], ht11, ?_, ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = 178
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro i h1 h2
      rw [data_byte_of_store (by decide) htm i h2]
      exact hbytes i (by omega) h2
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 ha3 hwords hbytes
    obtain ⟨hlt, hle, _⟩ := dwOk_all d (by omega)
    obtain ⟨t1, hst1, ht1pc, ht12, ht111, _, _, ht1w, ht1m, hreg1⟩ := rd_dword hcode d (by omega) s hpc hsp ha1 ha3
      hwords (fun i h1 h2 => hbytes i h1 (by omega))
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
    refine ⟨t, hst1.trans hst, htpc, ht2, ht11, htw, httail, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]

/-! ### Stage 2: the increments -/

/-- One increment byte: `lbu a4, 0(sp)`, `[addi sp, andi, add]`, the two `sh`, and
`[srli, andi, add, addi a1, bne]` (`11` steps). -/
private theorem inc_entry {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (k : Nat) (hk : k < 312) (b : Byte) (hpc : s.pc = R + 64#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffebf + k))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 2 * k))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffebf + k)) = b) :
    ∃ t, Steps image s 11 11 t ∧
      t.pc = (if incStep0 (s.getReg .x16) b = incStepM (s.getReg .x17) b then R + 108#64 else R + 64#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffebf + (k + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 2 * (k + 1)) ∧
      t.getReg .x16 = incStep0 (s.getReg .x16) b ∧
      t.getReg .x17 = incStepM (s.getReg .x17) b ∧
      t.getByte (BitVec.ofNat 64 (0xfffb18 + 2 * k)) = (incStep0 (s.getReg .x16) b).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffb18 + 2 * k + 1)) = (incStep0 (s.getReg .x16) b >>> 8).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffd88 + 2 * k)) = (s.getReg .x17).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffd88 + 2 * k + 1)) = (s.getReg .x17 >>> 8).truncate 8 ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (0xfffb18 + 2 * k) → a ≠ BitVec.ofNat 64 (0xfffb18 + 2 * k + 1) →
        a ≠ BitVec.ofNat 64 (0xfffd88 + 2 * k) → a ≠ BitVec.ofNat 64 (0xfffd88 + 2 * k + 1) →
        t.getByte a = s.getByte a) ∧
      (∀ a : Word, a.toNat < 0xfffb18 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x14, .x15, .x16, .x17] s t := by
  -- `lbu a4, 0(sp)`
  have hf : fetch image s = some (.base (.LBU .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 16 0x00014703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffebf + k) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := Steps.of_lbu hf hv
  set s1 := (s.setReg .x14 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 17) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_14 : s1.getReg .x14 = b.zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]
  have hs1_ne : ∀ r, r ≠ .x14 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- `[addi sp, sp, 1; andi a5, a4, 7; add a6, a6, a5]`
  have hstA := symRun_reloc rdSymA rdIndepA (CodeAt.sub hcode 17 3 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymA.res, Oblig.all])
  set s2 := rdSymA.res.st.toState s1 (rdSymA.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 17)) - 0x1000#64)) with hs2
  have hregA : RegsPreserved [.x2, .x15, .x16] s1 s2 := SymState.regsPreserved rdPresA s1 _
  have hmemA : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilA s1 _
  have hs2pc : s2.pc = R + 80#64 := by
    rw [hs2, SymState.toState_pc]; simp only [rdSymA.res, E.eval]; bv_omega
  have hs2_2 : s2.getReg .x2 = BitVec.ofNat 64 (0xfffebf + (k + 1)) := by
    rw [hs2, SymState.toState_getReg]
    simp only [rdSymA.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  have hs2_16 : s2.getReg .x16 = incStep0 (s.getReg .x16) b := by
    rw [hs2, SymState.toState_getReg]
    simp only [rdSymA.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x16 (by decide), hs1_14]
    rfl
  have hs2_17 : s2.getReg .x17 = s.getReg .x17 := by rw [hregA .x17 (by decide), hs1_ne .x17 (by decide)]
  have hs2_14 : s2.getReg .x14 = b.zeroExtend 64 := by rw [hregA .x14 (by decide), hs1_14]
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 2 * k) := by
    rw [hregA .x11 (by decide), hs1_ne .x11 (by decide), ha1]
  -- `sh a6, 0(a1)`
  obtain ⟨s3, hst3, hs3pc, hs3r, hs3b, hs3b', hs3o, hs3m⟩ :=
    sh_step (A := 0xfffb18 + 2 * k) (v := incStep0 (s.getReg .x16) b)
      (show fetch image s2 = some (.base (.SH .x11 .x16 0#12)) by
        rw [CodeAt.fetch_at hcode 20 0x01059023#32 rfl s2 (by rw [hs2pc])]; rfl)
      (by rw [hs2_11, show signExtend12 0#12 = 0#64 from rfl]; bv_omega)
      (by omega) (by omega) hs2_16
  -- `sh a7, 624(a1)`
  obtain ⟨s4, hst4, hs4pc, hs4r, hs4b, hs4b', hs4o, hs4m⟩ :=
    sh_step (A := 0xfffd88 + 2 * k) (v := s.getReg .x17)
      (show fetch image s3 = some (.base (.SH .x11 .x17 624#12)) by
        rw [CodeAt.fetch_at hcode 21 0x27159823#32 rfl s3 (by rw [hs3pc, hs2pc]; bv_omega)]; rfl)
      (by rw [hs3r, hs2_11, show signExtend12 624#12 = 624#64 from rfl]; bv_omega)
      (by omega) (by omega) (by rw [hs3r, hs2_17])
  -- `[srli a4, a4, 3; andi a7, a7, 2047; add a7, a7, a4; addi a1, a1, 2; bne a6, a7, inc]`
  have hstN := symRun_reloc rdSymN rdIndepN (CodeAt.sub hcode 22 5 (by decide)) s4
    (by rw [hs4pc, hs3pc, hs2pc]; bv_omega) (by simp [Result.obligs, rdSymN.res, Oblig.all])
  set t := rdSymN.res.st.toState s4 (rdSymN.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with ht
  have hregN : RegsPreserved [.x11, .x14, .x17] s4 t := SymState.regsPreserved rdPresN s4 _
  have hmemN : ∀ a, t.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilN s4 _
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 2 * k) := by rw [hs4r, hs3r, hs2_11]
  have hs4_14 : s4.getReg .x14 = b.zeroExtend 64 := by rw [hs4r, hs3r, hs2_14]
  have hs4_17 : s4.getReg .x17 = s.getReg .x17 := by rw [hs4r, hs3r, hs2_17]
  have hs4_16 : s4.getReg .x16 = incStep0 (s.getReg .x16) b := by rw [hs4r, hs3r, hs2_16]
  refine ⟨t, Steps.of_eq ((((hlb.trans hstA).trans hst3).trans hst4).trans hstN)
    (by simp [rdSymA.res, rdSymN.res]) (by simp [rdSymA.res, rdSymN.res]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymN.res, E.eval, BinOp.eval, CmpOp.eval, hs4_14, hs4_16, hs4_17]
    change (if (incStep0 (s.getReg .x16) b != incStepM (s.getReg .x17) b) = true then _ else _) + _ = _
    by_cases hc : incStep0 (s.getReg .x16) b = incStepM (s.getReg .x17) b
    · rw [if_pos hc, hc, bne_self_eq_false, if_neg Bool.false_ne_true]; bv_omega
    · rw [if_neg hc, if_pos (bne_iff_ne.mpr hc)]; bv_omega
  · rw [hregN .x2 (by decide), hs4r, hs3r, hs2_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymN.res, RegFile.get, E.eval, BinOp.eval, hs4_11, bv_ofNat_add]
    congr 1
  · rw [hregN .x16 (by decide), hs4_16]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymN.res, RegFile.get, E.eval, BinOp.eval, hs4_14, hs4_17]
    rfl
  · rw [getByte_of_memEq hmemN, hs4o _ (ofNat_ne (by omega) (by omega) (by omega))
      (ofNat_ne (by omega) (by omega) (by omega)), hs3b]
  · rw [getByte_of_memEq hmemN, hs4o _ (ofNat_ne (by omega) (by omega) (by omega))
      (ofNat_ne (by omega) (by omega) (by omega)), hs3b']
  · rw [getByte_of_memEq hmemN, hs4b]
  · rw [getByte_of_memEq hmemN, hs4b']
  · intro a h0 h1 h2 h3
    rw [getByte_of_memEq hmemN, hs4o a h2 h3, hs3o a h0 h1, getByte_of_memEq hmemA, getByte_of_memEq hs1_mem]
  · intro a ha
    rw [hmemN, hs4m a (fun h => by rw [h, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at ha; omega),
      hs3m a (fun h => by rw [h, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at ha; omega),
      hmemA, hs1_mem]
  · intro r hr
    rw [hregN r (fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> subst h <;> decide)),
      hs4r, hs3r,
      hregA r (fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h <;> subst h <;> decide)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]

/-- Bytes `k .. 311`, `l` being the increment bytes left. The long table's entries `k ..` end up at
`0xfffb18 + 2 * k ..`; of what is written 624 bytes ahead, the part from `0xfffd88` on (the other two
tables) stays. -/
private theorem inc_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ (l : List Byte) (k : Nat) (s : MachineState), k + l.length = 312 → l ≠ [] →
      incExit (s.getReg .x16) (s.getReg .x17) l = true →
      s.pc = R + 64#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffebf + k) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfffb18 + 2 * k) →
      (∀ i < l.length, s.getByte (BitVec.ofNat 64 (0xfffebf + k + i)) = l.getD i 0#8) →
      ∃ t, Steps image s (11 * l.length) (11 * l.length) t ∧ t.pc = R + 108#64 ∧
        t.getReg .x11 = BitVec.ofNat 64 0xfffd88 ∧
        (∀ j < 2 * l.length, t.getByte (BitVec.ofNat 64 (0xfffb18 + 2 * k + j)) =
          (incOut0 (s.getReg .x16) l).getD j 0#8) ∧
        (∀ j < 2 * l.length, t.getByte (BitVec.ofNat 64 (0xfffd88 + 2 * k + j)) =
          (incOutM (s.getReg .x17) l).getD j 0#8) ∧
        (∀ a : Word, a.toNat < 0xfffb18 + 2 * k ∨ (0xfffd88 ≤ a.toNat ∧ a.toNat < 0xfffd88 + 2 * k) →
          t.getByte a = s.getByte a) ∧
        (∀ a : Word, a.toNat < 0xfffb18 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x14, .x15, .x16, .x17] s t := by
  intro l
  induction l with
  | nil => intro k s _ hne; exact absurd rfl hne
  | cons b l ih =>
    intro k s hkl _ hexit hpc hsp ha1 hbytes
    have hlen : k + (l.length + 1) = 312 := hkl
    simp only [incExit, Bool.and_eq_true, beq_iff_eq] at hexit
    obtain ⟨hex, hexit'⟩ := hexit
    obtain ⟨t1, hst1, ht1pc, ht1_2, ht1_11, ht1_16, ht1_17, ht1lo, ht1hi, ht1loM, ht1hiM, ht1o, ht1m, hreg1⟩ :=
      inc_entry hcode s k (by omega) b hpc hsp ha1 (hbytes 0 (Nat.succ_pos _))
    have hframe : ∀ a : Word, a.toNat < 0xfffb18 + 2 * k ∨ (0xfffd88 ≤ a.toNat ∧ a.toNat < 0xfffd88 + 2 * k) →
        t1.getByte a = s.getByte a := fun a ha =>
      ht1o a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
        (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
        (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
        (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
    by_cases hl : l = []
    · subst hl
      have hk : k = 311 := by have h : k + (0 + 1) = 312 := hlen; omega
      refine ⟨t1, Steps.of_eq hst1 (by simp) (by simp), by rw [ht1pc, if_pos (eq_of_beq hex)], by rw [ht1_11, hk], ?_, ?_,
        hframe, ht1m, hreg1⟩
      · intro j hj
        have hj2 : j < 2 := hj
        rcases j with _ | _ | j
        · exact ht1lo
        · exact ht1hi
        · omega
      · intro j hj
        have hj2 : j < 2 := hj
        rcases j with _ | _ | j
        · exact ht1loM
        · exact ht1hiM
        · omega
    · have hlpos : 0 < l.length := List.length_pos_iff.mpr hl
      have hex' : ¬incStep0 (s.getReg .x16) b = incStepM (s.getReg .x17) b := by
        rw [List.isEmpty_eq_false_iff.mpr hl] at hex; exact ne_of_beq_false hex
      obtain ⟨t, hst, htpc, ht11, htout, htoutM, htlow, htm, hreg⟩ := ih (k + 1) t1 (by omega) hl
        (by rw [ht1_16, ht1_17]; exact hexit') (by rw [ht1pc, if_neg hex']) ht1_2 ht1_11
        (fun i hi => by
          rw [show 0xfffebf + (k + 1) + i = 0xfffebf + k + (i + 1) by omega,
            ht1o (BitVec.ofNat 64 (0xfffebf + k + (i + 1))) (ofNat_ne (by omega) (by omega) (by omega))
              (ofNat_ne (by omega) (by omega) (by omega)) (ofNat_ne (by omega) (by omega) (by omega))
              (ofNat_ne (by omega) (by omega) (by omega))]
          exact hbytes (i + 1) (Nat.succ_lt_succ hi))
      refine ⟨t, Steps.of_eq (hst1.trans hst) (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega),
        htpc, ht11, ?_, ?_, ?_, fun a ha => by rw [htm a ha, ht1m a ha],
        hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
      · intro j hj
        have hj' : j < 2 * (l.length + 1) := hj
        rcases j with _ | _ | j
        · exact (htlow (BitVec.ofNat 64 (0xfffb18 + 2 * k))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1lo
        · exact (htlow (BitVec.ofNat 64 (0xfffb18 + 2 * k + 1))
            (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1hi
        · have h := htout j (by omega)
          rw [ht1_16, show 0xfffb18 + 2 * (k + 1) + j = 0xfffb18 + 2 * k + (j + 1 + 1) by omega] at h
          exact h
      · intro j hj
        have hj' : j < 2 * (l.length + 1) := hj
        rcases j with _ | _ | j
        · exact (htlow (BitVec.ofNat 64 (0xfffd88 + 2 * k))
            (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1loM
        · exact (htlow (BitVec.ofNat 64 (0xfffd88 + 2 * k + 1))
            (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1hiM
        · have h := htoutM j (by omega)
          rw [ht1_17, show 0xfffd88 + 2 * (k + 1) + j = 0xfffd88 + 2 * k + (j + 1 + 1) by omega] at h
          exact h
      · intro a ha
        rw [htlow a (by omega), hframe a ha]

/-! ### The whole decoder -/

/-- `rodec` from its entry `R` to `R + 112` (`8136` steps): `sp = CKPT_BASE`, `RodataAt`, `CkptAt`,
memory below `CKPT_BASE` unchanged, only `sp` and `a1` to `a7` written. -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffc10#64)
    (ha6 : s.getReg .x16 = 0#64) (ha7 : s.getReg .x17 = 0#64) (hleb : LebAt s) :
    ∃ t, Steps image s 8136 8136 t ∧ t.pc = R + 112#64 ∧ t.getReg .x2 = CKPT_BASE ∧ RodataAt t ∧
      CkptAt t ∧ (∀ a : Word, a.toNat < 0xfff580 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t := by
  -- `addi a3, sp, -248; addi a1, a3, -1432`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 2 (by decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 8#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x11, .x13] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (0xfff580 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 0xfffb18 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  -- the dword stream
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2_11, hs2w, hs2tail, hs2m, hregL⟩ :=
    rd_loop hcode 178 0 s1 rfl hs1pc
      (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_11 hs1_13 (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i h2)
  have hs2_16 : s2.getReg .x16 = 0#64 := by rw [hregL .x16 (by decide), hregP .x16 (by decide), ha6]
  have hs2_17 : s2.getReg .x17 = 0#64 := by rw [hregL .x17 (by decide), hregP .x17 (by decide), ha7]
  -- the increments
  obtain ⟨s3, hstI, hs3pc, hs3_11, hs3out0, hs3outM, _, hs3m, hregI⟩ := inc_loop hcode incBytes 0 s2
    (by rw [incBytes_length]) (fun h => by have h2 := incBytes_length; rw [h] at h2; exact absurd h2 (by decide))
    (by rw [hs2_16, hs2_17]; exact incExit_ok) hs2pc hs2_2 hs2_11
    (fun i hi => by
      rw [incBytes_length] at hi
      have h := hs2tail (687 + i) (by omega) (by omega)
      rw [show 0xfffc10 + (687 + i) = 0xfffebf + 0 + i by omega] at h
      rw [h, incBytes_getD i])
  rw [hs2_16] at hs3out0
  rw [hs2_17] at hs3outM
  have hs3_13 : s3.getReg .x13 = BitVec.ofNat 64 0xfffb18 := by
    rw [hregI .x13 (by decide), hregL .x13 (by decide), hs1_13]
  -- `addi sp, a3, -1432`
  have hstX := symRun_reloc rdSymX rdIndepX (CodeAt.sub hcode 27 1 (by decide)) s3
    hs3pc (by simp [Result.obligs, rdSymX.res, Oblig.all])
  set t := rdSymX.res.st.toState s3 (rdSymX.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 27)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s3 t := SymState.regsPreserved rdPresX s3 _
  have hmemX : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilX s3 _
  obtain ⟨hro, hck⟩ := tables_of_words (t := t) (fun k hk => by
      rw [hmemX, hs3m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hs2w k hk])
    (fun j hj => by
      rw [getByte_of_memEq hmemX]
      by_cases hj8 : j < 624
      · have h := hs3out0 j (by rw [incBytes_length]; omega)
        rw [show 0xfffb18 + 2 * 0 + j = 0xfffb18 + j by omega] at h
        rw [h, inc0_ok, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj8]
      · have h := hs3outM (j - 624) (by rw [incBytes_length]; omega)
        rw [show 0xfffd88 + 2 * 0 + (j - 624) = 0xfffb18 + j by omega] at h
        rw [h, incM_ok, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
          List.getElem?_drop, show 1672 + (j - 624) = 1048 + j by omega])
  refine ⟨t, Steps.of_eq (((hstP.trans hstL).trans hstI).trans hstX)
    (by rw [dwStepsFrom_all, incBytes_length]; rfl) (by rw [dwStepsFrom_all, incBytes_length]; rfl),
    ?_, ?_, hro, hck, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymX.res, RegFile.get, E.eval, BinOp.eval, hs3_13]; rfl
  · intro a ha
    rw [hmemX, hs3m a (by omega), hs2m a ha, hmemP]
  · exact RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15, .x16, .x17])
      (RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15, .x16, .x17])
        (RegsPreserved.trans (c := [.x2, .x11, .x12, .x13, .x14, .x15, .x16, .x17]) hregP hregL (by decide) (by decide))
        hregI (by decide) (by decide)) hregX (by decide) (by decide)

/-- The entry `jal ra, rodec`, the decoder, and its tail `j callee` (`8138` steps): the state the
original entry call would reach from a machine holding the tables, with `ra`, `sp = CKPT_BASE`,
`RodataAt`, `CkptAt`, and memory below `CKPT_BASE` unchanged. -/
theorem rd_call {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x1 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 112#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = 0xfffc10#64) (ha6 : s.getReg .x16 = 0#64) (ha7 : s.getReg .x17 = 0#64)
    (hleb : LebAt s) :
    ∃ t, Steps image s 8138 8138 t ∧ t.pc = R + 112#64 + signExtend21 offT ∧
      t.getReg .x1 = s.pc + 4#64 ∧ t.getReg .x2 = CKPT_BASE ∧ RodataAt t ∧ CkptAt t ∧
      (∀ a : Word, a.toNat < 0xfff580 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t := by
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 offC) with hs1
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_1 : s1.getReg .x1 = s.pc + 4#64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s2, h2, hs2pc, hs2sp, hro, hck, hmem, hreg⟩ := rd_run hcode s1 hR
    (by rw [hs1r .x2 (by decide), hsp]) (by rw [hs1r .x16 (by decide), ha6]) (by rw [hs1r .x17 (by decide), ha7])
    (hleb.of_getMem_eq fun a _ => hs1m a)
  have h3 := Steps.of_j (hfT s2 hs2pc)
  refine ⟨s2.setPC (s2.pc + signExtend21 offT), Steps.of_eq ((h1.trans h2).trans h3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s2.pc + signExtend21 offT = _; rw [hs2pc]
  · rw [MachineState.getReg_setPC, hreg .x1 (by decide), hs1_1]
  · rw [MachineState.getReg_setPC, hs2sp]
  · exact hro.of_getMem_eq fun a _ => MachineState.getMem_setPC
  · exact hck.setPC _
  · intro a ha; rw [MachineState.getMem_setPC, hmem a ha, hs1m]
  · intro r hr
    rw [MachineState.getReg_setPC, hreg r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1r r (fun h => hr (by rw [h]; simp))]

/-! ### The decoder in the sign image -/

theorem codeAt_SG_rodec : CodeAt signImage 0x392c#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2635).take 28 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 28 (signImage.code.drop 2635)

/-- `j build_l3_heap` (`0x1828`). -/
theorem codeAt_SG_rodecTail : CodeAt signImage 0x399c#64 [0xe8dfd06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2663).take 1 = [0xe8dfd06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2663)

/-! ### The decoder in the verify image -/

theorem codeAt_VF_rodec : CodeAt verifyImage 0x2d20#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1864).take 28 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 28 (verifyImage.code.drop 1864)

/-- `j unpack_sig` (`0x1ccc`). -/
theorem codeAt_VF_rodecTail : CodeAt verifyImage 0x2d90#64 [0xb99fe06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1892).take 1 = [0xb99fe06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1892)

end ShrincsGolfCandidate.M167_2832.Machine.Rodec
