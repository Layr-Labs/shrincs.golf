import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` start-up rodata decoder (`rodec`)

`signImage` and `verifyImage` carry `lebBytes` (686 bytes) instead of the 2,272-byte table
`rodataBytes`:

* a 460-byte stream for the first 1,040 table bytes (130 dwords): per dword, its value as big-endian
  7-bit groups, bit 7 set on every byte but the last (dword `0` starts with `0x80` padding);
* 226 bytes of bit fields for the two cumulative `u16` tables (403 and 213 entries, the last 1,232
  table bytes). A byte's fields are read from its low bits up. The long table's increments are
  2-bit fields. The short table's are 4-bit fields: its first entry is the field itself, each later
  one is the previous entry plus 4 plus the field. An all-ones field is added and followed by
  another field of the same entry.

Their `dataBase` (and initial `sp`) is `0xfffd50`. The entry call goes to `rodec`, appended after
the last word, which expands both parts in place into the table at `DATA_BASE = 0xfff720`, leaves
`sp = DATA_BASE` and tail-jumps to the original callee. From there the original proofs apply
(`RodataAt`).

```
rodec:    addi a1, sp, -1584     # a1 = DATA_BASE
          addi a3, sp, -544      # a3 = DATA_BASE + 1040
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
          li   t1, 3             # field mask
          li   t5, 2             # field width
          addi t2, a1, 806       # end of the long table
rf:       lbu  t4, 0(sp)         # refill: the next byte under a sentinel bit
          addi sp, sp, 1
          ori  t4, t4, 256
f:        and  a5, t4, t1
          srl  t4, t4, t5
          beqz t4, rf            # only the sentinel was left: that was no field
          add  t3, t3, a5
          beq  a5, t1, f         # all ones: the entry goes on
          sh   t3, 0(a1)
          add  t3, t3, t0
          addi a1, a1, 2
          bne  a1, t2, f
          bnez t0, done
          li   t0, 4             # second pass: the short table
          li   t1, 15
          li   t5, 4
          addi t2, t2, 426
          li   t3, 0
          j    f
done:     addi sp, a3, -1040     # sp = DATA_BASE
          j    <callee>
```
`t0` and `t3` are zero on entry: both images call `rodec` before anything writes them. The dword
stage writes below `0xfffb30`, under the whole image data. The field stage reads byte `p` at
`0xffff1c + p` and stores entry `k` of the long table at `0xfffb30 + 2 * k` and entry `k` of the
short one at `0xfffe56 + 2 * k`; `tab` checks, entry by entry, that a store never lands on a byte
still to be read. The 4 bits left in the buffer after the long table are the short table's first
field. Cost: `2 + 4 * 130 + 6 * 460 + 3 + 3 + 4638 + 7 + 2601 + 2 = 10536` steps and cycles, plus
the call and the tail jump (`10538`).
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

/-- Stream offset of dword `d` (`lebOff 130 = 460`). -/
def lebOffs : List Nat := [
  0, 11, 13, 14, 15, 16, 18, 21, 24, 29, 39, 46, 56, 59, 60, 61, 63, 64, 66, 67,
  68, 69, 71, 74, 77, 82, 92, 99, 109, 112, 113, 114, 116, 117, 119, 120, 121, 122, 124, 127,
  130, 135, 145, 152, 162, 165, 166, 167, 169, 170, 172, 173, 174, 175, 177, 180, 184, 189, 199, 206,
  216, 219, 220, 221, 223, 231, 241, 246, 254, 256, 261, 264, 266, 273, 281, 289, 290, 299, 305, 306,
  307, 316, 322, 323, 324, 333, 336, 337, 338, 339, 340, 341, 342, 351, 355, 356, 357, 366, 369, 370,
  371, 376, 377, 378, 379, 380, 381, 382, 383, 392, 401, 408, 409, 418, 427, 432, 433, 434, 435, 436,
  437, 440, 443, 446, 450, 451, 453, 455, 457, 459, 460
]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

theorem lebBytes_length : lebBytes.length = 686 := by decide +kernel

/-- The image data (stream, then the increment fields) sits at `0xfffd50`, the image's `dataBase`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 686, s.getByte (BitVec.ofNat 64 (0xfffd50 + i)) = lebBytes.getD i 0#8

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
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 460 ∧
  (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = true) ∧
  BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = false ∧
  accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d) = rodataWord d

theorem dwOk_all : ∀ d < 130, DwOk d := by decide +kernel

theorem lebOff_129 : lebOff 129 = 459 := by decide
theorem lebOff_130 : lebOff 130 = 460 := by decide

/-! ### Field data facts -/

/-- Field byte `p` as the refill leaves it in `t4`: the byte under a sentinel bit. -/
def ibyte (p : Nat) : Word := (lebBytes.getD (460 + p) 0#8).zeroExtend 64 ||| 256#64

/-- One field from stream position `pos` and buffer `buf`: `(field, position, buffer, steps)`.
When the shifted buffer is zero only the sentinel was left, and the field comes from the next
byte. -/
def fld (kk mask : Word) (pos : Nat) (buf : Word) : Option (Word × Nat × Word × Nat) :=
  if buf >>> (kk.toNat % 64) = 0#64 then
    if pos < 226 ∧ ibyte pos >>> (kk.toNat % 64) ≠ 0#64 then
      some (ibyte pos &&& mask, pos + 1, ibyte pos >>> (kk.toNat % 64), 9)
    else none
  else some (buf &&& mask, pos, buf >>> (kk.toNat % 64), 3)

/-- One table entry: fields are added while they are all ones. `(position, buffer, value, steps)`. -/
def ent (kk mask : Word) : Nat → Nat → Word → Word → Option (Nat × Word × Word × Nat)
  | 0, _, _, _ => none
  | fuel + 1, pos, buf, acc =>
    match fld kk mask pos buf with
    | none => none
    | some (v, pos', buf', n) =>
      if v = mask then
        match ent kk mask fuel pos' buf' (acc + v) with
        | none => none
        | some (p, b, a, m) => some (p, b, a, n + 2 + m)
      else some (pos', buf', acc + v, n + 2)

/-- `cnt` entries stored from address `addr`, `base` added between entries:
`(position, buffer, running value, steps, values stored)`. `none` if a store would land on a field
byte still to be read. -/
def tab (kk mask base : Word) :
    Nat → Nat → Word → Word → Nat → Option (Nat × Word × Word × Nat × List Word)
  | 0, pos, buf, acc, _ => some (pos, buf, acc, 0, [])
  | cnt + 1, pos, buf, acc, addr =>
    match ent kk mask 8 pos buf acc with
    | none => none
    | some (pos', buf', acc', n) =>
      if addr + 2 ≤ 0xffff1c + pos' ∨ 0xffff1c + 226 ≤ addr then
        match tab kk mask base cnt pos' buf' (acc' + base) (addr + 2) with
        | none => none
        | some (p, b, a, m, l) => some (p, b, a, n + 4 + m, acc' :: l)
      else none

/-- The two bytes `sh` stores for each value. -/
def wbytes : List Word → List Byte
  | [] => []
  | v :: l =>
    (v.truncate 16 : BitVec 16).truncate 8 :: ((v.truncate 16 : BitVec 16) >>> 8).truncate 8 :: wbytes l

/-- A `tab` result with its values as stored bytes. -/
def tabOut (r : Option (Nat × Word × Word × Nat × List Word)) :
    Option (Nat × Word × Word × Nat × List Byte) :=
  r.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1, wbytes x.2.2.2.2)

theorem tabOut_some {r : Option (Nat × Word × Word × Nat × List Word)} {p : Nat} {b a : Word} {n : Nat}
    {bs : List Byte} (h : tabOut r = some (p, b, a, n, bs)) :
    ∃ l, r = some (p, b, a, n, l) ∧ wbytes l = bs := by
  cases r with
  | none => exact absurd h (by simp [tabOut])
  | some x =>
    obtain ⟨p', b', a', n', l⟩ := x
    simp only [tabOut, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨l, rfl, rfl⟩

/-- The 2-bit fields rebuild the long table (403 entries, `4638` steps), using 117 bytes and
leaving 4 bits in the buffer. -/
theorem tab0_ok : tabOut (tab 2#64 3#64 0#64 (402 + 1) 1 (ibyte 0) 0#64 0xfffb30) =
    some (117, 16#64, 512#64, 4638, (rodataBytes.drop 1040).take 806) := by
  decide +kernel

/-- The 4-bit fields rebuild the short table (213 entries, `2601` steps). -/
theorem tabM_ok : tabOut (tab 4#64 15#64 4#64 (212 + 1) 117 16#64 0#64 0xfffe56) =
    some (226, 1#64, 2004#64, 2601, rodataBytes.drop 1846) := by
  decide +kernel

/-! ### Memory helpers -/

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfffd50 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfffd50#64 lebBytes) := by
  intro i hi
  have hlen := lebBytes_length
  have h := getByte_writeBytesAsWords_eq s 0xfffd50#64 lebBytes (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffd50#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffd50 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffd50) :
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

theorem Steps.of_sh {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SH rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true) :
    Steps image s 1 1
      ((s.setHalfword (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 16)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SH rs1 rs2 off)) =
      some ((s.setHalfword (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 16)).setPC
        (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem getLsbD_mask16 (j : Nat) (hj : j < 64) : (0xFFFF#64).getLsbD j = decide (j < 16) := by
  have : 0xFFFF#64 = BitVec.ofNat 64 (2 ^ 16 - 1) := rfl
  rw [this, BitVec.getLsbD_ofNat]; simp only [hj, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]

theorem replaceHalfword_getLsbD (w : Word) (pos : Nat) (h : BitVec 16) (hpos : pos < 4)
    (j : Nat) (hj : j < 64) :
    (replaceHalfword w pos h).getLsbD j =
      if pos * 16 ≤ j ∧ j < pos * 16 + 16 then h.getLsbD (j - pos * 16) else w.getLsbD j := by
  unfold replaceHalfword
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hj,
    decide_true, Bool.true_and]
  by_cases h1 : pos * 16 ≤ j
  · have hsublt : j - pos * 16 < 64 := by omega
    have hnotlt : ¬ (j < pos * 16) := by omega
    rw [getLsbD_mask16 (j - pos * 16) hsublt]
    by_cases h2 : j < pos * 16 + 16
    · simp [h1, h2, hnotlt, hsublt, show j - pos * 16 < 16 by omega]
    · have hb0 : h.getLsbD (j - pos * 16) = false := BitVec.getLsbD_of_ge h _ (by omega)
      simp [h1, h2, hnotlt, show ¬ (j - pos * 16 < 16) by omega, hb0]
  · simp [h1, show j < pos * 16 by omega]

/-- The low byte of a stored halfword. -/
theorem getByte_setHalfword_lo (s : MachineState) (a : Word) (h : BitVec 16) (hev : a.toNat % 2 = 0) :
    (s.setHalfword a h).getByte a = h.truncate 8 := by
  simp only [MachineState.getByte, MachineState.setHalfword, MachineState.getMem_setMem_eq]
  have hbo : byteOffset a = a.toNat % 8 := byteOffset_eq a
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD, replaceHalfword_getLsbD _ _ _ (by omega) _ (by omega), if_pos (by omega),
    show byteOffset a * 8 + i - byteOffset a / 2 * 16 = i by omega]
  simp [hi]

/-- Its high byte, one address up. -/
theorem getByte_setHalfword_hi (s : MachineState) (a a' : Word) (h : BitVec 16) (hev : a.toNat % 2 = 0)
    (ha' : a'.toNat = a.toNat + 1) : (s.setHalfword a h).getByte a' = (h >>> 8).truncate 8 := by
  have hal : alignToDword a' = alignToDword a := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, alignToDword_toNat]; omega
  simp only [MachineState.getByte, MachineState.setHalfword]
  rw [hal, MachineState.getMem_setMem_eq]
  have hbo : byteOffset a = a.toNat % 8 := byteOffset_eq a
  have hbo' : byteOffset a' = a'.toNat % 8 := byteOffset_eq a'
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD, replaceHalfword_getLsbD _ _ _ (by omega) _ (by omega), if_pos (by omega),
    show byteOffset a' * 8 + i - byteOffset a / 2 * 16 = 8 + i by omega]
  simp [hi]

/-- Every other byte is left alone. -/
theorem getByte_setHalfword_ne (s : MachineState) (a a' : Word) (h : BitVec 16) (hev : a.toNat % 2 = 0)
    (h0 : a'.toNat ≠ a.toNat) (h1 : a'.toNat ≠ a.toNat + 1) :
    (s.setHalfword a h).getByte a' = s.getByte a' := by
  simp only [MachineState.getByte, MachineState.setHalfword]
  by_cases hal : alignToDword a' = alignToDword a
  · have e1 := alignToDword_toNat a
    have e2 := alignToDword_toNat a'
    rw [hal] at e2
    rw [hal, MachineState.getMem_setMem_eq]
    have hbo : byteOffset a = a.toNat % 8 := byteOffset_eq a
    have hbo' : byteOffset a' = a'.toNat % 8 := byteOffset_eq a'
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [extractByte_getLsbD, extractByte_getLsbD, replaceHalfword_getLsbD _ _ _ (by omega) _ (by omega),
      if_neg (by omega)]
  · rw [MachineState.getMem_setMem_ne hal]

theorem getMem_setHalfword_ne (s : MachineState) (a : Word) (h : BitVec 16) (wa : Word)
    (hne : wa ≠ alignToDword a) : (s.setHalfword a h).getMem wa = s.getMem wa := by
  simp [MachineState.setHalfword, MachineState.getMem_setMem_ne hne]

/-- `sh rs2, off(rs1)` with the address and the stored value known. -/
private theorem sh_step {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    {A : Nat} {v : Word}
    (hf : fetch image s = some (.base (.SH rs1 rs2 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A) (hlt : A + 2 ≤ 0x1000000)
    (hev : A % 2 = 0) (hv : s.getReg rs2 = v) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      t.getByte (BitVec.ofNat 64 A) = (v.truncate 16 : BitVec 16).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (A + 1)) = ((v.truncate 16 : BitVec 16) >>> 8).truncate 8 ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 A → a ≠ BitVec.ofNat 64 (A + 1) → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa ≠ alignToDword (BitVec.ofNat 64 A) → t.getMem wa = s.getMem wa) := by
  have hAn : (BitVec.ofNat 64 A).toNat = A := bv_ofNat_toNat_of_lt (by omega)
  have hAn1 : (BitVec.ofNat 64 (A + 1)).toNat = A + 1 := bv_ofNat_toNat_of_lt (by omega)
  have hv' : accessValid (s.getReg rs1 + signExtend12 off) 2 = true := by
    rw [hA]
    apply accessValid_of_nat
    · rw [hAn]; unfold MEMORY_BYTES; omega
    · rw [hAn]; exact hev
  have hst := Steps.of_sh hf hv'
  rw [hA, hv] at hst
  refine ⟨_, hst, rfl, fun r => ?_, ?_, ?_, fun a h0 h1 => ?_, fun wa hwa => ?_⟩
  · rw [MachineState.getReg_setPC]; cases r <;> rfl
  · rw [getByte_of_memEq (fun a => MachineState.getMem_setPC)]
    exact getByte_setHalfword_lo _ _ _ (by rw [hAn]; exact hev)
  · rw [getByte_of_memEq (fun a => MachineState.getMem_setPC)]
    exact getByte_setHalfword_hi _ _ _ _ (by rw [hAn]; exact hev) (by rw [hAn, hAn1])
  · rw [getByte_of_memEq (fun a => MachineState.getMem_setPC)]
    exact getByte_setHalfword_ne _ _ _ _ (by rw [hAn]; exact hev)
      (fun h => h0 (BitVec.eq_of_toNat_eq h))
      (fun h => h1 (BitVec.eq_of_toNat_eq (by rw [h, hAn, hAn1])))
  · rw [MachineState.getMem_setPC]; exact getMem_setHalfword_ne _ _ _ _ hwa

/-! ### The `35` decoder words and their blocks -/

def rodecCode : List (BitVec 32) := [
  0x9d010593#32, 0xde010693#32, 0x00000613#32, 0x00010703#32, 0x00110113#32, 0x07f77793#32,
  0x00761613#32, 0x00f66633#32, 0xfe0746e3#32, 0x00c5b023#32, 0x00858593#32, 0xfcd5eee3#32,
  0x00300313#32, 0x00200f13#32, 0x32658393#32, 0x00014e83#32, 0x00110113#32, 0x100eee93#32,
  0x006ef7b3#32, 0x01eedeb3#32, 0xfe0e86e3#32, 0x00fe0e33#32, 0xfe6788e3#32, 0x01c59023#32,
  0x005e0e33#32, 0x00258593#32, 0xfe7590e3#32, 0x00029e63#32, 0x00400293#32, 0x00f00313#32,
  0x00400f13#32, 0x1aa38393#32, 0x00000e13#32, 0xfc5ff06f#32, 0xbf068113#32
]

private def rdBlkP : List (BitVec 32) := (rodecCode.drop 0).take 2
private def rdBlkD : List (BitVec 32) := (rodecCode.drop 2).take 1
private def rdBlkB : List (BitVec 32) := (rodecCode.drop 4).take 5
private def rdBlkT : List (BitVec 32) := (rodecCode.drop 9).take 3
private def rdBlkQ : List (BitVec 32) := (rodecCode.drop 12).take 3
private def rdBlkR : List (BitVec 32) := (rodecCode.drop 16).take 2
private def rdBlkF : List (BitVec 32) := (rodecCode.drop 18).take 3
private def rdBlkG : List (BitVec 32) := (rodecCode.drop 21).take 2
private def rdBlkE : List (BitVec 32) := (rodecCode.drop 24).take 3
private def rdBlkS : List (BitVec 32) := (rodecCode.drop 27).take 1
private def rdBlkU : List (BitVec 32) := (rodecCode.drop 28).take 5
private def rdBlkX : List (BitVec 32) := (rodecCode.drop 34).take 1

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 3
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymB := symRun {} rdBlkB 0x1000#64 6
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 4
shrincs_block rdSymQ := symRun {} rdBlkQ 0x1000#64 4
shrincs_block rdSymR := symRun {} rdBlkR 0x1000#64 3
shrincs_block rdSymF := symRun {} rdBlkF 0x1000#64 4
shrincs_block rdSymG := symRun {} rdBlkG 0x1000#64 3
shrincs_block rdSymE := symRun {} rdBlkE 0x1000#64 4
shrincs_block rdSymS := symRun {} rdBlkS 0x1000#64 2
shrincs_block rdSymU := symRun {} rdBlkU 0x1000#64 6
shrincs_block rdSymX := symRun {} rdBlkX 0x1000#64 2

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepB : allPcIndep rdBlkB = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepQ : allPcIndep rdBlkQ = true := rfl
private theorem rdIndepR : allPcIndep rdBlkR = true := rfl
private theorem rdIndepF : allPcIndep rdBlkF = true := rfl
private theorem rdIndepG : allPcIndep rdBlkG = true := rfl
private theorem rdIndepE : allPcIndep rdBlkE = true := rfl
private theorem rdIndepS : allPcIndep rdBlkS = true := rfl
private theorem rdIndepU : allPcIndep rdBlkU = true := rfl
private theorem rdIndepX : allPcIndep rdBlkX = true := rfl
private theorem rdPresP : regFilePreserved [.x11, .x13] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x12] rdSymD.res.st.regs = true := rfl
private theorem rdPresB : regFilePreserved [.x2, .x12, .x15] rdSymB.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x11] rdSymT.res.st.regs = true := rfl
private theorem rdPresQ : regFilePreserved [.x6, .x7, .x30] rdSymQ.res.st.regs = true := rfl
private theorem rdPresR : regFilePreserved [.x2, .x29] rdSymR.res.st.regs = true := rfl
private theorem rdPresF : regFilePreserved [.x15, .x29] rdSymF.res.st.regs = true := rfl
private theorem rdPresG : regFilePreserved [.x28] rdSymG.res.st.regs = true := rfl
private theorem rdPresE : regFilePreserved [.x11, .x28] rdSymE.res.st.regs = true := rfl
private theorem rdPresS : regFilePreserved [] rdSymS.res.st.regs = true := rfl
private theorem rdPresU : regFilePreserved [.x5, .x6, .x7, .x28, .x30] rdSymU.res.st.regs = true := rfl
private theorem rdPresX : regFilePreserved [.x2] rdSymX.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilB : rdSymB.res.st.mem = [] := rfl
private theorem rdMemNilQ : rdSymQ.res.st.mem = [] := rfl
private theorem rdMemNilR : rdSymR.res.st.mem = [] := rfl
private theorem rdMemNilF : rdSymF.res.st.mem = [] := rfl
private theorem rdMemNilG : rdSymG.res.st.mem = [] := rfl
private theorem rdMemNilE : rdSymE.res.st.mem = [] := rfl
private theorem rdMemNilS : rdSymS.res.st.mem = [] := rfl
private theorem rdMemNilU : rdSymU.res.st.mem = [] := rfl
private theorem rdMemNilX : rdSymX.res.st.mem = [] := rfl

/-! ### Stage 1: the dword stream -/

/-- One stream byte: `lb a4, 0(sp)` and `[addi sp, andi, slli, or, bltz]` (`6` steps). -/
private theorem rd_byte {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 460) (hpc : s.pc = R + 12#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffd50 + j)) = lebBytes.getD j 0#8) :
    ∃ t, Steps image s 6 6 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 12#64 else R + 36#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + (j + 1)) ∧
      t.getReg .x12 = accStep (s.getReg .x12) j ∧
      RegsPreserved [.x2, .x12, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 3 0x00010703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffd50 + j) := by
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
    (e : Nat) (he : e ≤ 460) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = false) :
    ∀ n j (s : MachineState), j + n + 1 = e →
      (∀ j', j ≤ j' → j' + 1 < e → BitVec.slt (sbyte j') 0#64 = true) →
      s.pc = R + 12#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffd50 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (6 * (n + 1)) (6 * (n + 1)) t ∧ t.pc = R + 36#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + e) ∧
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
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + lebOff d))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfff720 + 8 * d))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 0xfffb30)
    (hbytes : ∀ i, lebOff d ≤ i → i < 460 →
      s.getByte (BitVec.ofNat 64 (0xfffd50 + i)) = lebBytes.getD i 0#8) :
    ∃ t, Steps image s (4 + 6 * (lebOff (d + 1) - lebOff d)) (4 + 6 * (lebOff (d + 1) - lebOff d)) t ∧
      t.pc = (if d + 1 < 130 then R + 8#64 else R + 48#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + lebOff (d + 1)) ∧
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
  have ht2 : t.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + lebOff (d + 1)) := by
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
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfff720 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : i < 686) :
    t.getByte (BitVec.ofNat 64 (0xfffd50 + i)) = s.getByte (BitVec.ofNat 64 (0xfffd50 + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 129`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n d (s : MachineState), d + n = 129 → s.pc = R + 8#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + lebOff d) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfff720 + 8 * d) →
      s.getReg .x13 = BitVec.ofNat 64 0xfffb30 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff720 + 8 * k)) = rodataWord k) →
      (∀ i, lebOff d ≤ i → i < 686 →
        s.getByte (BitVec.ofNat 64 (0xfffd50 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (4 * (n + 1) + 6 * (460 - lebOff d)) (4 * (n + 1) + 6 * (460 - lebOff d)) t ∧
        t.pc = R + 48#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + 460) ∧
        t.getReg .x11 = BitVec.ofNat 64 (0xfff720 + 8 * 130) ∧
        (∀ k < 130, t.getMem (BitVec.ofNat 64 (0xfff720 + 8 * k)) = rodataWord k) ∧
        (∀ i, 460 ≤ i → i < 686 →
          t.getByte (BitVec.ofNat 64 (0xfffd50 + i)) = lebBytes.getD i 0#8) ∧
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

/-! ### Stage 2: the fields -/

/-- `[and a5, t4, t1; srl t4, t4, t5; beqz t4, rf]`. -/
private theorem rd_F {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) {buf mask kk : Word} (hpc : s.pc = R + 72#64)
    (h29 : s.getReg .x29 = buf) (h6 : s.getReg .x6 = mask) (h30 : s.getReg .x30 = kk) :
    ∃ t, Steps image s 3 3 t ∧
      t.pc = (if buf >>> (kk.toNat % 64) = 0#64 then R + 60#64 else R + 84#64) ∧
      t.getReg .x15 = buf &&& mask ∧ t.getReg .x29 = buf >>> (kk.toNat % 64) ∧
      (∀ a, t.getMem a = s.getMem a) ∧ RegsPreserved [.x15, .x29] s t := by
  have hst := symRun_reloc rdSymF rdIndepF (CodeAt.sub hcode 18 3 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymF.res, Oblig.all])
  set t := rdSymF.res.st.toState s (rdSymF.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 18)) - 0x1000#64)) with ht
  refine ⟨t, Steps.of_eq hst (by simp [rdSymF.res]) (by simp [rdSymF.res]), ?_, ?_, ?_,
    SymState.memEq_of_nil rdMemNilF s _, SymState.regsPreserved rdPresF s _⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymF.res, E.eval, CmpOp.eval, BinOp.eval, h29, h30]
    by_cases hc : buf >>> (kk.toNat % 64) = 0#64
    · simp [hc]; bv_omega
    · simp [hc]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymF.res, RegFile.get, E.eval, BinOp.eval, h29, h6]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymF.res, RegFile.get, E.eval, BinOp.eval, h29, h30]

/-- The refill: `lbu t4, 0(sp)` and `[addi sp, sp, 1; ori t4, t4, 256]`. -/
private theorem rd_refill {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (pos : Nat) (hpos : pos < 226) (hpc : s.pc = R + 60#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xffff1c + pos))
    (hb : s.getByte (BitVec.ofNat 64 (0xffff1c + pos)) = lebBytes.getD (460 + pos) 0#8) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = R + 72#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xffff1c + (pos + 1)) ∧ t.getReg .x29 = ibyte pos ∧
      (∀ a, t.getMem a = s.getMem a) ∧ RegsPreserved [.x2, .x29] s t := by
  have hf : fetch image s = some (.base (.LBU .x29 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 15 0x00014e83#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xffff1c + pos) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := Steps.of_lbu hf hv
  set s1 := (s.setReg .x29 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 16) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_29 : s1.getReg .x29 = (lebBytes.getD (460 + pos) 0#8).zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]
  have hs1_ne : ∀ r, r ≠ .x29 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst := symRun_reloc rdSymR rdIndepR (CodeAt.sub hcode 16 2 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymR.res, Oblig.all])
  set t := rdSymR.res.st.toState s1 (rdSymR.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with ht
  have hregR : RegsPreserved [.x2, .x29] s1 t := SymState.regsPreserved rdPresR s1 _
  refine ⟨t, Steps.of_eq (hlb.trans hst) (by simp [rdSymR.res]) (by simp [rdSymR.res]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymR.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymR.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymR.res, RegFile.get, E.eval, BinOp.eval, hs1_29]
    all_goals rfl
  · intro a; rw [SymState.memEq_of_nil rdMemNilR s1 _ a, hs1_mem]
  · intro r hr
    rw [hregR r hr, hs1_ne r (fun h => hr (by rw [h]; simp))]

/-- One field, with its refill if there is one. -/
private theorem fld_sim {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) {kk mask : Word}
    {pos : Nat} {buf : Word} {s : MachineState} {v : Word} {pos' : Nat} {buf' : Word} {n : Nat}
    (h : fld kk mask pos buf = some (v, pos', buf', n))
    (hpc : s.pc = R + 72#64) (h6 : s.getReg .x6 = mask) (h30 : s.getReg .x30 = kk)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xffff1c + pos)) (h29 : s.getReg .x29 = buf)
    (hbytes : ∀ p, pos ≤ p → p < 226 →
      s.getByte (BitVec.ofNat 64 (0xffff1c + p)) = lebBytes.getD (460 + p) 0#8) :
    ∃ t, Steps image s n n t ∧ t.pc = R + 84#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xffff1c + pos') ∧ t.getReg .x29 = buf' ∧ t.getReg .x15 = v ∧
      pos ≤ pos' ∧ (∀ a, t.getMem a = s.getMem a) ∧ RegsPreserved [.x2, .x15, .x29] s t := by
  obtain ⟨t1, hst1, ht1pc, ht1_15, ht1_29, hmem1, hreg1⟩ := rd_F hcode s hpc h29 h6 h30
  unfold fld at h
  by_cases hz : buf >>> (kk.toNat % 64) = 0#64
  · rw [if_pos hz] at h
    by_cases hp : pos < 226 ∧ ibyte pos >>> (kk.toNat % 64) ≠ 0#64
    · rw [if_pos hp] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨t2, hst2, ht2pc, ht2_2, ht2_29, hmem2, hreg2⟩ := rd_refill hcode t1 pos hp.1
        (by rw [ht1pc, if_pos hz]) (by rw [hreg1 .x2 (by decide), hsp])
        (by rw [getByte_of_memEq hmem1]; exact hbytes pos le_rfl hp.1)
      obtain ⟨t3, hst3, ht3pc, ht3_15, ht3_29, hmem3, hreg3⟩ := rd_F hcode t2 ht2pc ht2_29
        (by rw [hreg2 .x6 (by decide), hreg1 .x6 (by decide), h6])
        (by rw [hreg2 .x30 (by decide), hreg1 .x30 (by decide), h30])
      refine ⟨t3, Steps.of_eq ((hst1.trans hst2).trans hst3) rfl rfl, by rw [ht3pc, if_neg hp.2], ?_,
        ht3_29, ht3_15, Nat.le_succ _, fun a => by rw [hmem3, hmem2, hmem1], ?_⟩
      · rw [hreg3 .x2 (by decide), ht2_2]
      · exact (RegsPreserved.trans (c := [.x2, .x15, .x29]) hreg1 hreg2 (by decide) (by decide)).trans
          hreg3 (by decide) (by decide)
    · rw [if_neg hp] at h; exact absurd h (by simp)
  · rw [if_neg hz] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨t1, hst1, by rw [ht1pc, if_neg hz], by rw [hreg1 .x2 (by decide), hsp], ht1_29, ht1_15, le_rfl,
      hmem1, hreg1.mono (by decide)⟩

/-- `[add t3, t3, a5; beq a5, t1, f]`. -/
private theorem rd_G {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) {v mask acc : Word} (hpc : s.pc = R + 84#64)
    (h15 : s.getReg .x15 = v) (h6 : s.getReg .x6 = mask) (h28 : s.getReg .x28 = acc) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if v = mask then R + 72#64 else R + 92#64) ∧
      t.getReg .x28 = acc + v ∧ (∀ a, t.getMem a = s.getMem a) ∧ RegsPreserved [.x28] s t := by
  have hst := symRun_reloc rdSymG rdIndepG (CodeAt.sub hcode 21 2 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymG.res, Oblig.all])
  set t := rdSymG.res.st.toState s (rdSymG.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 21)) - 0x1000#64)) with ht
  refine ⟨t, Steps.of_eq hst (by simp [rdSymG.res]) (by simp [rdSymG.res]), ?_, ?_,
    SymState.memEq_of_nil rdMemNilG s _, SymState.regsPreserved rdPresG s _⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymG.res, E.eval, CmpOp.eval, h15, h6]
    by_cases hc : v = mask
    · simp [hc]; bv_omega
    · simp [hc]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymG.res, RegFile.get, E.eval, BinOp.eval, h15, h28]

/-- The fields of one entry, up to its `sh`. -/
private theorem ent_sim {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) (kk mask : Word) :
    ∀ (fuel pos : Nat) (buf acc : Word) (s : MachineState) (pos' : Nat) (buf' acc' : Word) (n : Nat),
      ent kk mask fuel pos buf acc = some (pos', buf', acc', n) →
      s.pc = R + 72#64 → s.getReg .x6 = mask → s.getReg .x30 = kk →
      s.getReg .x2 = BitVec.ofNat 64 (0xffff1c + pos) → s.getReg .x29 = buf → s.getReg .x28 = acc →
      (∀ p, pos ≤ p → p < 226 →
        s.getByte (BitVec.ofNat 64 (0xffff1c + p)) = lebBytes.getD (460 + p) 0#8) →
      ∃ t, Steps image s n n t ∧ t.pc = R + 92#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xffff1c + pos') ∧ t.getReg .x29 = buf' ∧ t.getReg .x28 = acc' ∧
        pos ≤ pos' ∧ (∀ a, t.getMem a = s.getMem a) ∧ RegsPreserved [.x2, .x15, .x28, .x29] s t := by
  intro fuel
  induction fuel with
  | zero => intro pos buf acc s pos' buf' acc' n h; exact absurd h (by simp [ent])
  | succ fuel ih =>
    intro pos buf acc s pos' buf' acc' n h hpc h6 h30 hsp h29 h28 hbytes
    rw [ent] at h
    cases hf : fld kk mask pos buf with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some x =>
      obtain ⟨v, p1, b1, n1⟩ := x
      rw [hf] at h
      dsimp only at h
      obtain ⟨t1, hst1, ht1pc, ht1_2, ht1_29, ht1_15, hle1, hmem1, hreg1⟩ :=
        fld_sim hcode hf hpc h6 h30 hsp h29 hbytes
      obtain ⟨t2, hst2, ht2pc, ht2_28, hmem2, hreg2⟩ := rd_G hcode t1 ht1pc ht1_15
        (by rw [hreg1 .x6 (by decide), h6]) (by rw [hreg1 .x28 (by decide), h28])
      by_cases hv : v = mask
      · rw [if_pos hv] at h
        cases hr : ent kk mask fuel p1 b1 (acc + v) with
        | none => rw [hr] at h; exact absurd h (by simp)
        | some y =>
          obtain ⟨p2, b2, a2, m⟩ := y
          rw [hr] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨t, hst, htpc, ht_2, ht_29, ht_28, hle, hmem, hreg⟩ := ih p1 b1 (acc + v) t2 _ _ _ _ hr
            (by rw [ht2pc, if_pos hv])
            (by rw [hreg2 .x6 (by decide), hreg1 .x6 (by decide), h6])
            (by rw [hreg2 .x30 (by decide), hreg1 .x30 (by decide), h30])
            (by rw [hreg2 .x2 (by decide), ht1_2])
            (by rw [hreg2 .x29 (by decide), ht1_29])
            ht2_28
            (fun p h1 h2 => by
              rw [getByte_of_memEq hmem2, getByte_of_memEq hmem1]; exact hbytes p (by omega) h2)
          refine ⟨t, Steps.of_eq ((hst1.trans hst2).trans hst) rfl rfl, htpc, ht_2, ht_29, ht_28,
            by omega, fun a => by rw [hmem, hmem2, hmem1], ?_⟩
          exact ((RegsPreserved.trans (c := [.x2, .x15, .x28, .x29]) hreg1 hreg2 (by decide) (by decide)).trans
            hreg (by decide) (by decide))
      · rw [if_neg hv] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        refine ⟨t2, hst1.trans hst2, by rw [ht2pc, if_neg hv], ?_, ?_, ht2_28, hle1,
          fun a => by rw [hmem2, hmem1], ?_⟩
        · rw [hreg2 .x2 (by decide), ht1_2]
        · rw [hreg2 .x29 (by decide), ht1_29]
        · exact RegsPreserved.trans (c := [.x2, .x15, .x28, .x29]) hreg1 hreg2 (by decide) (by decide)

/-- `sh t3, 0(a1)` and `[add t3, t3, t0; addi a1, a1, 2; bne a1, t2, f]`. -/
private theorem rd_emit {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) {A Z : Nat} {v base : Word} (hpc : s.pc = R + 92#64)
    (hA : A + 2 ≤ 0x1000000) (hev : A % 2 = 0) (hZ : Z ≤ 0x1000000)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 A) (h28 : s.getReg .x28 = v) (h5 : s.getReg .x5 = base)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 Z) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = (if A + 2 = Z then R + 108#64 else R + 72#64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (A + 2) ∧ t.getReg .x28 = v + base ∧
      t.getByte (BitVec.ofNat 64 A) = (v.truncate 16 : BitVec 16).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (A + 1)) = ((v.truncate 16 : BitVec 16) >>> 8).truncate 8 ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 A → a ≠ BitVec.ofNat 64 (A + 1) → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa ≠ alignToDword (BitVec.ofNat 64 A) → t.getMem wa = s.getMem wa) ∧
      RegsPreserved [.x11, .x28] s t := by
  obtain ⟨s1, hst1, hs1pc, hs1r, hs1lo, hs1hi, hs1o, hs1m⟩ :=
    sh_step (A := A) (v := v)
      (show fetch image s = some (.base (.SH .x11 .x28 0#12)) by
        rw [CodeAt.fetch_at hcode 23 0x01c59023#32 rfl s (by rw [hpc])]; rfl)
      (by rw [h11, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]) hA hev h28
  have hs1pc' : s1.pc = R + BitVec.ofNat 64 (4 * 24) := by rw [hs1pc, hpc]; bv_omega
  have hst := symRun_reloc rdSymE rdIndepE (CodeAt.sub hcode 24 3 (by decide)) s1 hs1pc'
    (by simp [Result.obligs, rdSymE.res, Oblig.all])
  set t := rdSymE.res.st.toState s1 (rdSymE.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 24)) - 0x1000#64)) with ht
  have hregE : RegsPreserved [.x11, .x28] s1 t := SymState.regsPreserved rdPresE s1 _
  have hmemE : ∀ a, t.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilE s1 _
  refine ⟨t, Steps.of_eq (hst1.trans hst) (by simp [rdSymE.res]) (by simp [rdSymE.res]), ?_, ?_, ?_, ?_, ?_,
    fun a h0 h1 => by rw [getByte_of_memEq hmemE]; exact hs1o a h0 h1,
    fun wa hwa => by rw [hmemE]; exact hs1m wa hwa,
    fun r hr => by rw [hregE r hr, hs1r]⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymE.res, E.eval, CmpOp.eval, BinOp.eval, hs1r, h11, h7, bv_ofNat_add]
    by_cases hc : A + 2 = Z
    · subst hc
      simp; bv_omega
    · have hne : BitVec.ofNat 64 (A + 2) ≠ BitVec.ofNat 64 Z := ofNat_ne hc (by omega) (by omega)
      simp [hc, hne]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymE.res, RegFile.get, E.eval, BinOp.eval, hs1r, h11, bv_ofNat_add]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymE.res, RegFile.get, E.eval, BinOp.eval, hs1r, h28, h5]
  · rw [getByte_of_memEq hmemE]; exact hs1lo
  · rw [getByte_of_memEq hmemE]; exact hs1hi

/-- One table entry: its fields, its store, and the loop test (`n + 4` steps). -/
private theorem rd_entry {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) {kk mask base : Word}
    {pos : Nat} {buf acc : Word} {A Z : Nat} {s : MachineState} {pos' : Nat} {buf' acc' : Word} {n : Nat}
    (h : ent kk mask 8 pos buf acc = some (pos', buf', acc', n))
    (hfree : A + 2 ≤ 0xffff1c + pos' ∨ 0xffff1c + 226 ≤ A)
    (hlo : 0xfffb30 ≤ A) (hA : A + 2 ≤ Z) (hZ : Z ≤ 0x1000000) (hev : A % 2 = 0)
    (hpc : s.pc = R + 72#64) (h6 : s.getReg .x6 = mask) (h30 : s.getReg .x30 = kk)
    (h5 : s.getReg .x5 = base) (h7 : s.getReg .x7 = BitVec.ofNat 64 Z)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xffff1c + pos)) (h29 : s.getReg .x29 = buf)
    (h28 : s.getReg .x28 = acc) (h11 : s.getReg .x11 = BitVec.ofNat 64 A)
    (hbytes : ∀ p, pos ≤ p → p < 226 →
      s.getByte (BitVec.ofNat 64 (0xffff1c + p)) = lebBytes.getD (460 + p) 0#8) :
    ∃ t, Steps image s (n + 4) (n + 4) t ∧ t.pc = (if A + 2 = Z then R + 108#64 else R + 72#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xffff1c + pos') ∧ t.getReg .x29 = buf' ∧
      t.getReg .x28 = acc' + base ∧ t.getReg .x11 = BitVec.ofNat 64 (A + 2) ∧ pos ≤ pos' ∧
      t.getByte (BitVec.ofNat 64 A) = (acc'.truncate 16 : BitVec 16).truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (A + 1)) = ((acc'.truncate 16 : BitVec 16) >>> 8).truncate 8 ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 A → a ≠ BitVec.ofNat 64 (A + 1) → t.getByte a = s.getByte a) ∧
      (∀ p, pos' ≤ p → p < 226 →
        t.getByte (BitVec.ofNat 64 (0xffff1c + p)) = lebBytes.getD (460 + p) 0#8) ∧
      (∀ a : Word, a.toNat < 0xfffb30 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x15, .x28, .x29] s t := by
  obtain ⟨t1, hst1, ht1pc, ht1_2, ht1_29, ht1_28, hle, hmem1, hreg1⟩ :=
    ent_sim hcode kk mask 8 pos buf acc s pos' buf' acc' n h hpc h6 h30 hsp h29 h28 hbytes
  obtain ⟨t, hst, htpc, ht11, ht28, htlo, hthi, hto, htm, hreg⟩ := rd_emit hcode t1 (A := A) (Z := Z) ht1pc
    (by omega) hev hZ (by rw [hreg1 .x11 (by decide), h11]) ht1_28 (by rw [hreg1 .x5 (by decide), h5])
    (by rw [hreg1 .x7 (by decide), h7])
  refine ⟨t, hst1.trans hst, htpc, by rw [hreg .x2 (by decide), ht1_2], by rw [hreg .x29 (by decide), ht1_29],
    ht28, ht11, hle, htlo, hthi, fun a h0 h1 => by rw [hto a h0 h1, getByte_of_memEq hmem1], ?_, ?_, ?_⟩
  · intro p h1 h2
    rw [hto _ (ofNat_ne (by omega) (by omega) (by omega)) (ofNat_ne (by omega) (by omega) (by omega)),
      getByte_of_memEq hmem1]
    exact hbytes p (by omega) h2
  · intro a ha
    rw [htm a (fun h => by rw [h, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at ha; omega), hmem1]
  · exact RegsPreserved.trans (c := [.x2, .x11, .x15, .x28, .x29]) hreg1 hreg (by decide) (by decide)

/-- A table of `cnt + 1` entries stored from `A` up to `Z`. -/
private theorem tab_sim {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) (kk mask base : Word)
    (Z : Nat) (hZ : Z ≤ 0x1000000) :
    ∀ (cnt pos : Nat) (buf acc : Word) (A : Nat) (s : MachineState) (pos' : Nat) (buf' acc' : Word)
      (n : Nat) (l : List Word),
      tab kk mask base (cnt + 1) pos buf acc A = some (pos', buf', acc', n, l) →
      A + 2 * (cnt + 1) = Z → 0xfffb30 ≤ A → A % 2 = 0 →
      s.pc = R + 72#64 → s.getReg .x6 = mask → s.getReg .x30 = kk → s.getReg .x5 = base →
      s.getReg .x7 = BitVec.ofNat 64 Z →
      s.getReg .x2 = BitVec.ofNat 64 (0xffff1c + pos) → s.getReg .x29 = buf → s.getReg .x28 = acc →
      s.getReg .x11 = BitVec.ofNat 64 A →
      (∀ p, pos ≤ p → p < 226 →
        s.getByte (BitVec.ofNat 64 (0xffff1c + p)) = lebBytes.getD (460 + p) 0#8) →
      ∃ t, Steps image s n n t ∧ t.pc = R + 108#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xffff1c + pos') ∧ t.getReg .x29 = buf' ∧
        t.getReg .x28 = acc' ∧ t.getReg .x11 = BitVec.ofNat 64 Z ∧
        (∀ j < 2 * (cnt + 1), t.getByte (BitVec.ofNat 64 (A + j)) = (wbytes l).getD j 0#8) ∧
        (∀ a : Word, a.toNat < A ∨ Z ≤ a.toNat → t.getByte a = s.getByte a) ∧
        (∀ a : Word, a.toNat < 0xfffb30 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x15, .x28, .x29] s t := by
  intro cnt
  induction cnt with
  | zero =>
    intro pos buf acc A s pos' buf' acc' n l h hAZ hlo hev hpc h6 h30 h5 h7 hsp h29 h28 h11 hbytes
    rw [tab] at h
    cases he : ent kk mask 8 pos buf acc with
    | none => rw [he] at h; exact absurd h (by simp)
    | some x =>
      obtain ⟨p1, b1, a1, n1⟩ := x
      rw [he] at h
      dsimp only at h
      by_cases hfree : A + 2 ≤ 0xffff1c + p1 ∨ 0xffff1c + 226 ≤ A
      · rw [if_pos hfree, tab] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨t, hst, htpc, ht2, ht29, ht28, ht11, _, htlo, hthi, hto, _, htm, hreg⟩ :=
          rd_entry hcode he hfree hlo (by omega) hZ hev hpc h6 h30 h5 h7 hsp h29 h28 h11 hbytes
        refine ⟨t, hst, by rw [htpc, if_pos (by omega)], ht2, ht29, ht28, by rw [ht11, ← hAZ], ?_, ?_, htm,
          hreg⟩
        · intro j hj
          rcases j with _ | _ | j
          · exact htlo
          · exact hthi
          · omega
        · intro a ha
          exact hto a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
            (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
      · rw [if_neg hfree] at h; exact absurd h (by simp)
  | succ cnt ih =>
    intro pos buf acc A s pos' buf' acc' n l h hAZ hlo hev hpc h6 h30 h5 h7 hsp h29 h28 h11 hbytes
    rw [tab] at h
    cases he : ent kk mask 8 pos buf acc with
    | none => rw [he] at h; exact absurd h (by simp)
    | some x =>
      obtain ⟨p1, b1, a1, n1⟩ := x
      rw [he] at h
      dsimp only at h
      by_cases hfree : A + 2 ≤ 0xffff1c + p1 ∨ 0xffff1c + 226 ≤ A
      · rw [if_pos hfree] at h
        cases hr : tab kk mask base (cnt + 1) p1 b1 (a1 + base) (A + 2) with
        | none => rw [hr] at h; exact absurd h (by simp)
        | some y =>
          obtain ⟨p2, b2, a2, m, l2⟩ := y
          rw [hr] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨t1, hst1, ht1pc, ht1_2, ht1_29, ht1_28, ht1_11, _, ht1lo, ht1hi, ht1o, ht1bytes, ht1m,
            hreg1⟩ := rd_entry hcode he hfree hlo (by omega) hZ hev hpc h6 h30 h5 h7 hsp h29 h28 h11 hbytes
          obtain ⟨t, hst, htpc, ht2, ht29, ht28, ht11, htout, htframe, htm, hreg⟩ :=
            ih p1 b1 (a1 + base) (A + 2) t1 _ _ _ _ _ hr (by omega) (by omega) (by omega)
              (by rw [ht1pc, if_neg (by omega)])
              (by rw [hreg1 .x6 (by decide), h6]) (by rw [hreg1 .x30 (by decide), h30])
              (by rw [hreg1 .x5 (by decide), h5]) (by rw [hreg1 .x7 (by decide), h7])
              ht1_2 ht1_29 ht1_28 ht1_11 ht1bytes
          refine ⟨t, hst1.trans hst, htpc, ht2, ht29, ht28, ht11, ?_, ?_,
            fun a ha => by rw [htm a ha, ht1m a ha],
            hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
          · intro j hj
            rcases j with _ | _ | j
            · exact (htframe (BitVec.ofNat 64 A)
                (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1lo
            · exact (htframe (BitVec.ofNat 64 (A + 1))
                (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans ht1hi
            · have h := htout j (by omega)
              rw [show A + 2 + j = A + (j + 1 + 1) by omega] at h
              exact h
          · intro a ha
            rw [htframe a (by omega)]
            exact ht1o a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
              (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
      · rw [if_neg hfree] at h; exact absurd h (by simp)

/-- `bnez t0, done`. -/
private theorem rd_S {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) {base : Word} (hpc : s.pc = R + 108#64) (h5 : s.getReg .x5 = base) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = (if base = 0#64 then R + 112#64 else R + 136#64) ∧
      (∀ a, t.getMem a = s.getMem a) ∧ RegsPreserved [] s t := by
  have hst := symRun_reloc rdSymS rdIndepS (CodeAt.sub hcode 27 1 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymS.res, Oblig.all])
  set t := rdSymS.res.st.toState s (rdSymS.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 27)) - 0x1000#64)) with ht
  refine ⟨t, Steps.of_eq hst (by simp [rdSymS.res]) (by simp [rdSymS.res]), ?_,
    SymState.memEq_of_nil rdMemNilS s _, SymState.regsPreserved rdPresS s _⟩
  rw [ht, SymState.toState_pc]
  simp only [rdSymS.res, E.eval, CmpOp.eval, h5]
  by_cases hc : base = 0#64
  · simp [hc]; bv_omega
  · simp [hc]; bv_omega

/-! ### The whole decoder -/

private theorem rp_step {c a : List Reg} {s t u : MachineState} (h1 : RegsPreserved c s t)
    (h2 : RegsPreserved a t u) (ha : ∀ r ∈ a, r ∈ c) : RegsPreserved c s u :=
  h1.trans h2 (fun _ h => h) ha

set_option maxHeartbeats 2000000 in
/-- `rodec` from its entry `R` to `R + 140` (`10536` steps): `sp = DATA_BASE`, `RodataAt`, memory
below `DATA_BASE` unchanged, only `sp`, `t0`, `t1`, `t2`, `a1 .. a5`, `t3`, `t4`, `t5` written.
`t0` and `t3` must be zero on entry. -/
theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffd50#64)
    (h5 : s.getReg .x5 = 0#64) (h28 : s.getReg .x28 = 0#64) (hleb : LebAt s) :
    ∃ t, Steps image s 10536 10536 t ∧ t.pc = R + 140#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff720 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30] s t := by
  -- `addi a1, sp, -1584; addi a3, sp, -544`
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
  -- `li t1, 3; li t5, 2; addi t2, a1, 806`
  have hstQ := symRun_reloc rdSymQ rdIndepQ (CodeAt.sub hcode 12 3 (by decide)) s2
    (by rw [hs2pc]) (by simp [Result.obligs, rdSymQ.res, Oblig.all])
  set s3 := rdSymQ.res.st.toState s2 (rdSymQ.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hs3
  have hregQ : RegsPreserved [.x6, .x7, .x30] s2 s3 := SymState.regsPreserved rdPresQ s2 _
  have hmemQ : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilQ s2 _
  have hs3pc : s3.pc = R + 60#64 := by
    rw [hs3, SymState.toState_pc]; simp only [rdSymQ.res, E.eval]; bv_omega
  have hs3_6 : s3.getReg .x6 = 3#64 := by
    rw [hs3, SymState.toState_getReg]; simp only [rdSymQ.res, RegFile.get, E.eval]
  have hs3_30 : s3.getReg .x30 = 2#64 := by
    rw [hs3, SymState.toState_getReg]; simp only [rdSymQ.res, RegFile.get, E.eval]
  have hs3_7 : s3.getReg .x7 = BitVec.ofNat 64 0xfffe56 := by
    rw [hs3, SymState.toState_getReg]; simp only [rdSymQ.res, RegFile.get, E.eval, BinOp.eval, hs2_11]
    all_goals rfl
  have hleb3 : ∀ p, p < 226 →
      s3.getByte (BitVec.ofNat 64 (0xffff1c + p)) = lebBytes.getD (460 + p) 0#8 := fun p hp => by
    have h := hs2tail (460 + p) (by omega) (by omega)
    rw [show 0xfffd50 + (460 + p) = 0xffff1c + p by omega] at h
    rw [getByte_of_memEq hmemQ, h]
  -- the first refill
  obtain ⟨s4, hstR, hs4pc, hs4_2, hs4_29, hmemR, hregR⟩ := rd_refill hcode s3 0 (by decide) hs3pc
    (by rw [hregQ .x2 (by decide), hs2_2]) (hleb3 0 (by decide))
  -- the long table
  obtain ⟨l0, htab0, hl0⟩ := tabOut_some tab0_ok
  obtain ⟨s5, hst0, hs5pc, hs5_2, hs5_29, _, hs5_11, hs5out, hs5frame, hs5m, hreg0⟩ :=
    tab_sim hcode 2#64 3#64 0#64 0xfffe56 (by decide) 402 1 (ibyte 0) 0#64 0xfffb30 s4 _ _ _ _ _ htab0
      (by decide) (by decide) (by decide) hs4pc
      (by rw [hregR .x6 (by decide), hs3_6]) (by rw [hregR .x30 (by decide), hs3_30])
      (by rw [hregR .x5 (by decide), hregQ .x5 (by decide), hregL .x5 (by decide), hregP .x5 (by decide), h5])
      (by rw [hregR .x7 (by decide), hs3_7])
      hs4_2 hs4_29
      (by rw [hregR .x28 (by decide), hregQ .x28 (by decide), hregL .x28 (by decide), hregP .x28 (by decide),
        h28])
      (by rw [hregR .x11 (by decide), hregQ .x11 (by decide), hs2_11])
      (fun p _ h2 => by rw [getByte_of_memEq hmemR]; exact hleb3 p h2)
  -- `bnez t0, done` (not taken), the short table's set-up, `j f`
  obtain ⟨s6, hstS, hs6pc, hmemS, hregS⟩ := rd_S hcode s5 hs5pc
    (show s5.getReg .x5 = 0#64 by
      rw [hreg0 .x5 (by decide), hregR .x5 (by decide), hregQ .x5 (by decide), hregL .x5 (by decide),
        hregP .x5 (by decide), h5])
  have hs6pc' : s6.pc = R + 112#64 := by rw [hs6pc, if_pos rfl]
  have hstU := symRun_reloc rdSymU rdIndepU (CodeAt.sub hcode 28 5 (by decide)) s6
    (by rw [hs6pc']) (by simp [Result.obligs, rdSymU.res, Oblig.all])
  set s7 := rdSymU.res.st.toState s6 (rdSymU.res.pc.eval s6 + ((R + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hs7
  have hregU : RegsPreserved [.x5, .x6, .x7, .x28, .x30] s6 s7 := SymState.regsPreserved rdPresU s6 _
  have hmemU : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil rdMemNilU s6 _
  have hs7pc : s7.pc = R + 132#64 := by
    rw [hs7, SymState.toState_pc]; simp only [rdSymU.res, E.eval]; bv_omega
  have hs7_5 : s7.getReg .x5 = 4#64 := by
    rw [hs7, SymState.toState_getReg]; simp only [rdSymU.res, RegFile.get, E.eval]
  have hs7_6 : s7.getReg .x6 = 15#64 := by
    rw [hs7, SymState.toState_getReg]; simp only [rdSymU.res, RegFile.get, E.eval]
  have hs7_30 : s7.getReg .x30 = 4#64 := by
    rw [hs7, SymState.toState_getReg]; simp only [rdSymU.res, RegFile.get, E.eval]
  have hs7_28 : s7.getReg .x28 = 0#64 := by
    rw [hs7, SymState.toState_getReg]; simp only [rdSymU.res, RegFile.get, E.eval]
  have hs7_7 : s7.getReg .x7 = BitVec.ofNat 64 0x1000000 := by
    rw [hs7, SymState.toState_getReg]
    simp only [rdSymU.res, RegFile.get, E.eval, BinOp.eval, hregS .x7 (by decide), hreg0 .x7 (by decide),
      hregR .x7 (by decide), hs3_7]
    all_goals rfl
  have hfJ : fetch image s7 = some (.base (.JAL .x0 0x1fffc4#21)) := by
    rw [CodeAt.fetch_at hcode 33 0xfc5ff06f#32 rfl s7 (by rw [hs7pc])]; rfl
  have hstJ := Steps.of_j hfJ
  set s8 := s7.setPC (s7.pc + signExtend21 0x1fffc4#21) with hs8
  have hs8pc : s8.pc = R + 72#64 := by
    show s7.pc + signExtend21 0x1fffc4#21 = _
    rw [hs7pc, show signExtend21 0x1fffc4#21 = 18446744073709551556#64 from rfl]; bv_omega
  have hs8r : ∀ r, s8.getReg r = s7.getReg r := fun r => MachineState.getReg_setPC
  have hmemJ : ∀ a, s8.getMem a = s7.getMem a := fun a => MachineState.getMem_setPC
  -- the short table
  obtain ⟨lM, htabM, hlM⟩ := tabOut_some tabM_ok
  obtain ⟨s9, hstM, hs9pc, _, _, _, _, hs9out, hs9frame, hs9m, hregM⟩ :=
    tab_sim hcode 4#64 15#64 4#64 0x1000000 (by decide) 212 117 16#64 0#64 0xfffe56 s8 _ _ _ _ _ htabM
      (by decide) (by decide) (by decide) hs8pc
      (by rw [hs8r, hs7_6]) (by rw [hs8r, hs7_30]) (by rw [hs8r, hs7_5]) (by rw [hs8r, hs7_7])
      (by rw [hs8r, hregU .x2 (by decide), hregS .x2 (by decide), hs5_2])
      (by rw [hs8r, hregU .x29 (by decide), hregS .x29 (by decide), hs5_29])
      (by rw [hs8r, hs7_28])
      (by rw [hs8r, hregU .x11 (by decide), hregS .x11 (by decide), hs5_11])
      (fun p _ h2 => by
        rw [getByte_of_memEq hmemJ, getByte_of_memEq hmemU, getByte_of_memEq hmemS,
          hs5frame _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), getByte_of_memEq hmemR]
        exact hleb3 p h2)
  -- `bnez t0, done` (taken) and `addi sp, a3, -1040`
  obtain ⟨s10, hstS2, hs10pc, hmemS2, hregS2⟩ := rd_S hcode s9 hs9pc
    (show s9.getReg .x5 = 4#64 by rw [hregM .x5 (by decide), hs8r, hs7_5])
  have hs10pc' : s10.pc = R + 136#64 := by rw [hs10pc, if_neg (by decide)]
  have hstX := symRun_reloc rdSymX rdIndepX (CodeAt.sub hcode 34 1 (by decide)) s10
    (by rw [hs10pc']) (by simp [Result.obligs, rdSymX.res, Oblig.all])
  set t := rdSymX.res.st.toState s10 (rdSymX.res.pc.eval s10 + ((R + BitVec.ofNat 64 (4 * 34)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s10 t := SymState.regsPreserved rdPresX s10 _
  have hmemX : ∀ a, t.getMem a = s10.getMem a := SymState.memEq_of_nil rdMemNilX s10 _
  have hs10_13 : s10.getReg .x13 = BitVec.ofNat 64 0xfffb30 := by
    rw [hregS2 .x13 (by decide), hregM .x13 (by decide), hs8r, hregU .x13 (by decide),
      hregS .x13 (by decide), hreg0 .x13 (by decide), hregR .x13 (by decide), hregQ .x13 (by decide),
      hregL .x13 (by decide), hs1_13]
  refine ⟨t, Steps.of_eq
    ((((((((((hstP.trans hstL).trans hstQ).trans hstR).trans hst0).trans hstS).trans hstU).trans hstJ).trans
      hstM).trans hstS2).trans hstX)
    (by simp [rdSymP.res, rdSymQ.res, rdSymU.res, rdSymX.res, show lebOff 0 = 0 from rfl])
    (by simp [rdSymP.res, rdSymQ.res, rdSymU.res, rdSymX.res, show lebOff 0 = 0 from rfl]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymX.res, RegFile.get, E.eval, BinOp.eval, hs10_13]; rfl
  · refine rodataAt_of_words (fun k hk => ?_) (fun j hj => ?_)
    · rw [hmemX, hmemS2, hs9m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hmemJ, hmemU, hmemS,
        hs5m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hmemR, hmemQ]
      exact hs2w k hk
    · rw [getByte_of_memEq hmemX, getByte_of_memEq hmemS2]
      by_cases hj8 : j < 806
      · rw [hs9frame _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), getByte_of_memEq hmemJ,
          getByte_of_memEq hmemU, getByte_of_memEq hmemS, hs5out j (by omega), hl0,
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj8]
      · have h := hs9out (j - 806) (by omega)
        rw [show 0xfffe56 + (j - 806) = 0xfffb30 + j by omega, hlM] at h
        rw [h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
          List.getElem?_drop, show 1846 + (j - 806) = 1040 + j by omega]
  · intro a ha
    rw [hmemX, hmemS2, hs9m a (by omega), hmemJ, hmemU, hmemS, hs5m a (by omega), hmemR, hmemQ,
      hs2m a ha, hmemP]
  · have q1 : RegsPreserved [.x2, .x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30] s s1 :=
      hregP.mono (by decide)
    have q2 := rp_step q1 hregL (by decide)
    have q3 := rp_step q2 hregQ (by decide)
    have q4 := rp_step q3 hregR (by decide)
    have q5 := rp_step q4 hreg0 (by decide)
    have q6 := rp_step q5 hregS (by decide)
    have q7 := rp_step q6 hregU (by decide)
    have q8 : RegsPreserved [.x2, .x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30] s s8 :=
      fun r hr => by rw [hs8r, q7 r hr]
    have q9 := rp_step q8 hregM (by decide)
    have q10 := rp_step q9 hregS2 (by decide)
    exact rp_step q10 hregX (by decide)

/-- The entry `jal ra, rodec`, the decoder, and its tail `j callee` (`10538` steps): the state the
original entry call would reach from a machine holding the table, with `ra`, `sp = DATA_BASE`,
`RodataAt`, and memory below `DATA_BASE` unchanged. -/
theorem rd_call {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x1 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 140#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = 0xfffd50#64) (h5 : s.getReg .x5 = 0#64) (h28 : s.getReg .x28 = 0#64)
    (hleb : LebAt s) :
    ∃ t, Steps image s 10538 10538 t ∧ t.pc = R + 140#64 + signExtend21 offT ∧
      t.getReg .x1 = s.pc + 4#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff720 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15, .x28, .x29, .x30] s t := by
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 offC) with hs1
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_1 : s1.getReg .x1 = s.pc + 4#64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s2, h2, hs2pc, hs2sp, hro, hmem, hreg⟩ := rd_run hcode s1 hR
    (by rw [hs1r .x2 (by decide), hsp]) (by rw [hs1r .x5 (by decide), h5])
    (by rw [hs1r .x28 (by decide), h28]) (hleb.of_getMem_eq fun a _ => hs1m a)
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

theorem codeAt_SG_rodec : CodeAt signImage 0x31a0#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2152).take 35 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 35 (signImage.code.drop 2152)

/-- `j build_l3_heap` (`0x1700`). -/
theorem codeAt_SG_rodecTail : CodeAt signImage 0x322c#64 [0xcd4fe06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2187).take 1 = [0xcd4fe06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2187)

/-! ### The decoder in the verify image -/

theorem codeAt_VF_rodec : CodeAt verifyImage 0x26a8#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1450).take 35 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 35 (verifyImage.code.drop 1450)

/-- `j unpack_sig` (`0x1bfc`). -/
theorem codeAt_VF_rodecTail : CodeAt verifyImage 0x2734#64 [0xcc8ff06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1485).take 1 = [0xcc8ff06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1485)

end ShrincsGolfCandidate.M167_2832.Machine.Rodec
