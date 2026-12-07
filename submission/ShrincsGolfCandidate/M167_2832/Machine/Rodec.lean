import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.LayoutSign

/-!
# `M167_2832` Startup Packed-RODATA Unpacker Proof (`Rodec.lean`)

Proves `rodec_body_spec`, `rodec_vf_spec`, and `rodec_sg_spec` for the 43-instruction in-place
RODATA unpacker (`CODE_rodec_body`) plus 1-instruction tail jump appended to `verifyImage`
(`0x2918`, jumping to `0x1ccc`) and `signImage` (`0x3520`, jumping to `0x1828`).

`lebBytes` (731 B at `LEB_BASE = 0xfffd20`) encodes all 2,624 bytes of `rodataBytes` at
`DATA_BASE = 0xfff5c0`:
1. Bytes `[0..328)`: 2-op LZ + zero-skip stream for the 1,040 base bytes (`[0xfff5c0..0xfff9d0)`),
   using initially-zeroed memory below `LEB_BASE`.
2. Bytes `[328..731)`: 403 paired-increment bytes packing all three cumulative `u16` tables
   (`wt0` 403 entries in low 3 bits; `18` leading zero lag slots + `wtM` 213 entries + `wtL` 172
   entries in high 5 bits, with accumulator reset at `0xfffea0`), followed by 8 zero tail bytes at
   `0xfffff8..0x1000000`.

Every write stays in `[0xfff5c0, 0x1000000)` and strictly behind the unread input pointer `t0 - 1`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev LEB_BASE : Word := 0xfffd20#64
abbrev LEB_LO   : Nat  := 0xfffd20
abbrev LEB_SIZE : Nat  := 731

theorem LEB_BASE_toNat : LEB_BASE.toNat = LEB_LO := rfl
theorem lebBytes_length : lebBytes.length = 731 := by decide +kernel

/-- The 731-byte packed RODATA stream is intact at `LEB_BASE = 0xfffd20`, and the 1,040-byte base
    unpack target `[DATA_BASE, DATA_BASE + 1040)` is initially zeroed. -/
def LebAt (s : MachineState) : Prop :=
  (∀ i < 731, s.getByte (LEB_BASE + BitVec.ofNat 64 i) = lebBytes.getD i 0#8) ∧
  (∀ i < 1040, s.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8)

theorem leb_addr_toNat (i : Nat) (hi : i < 731) :
    (LEB_BASE + BitVec.ofNat 64 i).toNat = LEB_LO + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, LEB_BASE, LEB_LO]; omega

private theorem rodata_addr_toNat_full (i : Nat) (hi : i < 2624) :
    (DATA_BASE + BitVec.ofNat 64 i).toNat = RODATA_LO + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, DATA_BASE, RODATA_LO]; omega

theorem LebAt.of_initialMachine :
    LebAt (Riscv.initialMachine.writeBytesAsWords LEB_BASE lebBytes) := by
  have hlen := lebBytes_length
  constructor
  · intro i hi
    rw [getByte_writeBytesAsWords_eq Riscv.initialMachine LEB_BASE lebBytes
      (by rw [LEB_BASE_toNat]; decide) (by rw [LEB_BASE_toNat, hlen]; decide) i (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · intro i hi
    unfold MachineState.getByte
    rw [getMem_writeBytesAsWords_ne Riscv.initialMachine LEB_BASE lebBytes _ fun k hk heq => by
      rw [hlen] at hk
      have h1 := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, rodata_addr_toNat_full i (by omega), BitVec.toNat_add,
        LEB_BASE_toNat] at h1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
        Nat.mod_eq_of_lt (by unfold LEB_LO; omega : LEB_LO + 8 * k < 2 ^ 64)] at h1
      unfold RODATA_LO LEB_LO at h1; omega]
    simp [Riscv.initialMachine, MachineState.getMem, extractByte]

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, RODATA_LO ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  constructor
  · intro i hi
    rw [← h.1 i hi]; unfold MachineState.getByte; rw [heq]
    rw [alignToDword_toNat, leb_addr_toNat i hi]; unfold LEB_LO RODATA_LO; omega
  · intro i hi
    rw [← h.2 i hi]; unfold MachineState.getByte; rw [heq]
    rw [alignToDword_toNat, rodata_addr_toNat_full i (by omega)]; unfold RODATA_LO; omega

theorem LebAt.setReg {s : MachineState} (h : LebAt s) (r : Reg) (v : Word) :
    LebAt (s.setReg r v) := h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

theorem LebAt.setPC {s : MachineState} (h : LebAt s) (p : Word) :
    LebAt (s.setPC p) := h.of_getMem_eq fun _ _ => MachineState.getMem_setPC

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ RODATA_LO) :
    LebAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by unfold RODATA_LO at hb; omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by unfold RODATA_LO at hb; omega)] at h1; omega

/-! ### Single-Instruction Memory Step Lemmas & Byte-Level Effects -/

private theorem pc_setPC (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
private theorem getReg_setMem (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := rfl
private theorem getReg_setByte (s : MachineState) (a : Word) (b : BitVec 8) (r : Reg) :
    (s.setByte a b).getReg r = s.getReg r := rfl
private theorem getReg_setHalfword (s : MachineState) (a : Word) (h : BitVec 16) (r : Reg) :
    (s.setHalfword a h).getReg r = s.getReg r := rfl
private theorem getReg_zero (s : MachineState) : s.getReg .x0 = 0#64 := rfl

private theorem Steps.of_jal_zero {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) =
      some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

private theorem Steps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem Steps.of_sh {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SH rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true) :
    Steps image s 1 1
      ((s.setHalfword (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 16)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SH rs1 rs2 off)) =
      some ((s.setHalfword (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 16)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem Steps.of_sd {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SD rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    Steps image s 1 1
      ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SD rs1 rs2 off)) =
      some ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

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

private theorem getByte_setMem_aligned (s : MachineState) (a v : Word)
    (_ha8 : a.toNat % 8 = 0) (b : Word) :
    (s.setMem a v).getByte b =
      if alignToDword b = a then extractByte v (byteOffset b) else s.getByte b := by
  unfold MachineState.getByte
  by_cases hwa : alignToDword b = a
  · rw [if_pos hwa, hwa, MachineState.getMem_setMem_eq]
  · rw [if_neg hwa, MachineState.getMem_setMem_ne hwa]

private theorem truncate8_zeroExtend64 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 64 by omega]

/-! ### Linear-Time Kernel Certificates for Stage 1 (LZ) and Stage 2 (3-Table Paired Inc) -/

private theorem getD_of_drop_cons {xs ys : List Byte} {idx : Nat} {x : Byte}
    (h : xs.drop idx = x :: ys) :
    xs.getD idx 0#8 = x ∧ xs.drop (idx + 1) = ys := by
  have h1 : xs.getD idx 0#8 = (xs.drop idx).getD 0 0#8 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have h2 : xs.drop (idx + 1) = (xs.drop idx).drop 1 := by
    rw [List.drop_drop, Nat.add_comm]
  rw [h] at h1 h2
  exact ⟨h1, h2⟩

def checkEqList : List Byte → List Byte → Nat → Option (List Byte × List Byte)
  | s, d, 0 => some (s, d)
  | a :: s', b :: d', n + 1 => if a == b then checkEqList s' d' n else none
  | _, _, _ + 1 => none

private theorem checkEqList_sound {srcList dstList sRest dRest : List Byte}
    {src dst len : Nat} {sEnd dEnd : List Byte}
    (hs : srcList.drop src = sRest) (hd : dstList.drop dst = dRest)
    (h : checkEqList sRest dRest len = some (sEnd, dEnd)) :
    srcList.drop (src + len) = sEnd ∧ dstList.drop (dst + len) = dEnd ∧
    (∀ i < len, srcList.getD (src + i) 0#8 = dstList.getD (dst + i) 0#8) := by
  induction len generalizing src dst sRest dRest with
  | zero =>
    unfold checkEqList at h; cases h
    exact ⟨by simpa using hs, by simpa using hd, fun _ hi => by omega⟩
  | succ len' ih =>
    cases sRest with
    | nil => unfold checkEqList at h; cases h
    | cons a s' =>
      cases dRest with
      | nil => unfold checkEqList at h; cases h
      | cons b d' =>
        unfold checkEqList at h
        by_cases hab : (a == b) = true
        · rw [hab, if_pos rfl] at h
          have hab' : a = b := beq_iff_eq.mp hab
          obtain ⟨hs0, hs1⟩ := getD_of_drop_cons hs
          obtain ⟨hd0, hd1⟩ := getD_of_drop_cons hd
          obtain ⟨hse, hde, hall⟩ := ih hs1 hd1 h
          refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using hse,
            by simpa [Nat.add_assoc, Nat.add_comm 1] using hde, fun i hi => ?_⟩
          cases i with
          | zero => rw [Nat.add_zero, Nat.add_zero, hs0, hd0]; exact hab'
          | succ i' => simpa [Nat.add_assoc, Nat.add_comm 1] using hall i' (by omega)
        · simp [hab] at h

def checkZeroList : List Byte → Nat → Option (List Byte)
  | d, 0 => some d
  | b :: d', n + 1 => if b == 0#8 then checkZeroList d' n else none
  | [], _ + 1 => none

private theorem checkZeroList_sound {dstList dRest dEnd : List Byte} {dst z : Nat}
    (hd : dstList.drop dst = dRest) (h : checkZeroList dRest z = some dEnd) :
    dstList.drop (dst + z) = dEnd ∧ (∀ i < z, dstList.getD (dst + i) 0#8 = 0#8) := by
  induction z generalizing dst dRest with
  | zero =>
    unfold checkZeroList at h; cases h
    exact ⟨by simpa using hd, fun _ hi => by omega⟩
  | succ z' ih =>
    cases dRest with
    | nil => unfold checkZeroList at h; cases h
    | cons b d' =>
      unfold checkZeroList at h
      by_cases hb : (b == 0#8) = true
      · rw [hb, if_pos rfl] at h
        have hb' : b = 0#8 := beq_iff_eq.mp hb
        obtain ⟨hd0, hd1⟩ := getD_of_drop_cons hd
        obtain ⟨hde, hall⟩ := ih hd1 h
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using hde, fun i hi => ?_⟩
        cases i with
        | zero => rw [Nat.add_zero, hd0]; exact hb'
        | succ i' => simpa [Nat.add_assoc, Nat.add_comm 1] using hall i' (by omega)
      · simp [hb] at h

def checkStage1 (pos dst : Nat) (lebRest roRest : List Byte) : Nat → Option Nat
  | 0 => if dst == 1040 && pos == 328 then some 0 else none
  | fuel + 1 =>
    if dst == 1040 then if pos == 328 then some 0 else none
    else if pos < 328 && dst < 1040 then
      match lebRest with
      | [] => none
      | b :: leb1 =>
        if b.toNat ≥ 128 then
          match leb1 with
          | [] => none
          | db :: leb2 =>
            let d := db.toNat
            let len := b.toNat - 126
            if pos + 2 ≤ 328 && 1 ≤ len && d + 1 ≤ dst && dst + len ≤ 1040 then
              match checkEqList (rodataBytes.drop (dst - (d + 1))) roRest len with
              | some (_, roNext) =>
                match checkStage1 (pos + 2) (dst + len) leb2 roNext fuel with
                | some st => some (11 + 5 * len + st)
                | none => none
              | none => none
            else none
        else
          let len := b.toNat / 8
          let z := b.toNat % 8
          if 1 ≤ len && pos + 1 + len ≤ 328 && dst + len + z ≤ 1040 then
            match checkEqList leb1 roRest len with
            | some (lebNext, roMid) =>
              match checkZeroList roMid z with
              | some roNext =>
                match checkStage1 (pos + 1 + len) (dst + len + z) lebNext roNext fuel with
                | some st => some (9 + 5 * len + st)
                | none => none
              | none => none
            | none => none
          else none
    else none

private theorem stage1_cert : checkStage1 0 0 lebBytes rodataBytes 100 = some 4793 := by decide +kernel

def checkStage2List (k c0 cML : Nat) (incRest ro0 roML : List Byte) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    match incRest, ro0 with
    | b :: inc', r0a :: r0b :: ro0' =>
      let bv := b.toNat
      let c0' := c0 + bv % 8
      let cML' := (if k = 231 then 0 else cML) + bv / 8
      let ok0 := (BitVec.ofNat 8 (c0' % 256) == r0a) &&
                 (BitVec.ofNat 8 ((c0' / 256) % 256) == r0b)
      if k < 18 then
        ok0 && checkStage2List (k + 1) c0' cML' inc' ro0' roML rem
      else
        match roML with
        | rMa :: rMb :: roML' =>
          let okML := (BitVec.ofNat 8 (cML' % 256) == rMa) &&
                      (BitVec.ofNat 8 ((cML' / 256) % 256) == rMb)
          ok0 && okML && checkStage2List (k + 1) c0' cML' inc' ro0' roML' rem
        | _ => false
    | _, _ => false

private theorem stage2_cert :
    checkStage2List 0 0 0 (lebBytes.drop 328) (rodataBytes.drop 1040) (rodataBytes.drop 1846) 403 = true := by
  decide +kernel

private theorem rodata_tail8_zero :
    rodataBytes.drop 2616 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
  decide +kernel

private theorem rodata_tail8_getD (j : Nat) (hj : j < 8) :
    rodataBytes.getD (2616 + j) 0#8 = 0#8 := by
  have h1 : rodataBytes.getD (2616 + j) 0#8 = (rodataBytes.drop 2616).getD j 0#8 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [h1, rodata_tail8_zero]
  interval_cases j <;> rfl

private theorem trunc16_lo8 (n : Nat) :
    ((BitVec.ofNat 64 n).truncate 16).truncate 8 = BitVec.ofNat 8 (n % 256) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd]

private theorem trunc16_hi8 (n : Nat) :
    (((BitVec.ofNat 64 n).truncate 16) >>> 8).truncate 8 = BitVec.ofNat 8 ((n / 256) % 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have h1 : n % 2 ^ 64 % 2 ^ 16 = n % 2 ^ 16 := Nat.mod_mod_of_dvd _ (by decide)
  rw [h1]; omega

/-! ### Pure-ALU Basic Blocks (`CODE_rodec_body`, 43 insns) -/

private def rdSetup1   : List (BitVec 32) := (CODE_rodec_body.drop 0).take 4
private def rdTokBr    : List (BitVec 32) := (CODE_rodec_body.drop 5).take 1
private def rdCopyPrep : List (BitVec 32) := (CODE_rodec_body.drop 7).take 4
private def rdLitPrep  : List (BitVec 32) := (CODE_rodec_body.drop 12).take 4
private def rdCpStart  : List (BitVec 32) := (CODE_rodec_body.drop 16).take 1
private def rdCpNext   : List (BitVec 32) := (CODE_rodec_body.drop 19).take 3
private def rdTokNext  : List (BitVec 32) := (CODE_rodec_body.drop 22).take 2
private def rdSetup2   : List (BitVec 32) := (CODE_rodec_body.drop 24).take 5
private def rdIncChk   : List (BitVec 32) := (CODE_rodec_body.drop 29).take 1
private def rdIncRst   : List (BitVec 32) := (CODE_rodec_body.drop 30).take 1
private def rdIncAlu   : List (BitVec 32) := (CODE_rodec_body.drop 32).take 5
private def rdIncNext  : List (BitVec 32) := (CODE_rodec_body.drop 39).take 2
private def rdEnd      : List (BitVec 32) := (CODE_rodec_body.drop 42).take 1

shrincs_block rdSetup1Sym   := symRun {} rdSetup1   0x1000#64 8
shrincs_block rdTokBrSym    := symRun {} rdTokBr    0x1000#64 4
shrincs_block rdCopyPrepSym := symRun {} rdCopyPrep 0x1000#64 8
shrincs_block rdLitPrepSym  := symRun {} rdLitPrep  0x1000#64 8
shrincs_block rdCpStartSym  := symRun {} rdCpStart  0x1000#64 4
shrincs_block rdCpNextSym   := symRun {} rdCpNext   0x1000#64 6
shrincs_block rdTokNextSym  := symRun {} rdTokNext  0x1000#64 4
shrincs_block rdSetup2Sym   := symRun {} rdSetup2   0x1000#64 8
shrincs_block rdIncChkSym   := symRun {} rdIncChk   0x1000#64 4
shrincs_block rdIncRstSym   := symRun {} rdIncRst   0x1000#64 4
shrincs_block rdIncAluSym   := symRun {} rdIncAlu   0x1000#64 8
shrincs_block rdIncNextSym  := symRun {} rdIncNext  0x1000#64 4
shrincs_block rdEndSym      := symRun {} rdEnd      0x1000#64 4

private theorem rdIndepSetup1   : allPcIndep rdSetup1   = true := rfl
private theorem rdIndepTokBr    : allPcIndep rdTokBr    = true := rfl
private theorem rdIndepCopyPrep : allPcIndep rdCopyPrep = true := rfl
private theorem rdIndepLitPrep  : allPcIndep rdLitPrep  = true := rfl
private theorem rdIndepCpStart  : allPcIndep rdCpStart  = true := rfl
private theorem rdIndepCpNext   : allPcIndep rdCpNext   = true := rfl
private theorem rdIndepTokNext  : allPcIndep rdTokNext  = true := rfl
private theorem rdIndepSetup2   : allPcIndep rdSetup2   = true := rfl
private theorem rdIndepIncChk   : allPcIndep rdIncChk   = true := rfl
private theorem rdIndepIncRst   : allPcIndep rdIncRst   = true := rfl
private theorem rdIndepIncAlu   : allPcIndep rdIncAlu   = true := rfl
private theorem rdIndepIncNext  : allPcIndep rdIncNext  = true := rfl
private theorem rdIndepEnd      : allPcIndep rdEnd      = true := rfl

private theorem rdMemSetup1   : rdSetup1Sym.res.st.mem   = [] := rfl
private theorem rdMemTokBr    : rdTokBrSym.res.st.mem    = [] := rfl
private theorem rdMemCopyPrep : rdCopyPrepSym.res.st.mem = [] := rfl
private theorem rdMemLitPrep  : rdLitPrepSym.res.st.mem  = [] := rfl
private theorem rdMemCpStart  : rdCpStartSym.res.st.mem  = [] := rfl
private theorem rdMemCpNext   : rdCpNextSym.res.st.mem   = [] := rfl
private theorem rdMemTokNext  : rdTokNextSym.res.st.mem  = [] := rfl
private theorem rdMemSetup2   : rdSetup2Sym.res.st.mem   = [] := rfl
private theorem rdMemIncChk   : rdIncChkSym.res.st.mem   = [] := rfl
private theorem rdMemIncRst   : rdIncRstSym.res.st.mem   = [] := rfl
private theorem rdMemIncAlu   : rdIncAluSym.res.st.mem   = [] := rfl
private theorem rdMemIncNext  : rdIncNextSym.res.st.mem  = [] := rfl
private theorem rdMemEnd      : rdEndSym.res.st.mem      = [] := rfl

/-! ### BitVec & Address Helpers -/

private theorem signExtend8_slt_iff (b : BitVec 8) :
    (b.signExtend 64).slt 0#64 = true ↔ 128 ≤ b.toNat := by
  revert b; decide

private theorem signExtend8_nonneg_eq (b : BitVec 8) (h : ¬((b.signExtend 64).slt 0#64 = true)) :
    b.signExtend 64 = BitVec.ofNat 64 b.toNat := by
  revert b h; decide

private theorem signExtend8_neg_add130 (b : BitVec 8) (h : (b.signExtend 64).slt 0#64 = true) :
    b.signExtend 64 + 130#64 = BitVec.ofNat 64 (b.toNat - 126) := by
  revert b h; decide

private theorem data_addr_inj {i j : Nat} (hi : i < 2624) (hj : j < 2624) :
    DATA_BASE + BitVec.ofNat 64 i = DATA_BASE + BitVec.ofNat 64 j ↔ i = j := by
  constructor
  · intro heq
    have := congrArg BitVec.toNat heq
    rw [rodata_addr_toNat_full i hi, rodata_addr_toNat_full j hj] at this; omega
  · rintro rfl; rfl

private theorem RegsPreserved.mono {xs ys : List Reg} {s t : MachineState}
    (h : RegsPreserved xs s t) (hsub : ∀ r ∈ xs, r ∈ ys) : RegsPreserved ys s t :=
  fun r hr => h r (fun hx => hr (hsub r hx))

private theorem data_ne_leb (i j : Nat) (hi : i < 1040) (hj : j < 731) :
    LEB_BASE + BitVec.ofNat 64 j ≠ DATA_BASE + BitVec.ofNat 64 i := by
  intro heq
  have := congrArg BitVec.toNat heq
  rw [leb_addr_toNat j hj, rodata_addr_toNat_full i (by omega)] at this
  unfold LEB_LO RODATA_LO at this; omega

/-! ### Stage 1 Inner Copy Loop (`[17..21]`) -/

private theorem rodec_cp_loop {image : Image} {base : Word}
    (hc : CodeAt image base CODE_rodec_body) (isLit : Bool) :
    ∀ (rem src dst endDst : Nat),
      dst + rem = endDst → 0 < rem → endDst ≤ 1040 →
      (if isLit then src + rem ≤ 328 else src < dst) →
      (∀ i < rem, (if isLit then lebBytes.getD (src + i) 0#8 else rodataBytes.getD (src + i) 0#8) =
        rodataBytes.getD (dst + i) 0#8) →
      ∀ (s : MachineState),
        s.pc = base + BitVec.ofNat 64 (4 * 17) →
        s.getReg .x6 = DATA_BASE + BitVec.ofNat 64 dst →
        s.getReg .x29 = DATA_BASE + BitVec.ofNat 64 endDst →
        s.getReg .x30 = (if isLit then LEB_BASE else DATA_BASE) + BitVec.ofNat 64 (src + 1) →
        (∀ i < dst, s.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8) →
        (∀ i, dst ≤ i → i < 1040 → s.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8) →
        (∀ i < 731, s.getByte (LEB_BASE + BitVec.ofNat 64 i) = lebBytes.getD i 0#8) →
        ∃ t : MachineState,
          Steps image s (5 * rem) (5 * rem) t ∧
          t.pc = base + BitVec.ofNat 64 (4 * 22) ∧
          t.getReg .x6 = DATA_BASE + BitVec.ofNat 64 endDst ∧
          RegsPreserved [.x6, .x30, .x31] s t ∧
          MemEqOutside [(RODATA_LO, RODATA_LO + 1040)] s t ∧
          (∀ i < endDst, t.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8) ∧
          (∀ i, endDst ≤ i → i < 1040 → t.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8) ∧
          (∀ i < 731, t.getByte (LEB_BASE + BitVec.ofNat 64 i) = lebBytes.getD i 0#8) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hpos; omega
  | succ rem' ih =>
    intro src dst endDst hsum _ hend hsrc hchk s hpc ht1 ht4 ht5 hdone hzero hleb
    have hbyteEq : (if isLit then lebBytes.getD src 0#8 else rodataBytes.getD src 0#8) =
        rodataBytes.getD dst 0#8 := by simpa using hchk 0 (Nat.succ_pos rem')
    have hchk' : ∀ i < rem', (if isLit then lebBytes.getD (src + 1 + i) 0#8 else rodataBytes.getD (src + 1 + i) 0#8) =
        rodataBytes.getD (dst + 1 + i) 0#8 := fun i hi => by
      simpa [Nat.add_assoc, Nat.add_comm 1] using hchk (i + 1) (by omega)
    -- [17] `lbu t6, -1(t5)`
    have hsrc_addr : s.getReg .x30 + signExtend12 0xfff#12 =
        (if isLit then LEB_BASE else DATA_BASE) + BitVec.ofNat 64 src := by
      rw [ht5, BitVec.add_assoc]
      apply congrArg ((if isLit then LEB_BASE else DATA_BASE) + ·)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show (signExtend12 0xfff#12).toNat = 2 ^ 64 - 1 from rfl,
        bv_ofNat_toNat_of_lt (by cases isLit <;> simp at hsrc <;> omega),
        bv_ofNat_toNat_of_lt (by cases isLit <;> simp at hsrc <;> omega)]
      cases isLit <;> simp at hsrc <;> omega
    have hsrc_val : accessValid (s.getReg .x30 + signExtend12 0xfff#12) 1 = true := by
      rw [hsrc_addr]
      cases isLit
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsrc ⊢
        exact accessValid_of_nat _ 1 (by rw [rodata_addr_toNat_full src (by omega)]; unfold RODATA_LO MEMORY_BYTES; omega) (by omega)
      · simp only [↓reduceIte] at hsrc ⊢
        exact accessValid_of_nat _ 1 (by rw [leb_addr_toNat src (by omega)]; unfold LEB_LO MEMORY_BYTES; omega) (by omega)
    have hsrc_byte : s.getByte (s.getReg .x30 + signExtend12 0xfff#12) = rodataBytes.getD dst 0#8 := by
      rw [hsrc_addr]
      cases isLit
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsrc hbyteEq ⊢
        rw [hdone src hsrc, hbyteEq]
      · simp only [↓reduceIte] at hsrc hbyteEq ⊢
        rw [hleb src (by omega), hbyteEq]
    have hf17 : fetch image s = some (.base (.LBU .x31 .x30 0xfff#12)) := by
      rw [CodeAt.fetch_at hc 17 0xffff4f83#32 rfl s hpc]; rfl
    have hst17 := Steps.of_lbu hf17 hsrc_val
    set s1 := (s.setReg .x31 ((s.getByte (s.getReg .x30 + signExtend12 0xfff#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 18) := by
      rw [hs1, pc_setPC, hpc, BitVec.add_assoc]; congr 1
    have hs1r : RegsPreserved [.x31] s s1 := fun r hr => by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
    have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
      rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hs1_31 : s1.getReg .x31 = (rodataBytes.getD dst 0#8).zeroExtend 64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hsrc_byte]
    -- [18] `sb t6, 0(t1)`
    have hdst_addr : s1.getReg .x6 + signExtend12 0#12 = DATA_BASE + BitVec.ofNat 64 dst := by
      rw [hs1r .x6 (by decide), ht1, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hdst_val : accessValid (s1.getReg .x6 + signExtend12 0#12) 1 = true := by
      rw [hdst_addr]
      exact accessValid_of_nat _ 1 (by rw [rodata_addr_toNat_full dst (by omega)]; unfold RODATA_LO MEMORY_BYTES; omega) (by omega)
    have hf18 : fetch image s1 = some (.base (.SB .x6 .x31 0#12)) := by
      rw [CodeAt.fetch_at hc 18 0x01f30023#32 rfl s1 hs1pc]; rfl
    have hst18 := Steps.of_sb hf18 hdst_val
    set s2 := (s1.setByte (s1.getReg .x6 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC (s1.pc + 4#64) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 19) := by
      rw [hs2, pc_setPC, hs1pc, BitVec.add_assoc]; congr 1
    have hs2r : ∀ r, s2.getReg r = s1.getReg r := fun r => by
      rw [hs2, MachineState.getReg_setPC, getReg_setByte]
    have hs2_byte : ∀ a, s2.getByte a =
        if a = DATA_BASE + BitVec.ofNat 64 dst then rodataBytes.getD dst 0#8 else s.getByte a := fun a => by
      have hsb : s2.getByte a = (s1.setByte (DATA_BASE + BitVec.ofNat 64 dst) (rodataBytes.getD dst 0#8)).getByte a := by
        unfold MachineState.getByte
        rw [hs2, MachineState.getMem_setPC, hdst_addr, hs1_31, truncate8_zeroExtend64]
      rw [hsb]
      by_cases ha : a = DATA_BASE + BitVec.ofNat 64 dst
      · rw [if_pos ha, ha, getByte_setByte_eq]
      · rw [if_neg ha, getByte_setByte_ne _ _ _ _ ha]; unfold MachineState.getByte; rw [hs1m]
    have hs2m_out : MemEqOutside [(RODATA_LO, RODATA_LO + 1040)] s s2 := fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hs2, MachineState.getMem_setPC, hdst_addr, getMem_setByte_ne _ _ _ _ (by
        intro heq; have := congrArg BitVec.toNat heq
        rw [alignToDword_toNat, rodata_addr_toNat_full dst (by omega)] at this
        unfold RODATA_LO at h0 this; omega), hs1m]
    -- [19..21] `addi t5, t5, 1; addi t1, t1, 1; bne t1, t4, [17]`
    have hsub19 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) rdCpNext := by
      simpa [rdCpNext] using CodeAt.sub hc 19 3 (by decide)
    have hst19 := symRun_reloc rdCpNextSym rdIndepCpNext hsub19 s2 hs2pc
      (by simp [Result.obligs, rdCpNextSym.res, Oblig.all])
    set s3 := rdCpNextSym.res.st.toState s2
      (rdCpNextSym.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 19)) - 0x1000#64)) with hs3
    have hs3r : RegsPreserved [.x6, .x30] s2 s3 := SymState.regsPreserved (by decide) s2 _
    have hs3m : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemCpNext s2 _
    have hpr03 : RegsPreserved [.x6, .x30, .x31] s s3 := fun r hr =>
      (hs3r.mono (by decide) r hr).trans ((hs2r r).trans (hs1r.mono (by decide) r hr))
    have hm03 : MemEqOutside [(RODATA_LO, RODATA_LO + 1040)] s s3 := fun a ha =>
      (hs3m a).trans (hs2m_out a ha)
    have hs3_6 : s3.getReg .x6 = DATA_BASE + BitVec.ofNat 64 (dst + 1) := by
      simp only [hs3, SymState.toState_getReg, rdCpNextSym.res, RegFile.get, E.eval, BinOp.eval,
        hs2r, hs1r .x6 (by decide), ht1, BitVec.add_assoc]
      exact congrArg (DATA_BASE + ·) (bv_ofNat_add dst 1)
    have hs3_30 : s3.getReg .x30 = (if isLit then LEB_BASE else DATA_BASE) + BitVec.ofNat 64 (src + 1 + 1) := by
      simp only [hs3, SymState.toState_getReg, rdCpNextSym.res, RegFile.get, E.eval, BinOp.eval,
        hs2r, hs1r .x30 (by decide), ht5, BitVec.add_assoc]
      exact congrArg ((if isLit then LEB_BASE else DATA_BASE) + ·) (bv_ofNat_add (src + 1) 1)
    have hs3_done : ∀ i < dst + 1, s3.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8 := by
      intro i hi
      have hgb : s3.getByte (DATA_BASE + BitVec.ofNat 64 i) = s2.getByte (DATA_BASE + BitVec.ofNat 64 i) := by
        unfold MachineState.getByte; rw [hs3m]
      rw [hgb, hs2_byte]
      by_cases he : i = dst
      · subst he; rw [if_pos rfl]
      · rw [if_neg (mt (data_addr_inj (by omega) (by omega)).mp he)]; exact hdone i (by omega)
    have hs3_zero : ∀ i, dst + 1 ≤ i → i < 1040 → s3.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8 := by
      intro i hi1 hi2
      have hgb : s3.getByte (DATA_BASE + BitVec.ofNat 64 i) = s2.getByte (DATA_BASE + BitVec.ofNat 64 i) := by
        unfold MachineState.getByte; rw [hs3m]
      rw [hgb, hs2_byte, if_neg (mt (data_addr_inj (by omega) (by omega)).mp (by omega))]
      exact hzero i (by omega) hi2
    have hs3_leb : ∀ i < 731, s3.getByte (LEB_BASE + BitVec.ofNat 64 i) = lebBytes.getD i 0#8 := by
      intro i hi
      have hgb : s3.getByte (LEB_BASE + BitVec.ofNat 64 i) = s2.getByte (LEB_BASE + BitVec.ofNat 64 i) := by
        unfold MachineState.getByte; rw [hs3m]
      rw [hgb, hs2_byte, if_neg (data_ne_leb dst i (by omega) hi)]; exact hleb i hi
    have hstep5 : Steps image s 5 5 s3 :=
      Steps.of_eq ((hst17.trans hst18).trans hst19) rfl rfl
    have hne_cmp : (DATA_BASE + BitVec.ofNat 64 dst + 1#64 != DATA_BASE + BitVec.ofNat 64 endDst) =
        decide (dst + 1 ≠ endDst) := by
      have hadd : DATA_BASE + BitVec.ofNat 64 dst + 1#64 = DATA_BASE + BitVec.ofNat 64 (dst + 1) := by
        rw [BitVec.add_assoc]; exact congrArg (DATA_BASE + ·) (bv_ofNat_add dst 1)
      rw [hadd]
      by_cases h : dst + 1 = endDst
      · subst h; simp
      · have hinj := data_addr_inj (i := dst + 1) (j := endDst) (by omega) (by omega)
        simp only [bne_iff_ne, ne_eq, hinj, h, not_false_eq_true, decide_true]
    cases rem' with
    | zero =>
      have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 22) := by
        simp only [hs3, SymState.toState_pc, rdCpNextSym.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2r, hs1r .x6 (by decide), hs1r .x29 (by decide), ht1, ht4, hne_cmp,
          decide_eq_true_eq, show ¬(dst + 1 ≠ endDst) by omega, ↓reduceIte]
        exact bv_reloc_off base _ _ _ (by decide)
      refine ⟨s3, hstep5, hs3pc, by rw [hs3_6, show dst + 1 = endDst by omega],
        hpr03, hm03,
        by simpa only [show dst + 1 = endDst by omega] using hs3_done,
        by simpa only [show dst + 1 = endDst by omega] using hs3_zero, hs3_leb⟩
    | succ rem'' =>
      have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 17) := by
        simp only [hs3, SymState.toState_pc, rdCpNextSym.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2r, hs1r .x6 (by decide), hs1r .x29 (by decide), ht1, ht4, hne_cmp, decide_eq_true_eq]
        rw [if_pos (by omega : dst + 1 ≠ endDst)]
        exact bv_reloc_off base _ _ _ (by decide)
      obtain ⟨t, hstR, htpc, ht6, htpr, htm, htdone, htzero, htleb⟩ :=
        ih (src + 1) (dst + 1) endDst (by omega) (Nat.succ_pos rem'') hend
          (by cases isLit <;> simp at hsrc ⊢ <;> omega) hchk' s3 hs3pc
          hs3_6 ((hpr03 .x29 (by decide)).trans ht4) hs3_30 hs3_done hs3_zero hs3_leb
      refine ⟨t, Steps.of_eq (hstep5.trans hstR) (by omega) (by omega), htpc, ht6,
        fun r hr => (htpr r hr).trans (hpr03 r hr),
        fun a ha => (htm a ha).trans (hm03 a ha),
        htdone, htzero, htleb⟩

/-! ### Stage 1 Outer LZ + Zero-Skip Loop (`[4..23]`) -/

private theorem rodec_lz_loop {image : Image} {base : Word}
    (hc : CodeAt image base CODE_rodec_body) :
    ∀ (fuel pos dst st : Nat) (lebRest roRest : List Byte),
      dst < 1040 → pos ≤ 328 →
      lebBytes.drop pos = lebRest → rodataBytes.drop dst = roRest →
      checkStage1 pos dst lebRest roRest fuel = some st →
      ∀ (s : MachineState),
        s.pc = base + BitVec.ofNat 64 (4 * 4) →
        s.getReg .x5 = LEB_BASE + BitVec.ofNat 64 (pos + 1) →
        s.getReg .x6 = DATA_BASE + BitVec.ofNat 64 dst →
        s.getReg .x13 = DATA_BASE + BitVec.ofNat 64 1040 →
        (∀ i < dst, s.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8) →
        (∀ i, dst ≤ i → i < 1040 → s.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8) →
        (∀ i < 731, s.getByte (LEB_BASE + BitVec.ofNat 64 i) = lebBytes.getD i 0#8) →
        ∃ t : MachineState,
          Steps image s st st t ∧
          t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
          t.getReg .x5 = LEB_BASE + BitVec.ofNat 64 (328 + 1) ∧
          t.getReg .x6 = DATA_BASE + BitVec.ofNat 64 1040 ∧
          RegsPreserved [.x5, .x6, .x28, .x29, .x30, .x31] s t ∧
          MemEqOutside [(RODATA_LO, RODATA_LO + 1040)] s t ∧
          (∀ i < 1040, t.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8) ∧
          (∀ i < 731, t.getByte (LEB_BASE + BitVec.ofNat 64 i) = lebBytes.getD i 0#8) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos dst st lebRest roRest hdst _ _ _ hchk
    unfold checkStage1 at hchk
    simp only [show (dst == 1040) = false by simp; omega, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hchk
  | succ fuel' ih =>
    intro pos dst st lebRest roRest hdst hpos hlebDrop hroDrop hchk s hpc ht0 ht1 ha3 hdone hzero hleb
    unfold checkStage1 at hchk
    simp only [show (dst == 1040) = false by simp; omega, Bool.false_eq_true, ↓reduceIte] at hchk
    have hpos_lt : pos < 328 := by
      by_contra hge
      simp only [show (decide (pos < 328) && decide (dst < 1040)) = false by
        simp [show ¬(pos < 328) by omega], Bool.false_eq_true, ↓reduceIte] at hchk
      cases hchk
    simp only [show (decide (pos < 328) && decide (dst < 1040)) = true by
      simp [hpos_lt, hdst], ↓reduceIte] at hchk
    cases lebRest with
    | nil => cases hchk
    | cons b leb1 =>
      obtain ⟨hb_getD, hleb1Drop⟩ := getD_of_drop_cons hlebDrop
      -- [4] `lb t3, -1(t0)`
      have haddr4 : s.getReg .x5 + signExtend12 0xfff#12 = LEB_BASE + BitVec.ofNat 64 pos := by
        rw [ht0, BitVec.add_assoc]
        apply congrArg (LEB_BASE + ·)
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, show (signExtend12 0xfff#12).toNat = 2 ^ 64 - 1 from rfl,
          bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
      have hv4 : accessValid (s.getReg .x5 + signExtend12 0xfff#12) 1 = true := by
        rw [haddr4]
        exact accessValid_of_nat _ 1 (by rw [leb_addr_toNat pos (by omega)]; unfold LEB_LO MEMORY_BYTES; omega) (by omega)
      have hf4 : fetch image s = some (.base (.LB .x28 .x5 0xfff#12)) := by
        rw [CodeAt.fetch_at hc 4 0xfff28e03#32 rfl s hpc]; rfl
      have hst4 := Steps.of_lb hf4 hv4
      set s1 := (s.setReg .x28 ((s.getByte (s.getReg .x5 + signExtend12 0xfff#12)).signExtend 64)).setPC (s.pc + 4#64) with hs1
      have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
        rw [hs1, pc_setPC, hpc, BitVec.add_assoc]; congr 1
      have hs1r : RegsPreserved [.x28] s s1 := fun r hr => by
        rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
      have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
        rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hs1_28 : s1.getReg .x28 = b.signExtend 64 := by
        rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr4, hleb pos (by omega), hb_getD]
      -- [5] `bge t3, zero, [12]`
      have hsub5 : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) rdTokBr := by
        simpa [rdTokBr] using CodeAt.sub hc 5 1 (by decide)
      have hst5 := symRun_reloc rdTokBrSym rdIndepTokBr hsub5 s1 hs1pc
        (by simp [Result.obligs, rdTokBrSym.res, Oblig.all])
      set s2 := rdTokBrSym.res.st.toState s1
        (rdTokBrSym.res.pc.eval s1 + ((base + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hs2
      have hs2r : ∀ r, s2.getReg r = s1.getReg r := fun r => by
        rw [hs2, SymState.toState_getReg]; cases r <;> rfl
      have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil rdMemTokBr s1 _ a).trans (hs1m a)
      -- Split on copy (`b.toNat ≥ 128`) vs litZ (`b.toNat < 128`), unifying into `[16..23]`
      have hbranch : ∃ (isLit : Bool) (src len z pos' prepSteps : Nat) (lebNext roNext : List Byte) (sMid : MachineState),
          Steps image s2 prepSteps prepSteps sMid ∧
          sMid.pc = base + BitVec.ofNat 64 (4 * 16) ∧
          1 ≤ len ∧ dst + len + z ≤ 1040 ∧ pos' ≤ 328 ∧
          (if isLit then src + len ≤ 328 else src < dst) ∧
          (∀ i < len, (if isLit then lebBytes.getD (src + i) 0#8 else rodataBytes.getD (src + i) 0#8) =
            rodataBytes.getD (dst + i) 0#8) ∧
          (∀ i < z, rodataBytes.getD (dst + len + i) 0#8 = 0#8) ∧
          lebBytes.drop pos' = lebNext ∧ rodataBytes.drop (dst + len + z) = roNext ∧
          (∃ stRem, checkStage1 pos' (dst + len + z) lebNext roNext fuel' = some stRem ∧
            st = 2 + prepSteps + 1 + 5 * len + 2 + stRem) ∧
          sMid.getReg .x5 = LEB_BASE + BitVec.ofNat 64 (pos' + 1) ∧
          sMid.getReg .x6 = DATA_BASE + BitVec.ofNat 64 dst ∧
          sMid.getReg .x28 = BitVec.ofNat 64 z ∧
          sMid.getReg .x29 = BitVec.ofNat 64 len ∧
          sMid.getReg .x30 = (if isLit then LEB_BASE else DATA_BASE) + BitVec.ofNat 64 (src + 1) ∧
          RegsPreserved [.x5, .x28, .x29, .x30] s2 sMid ∧
          (∀ a, sMid.getMem a = s2.getMem a) := by
        by_cases hge128 : b.toNat ≥ 128
        · -- Copy branch `[6..11]`
          have hneg : (b.signExtend 64).slt 0#64 = true := (signExtend8_slt_iff b).mpr hge128
          simp only [hge128, ↓reduceIte] at hchk
          cases leb1 with
          | nil => cases hchk
          | cons db leb2 =>
            dsimp only at hchk
            obtain ⟨hdb_getD, hleb2Drop⟩ := getD_of_drop_cons hleb1Drop
            set d := db.toNat
            set len := b.toNat - 126
            have hcond : (decide (pos + 2 ≤ 328) && decide (1 ≤ len) && decide (d + 1 ≤ dst) && decide (dst + len ≤ 1040)) = true := by
              by_contra h
              have hf := Bool.eq_false_iff.mpr h
              rw [hf] at hchk; simp at hchk
            rw [hcond, if_pos rfl] at hchk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨⟨⟨hpos2, hlen1⟩, hd1⟩, hdstlen⟩ := hcond
            cases hcp : checkEqList (rodataBytes.drop (dst - (d + 1))) roRest len with
            | none => rw [hcp] at hchk; cases hchk
            | some pr =>
              rcases pr with ⟨_, roNext⟩
              rw [hcp] at hchk; dsimp only at hchk
              obtain ⟨_, hroNextDrop, hcpEq⟩ := checkEqList_sound rfl hroDrop hcp
              cases hrem : checkStage1 (pos + 2) (dst + len) leb2 roNext fuel' with
              | none => rw [hrem] at hchk; cases hchk
              | some stRem =>
                rw [hrem] at hchk; dsimp only at hchk; cases hchk
                have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 6) := by
                  simp only [hs2, SymState.toState_pc, rdTokBrSym.res, E.eval, CmpOp.eval, hs1_28, hneg,
                    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact bv_reloc_off base _ _ _ rfl
                -- [6] `lbu t5, 0(t0)`
                have haddr6 : s2.getReg .x5 + signExtend12 0#12 = LEB_BASE + BitVec.ofNat 64 (pos + 1) := by
                  rw [hs2r, hs1r .x5 (by decide), ht0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
                have hv6 : accessValid (s2.getReg .x5 + signExtend12 0#12) 1 = true := by
                  rw [haddr6]
                  exact accessValid_of_nat _ 1 (by rw [leb_addr_toNat (pos + 1) (by omega)]; unfold LEB_LO MEMORY_BYTES; omega) (by omega)
                have hf6 : fetch image s2 = some (.base (.LBU .x30 .x5 0#12)) := by
                  rw [CodeAt.fetch_at hc 6 0x0002cf03#32 rfl s2 hs2pc]; rfl
                have hst6 := Steps.of_lbu hf6 hv6
                set s3 := (s2.setReg .x30 ((s2.getByte (s2.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s2.pc + 4#64) with hs3
                have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 7) := by
                  rw [hs3, pc_setPC, hs2pc, BitVec.add_assoc]; congr 1
                have hs3r : RegsPreserved [.x30] s2 s3 := fun r hr => by
                  rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
                have hs3m : ∀ a, s3.getMem a = s2.getMem a := fun a => by
                  rw [hs3, MachineState.getMem_setPC, MachineState.getMem_setReg]
                have hs3_30 : s3.getReg .x30 = BitVec.ofNat 64 d := by
                  rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr6]
                  have hgb : s2.getByte (LEB_BASE + BitVec.ofNat 64 (pos + 1)) = db := by
                    have h1 : s2.getByte (LEB_BASE + BitVec.ofNat 64 (pos + 1)) = s.getByte (LEB_BASE + BitVec.ofNat 64 (pos + 1)) := by
                      unfold MachineState.getByte; rw [hs2m]
                    rw [h1, hleb (pos + 1) (by omega), hdb_getD]
                  rw [hgb]; apply BitVec.eq_of_toNat_eq
                  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by have := db.isLt; omega : d < 2 ^ 64)]
                  exact Nat.mod_eq_of_lt (by have := db.isLt; omega)
                -- [7..10]
                have hsub7 : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) rdCopyPrep := by
                  simpa [rdCopyPrep] using CodeAt.sub hc 7 4 (by decide)
                have hst7 := symRun_reloc rdCopyPrepSym rdIndepCopyPrep hsub7 s3 hs3pc
                  (by simp [Result.obligs, rdCopyPrepSym.res, Oblig.all])
                set s4 := rdCopyPrepSym.res.st.toState s3
                  (rdCopyPrepSym.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * 7)) - 0x1000#64)) with hs4
                have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 11) := by
                  simp only [hs4, SymState.toState_pc, rdCopyPrepSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
                have hs4r : RegsPreserved [.x5, .x28, .x29, .x30] s3 s4 := SymState.regsPreserved (by decide) s3 _
                have hs4m : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemCopyPrep s3 _
                -- [11] `jal zero, [16]`
                have hf11 : fetch image s4 = some (.base (.JAL .x0 20#21)) := by
                  rw [CodeAt.fetch_at hc 11 0x0140006f#32 rfl s4 hs4pc]; rfl
                have hst11 := Steps.of_jal_zero hf11
                set sMid := s4.setPC (s4.pc + signExtend21 20#21) with hsMid
                have hsMid_pc : sMid.pc = base + BitVec.ofNat 64 (4 * 16) := by
                  rw [hsMid, pc_setPC, hs4pc, BitVec.add_assoc]; congr 1
                refine ⟨false, dst - (d + 1), len, 0, pos + 2, 6, leb2, roNext, sMid,
                  Steps.of_eq ((hst6.trans hst7).trans hst11) rfl rfl,
                  hsMid_pc, hlen1, by omega, hpos2, by simp; omega,
                  fun i hi => by simpa using hcpEq i hi,
                  fun _ hi => by omega,
                  by simpa [Nat.add_assoc] using hleb2Drop,
                  by simpa only [Nat.add_zero] using hroNextDrop,
                  ⟨stRem, by simpa only [Nat.add_zero] using hrem, by omega⟩,
                  ?_, ?_, ?_, ?_, ?_,
                  fun r hr => by
                    rw [hsMid, MachineState.getReg_setPC, hs4r r hr, hs3r.mono (by decide) r hr],
                  fun a => by rw [hsMid, MachineState.getMem_setPC, hs4m, hs3m]⟩
                · simp only [hsMid, MachineState.getReg_setPC, hs4, SymState.toState_getReg, rdCopyPrepSym.res,
                    RegFile.get, E.eval, BinOp.eval, hs3r .x5 (by decide), hs2r, hs1r .x5 (by decide), ht0, BitVec.add_assoc]
                  apply congrArg (LEB_BASE + ·); apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : pos + 1 < 2 ^ 64),
                    bv_ofNat_toNat_of_lt (by omega : pos + 2 + 1 < 2 ^ 64),
                    show (2#64 : Word).toNat = 2 from rfl]; omega
                · rw [hsMid, MachineState.getReg_setPC, hs4r .x6 (by decide), hs3r .x6 (by decide),
                    hs2r, hs1r .x6 (by decide), ht1]
                · simp [hsMid, hs4, rdCopyPrepSym.res, RegFile.get, E.eval]
                · simp only [hsMid, MachineState.getReg_setPC, hs4, SymState.toState_getReg, rdCopyPrepSym.res,
                    RegFile.get, E.eval, BinOp.eval, hs3r .x28 (by decide), hs2r, hs1_28]
                  exact signExtend8_neg_add130 b hneg
                · simp only [hsMid, MachineState.getReg_setPC, hs4, SymState.toState_getReg, rdCopyPrepSym.res,
                    RegFile.get, E.eval, BinOp.eval, hs3r .x6 (by decide), hs2r, hs1r .x6 (by decide), ht1, hs3_30,
                    Bool.false_eq_true, ↓reduceIte]
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_sub, rodata_addr_toNat_full dst (by omega),
                    bv_ofNat_toNat_of_lt (by have := db.isLt; omega : d < 2 ^ 64),
                    rodata_addr_toNat_full (dst - (d + 1) + 1) (by omega)]
                  unfold RODATA_LO; omega
        · -- LitZ branch `[12..15]`
          have hneg : ¬((b.signExtend 64).slt 0#64 = true) := (signExtend8_slt_iff b).not.mpr hge128
          have hnegF : (b.signExtend 64).slt 0#64 = false := Bool.eq_false_iff.mpr hneg
          simp only [hge128, ↓reduceIte] at hchk
          set len := b.toNat / 8
          set z := b.toNat % 8
          have hcond : (decide (1 ≤ len) && decide (pos + 1 + len ≤ 328) && decide (dst + len + z ≤ 1040)) = true := by
            by_contra h
            have hf := Bool.eq_false_iff.mpr h
            rw [hf] at hchk; simp at hchk
          rw [hcond, if_pos rfl] at hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨hlen1, hpos1⟩, hdstlen⟩ := hcond
          cases hcp : checkEqList leb1 roRest len with
          | none => rw [hcp] at hchk; cases hchk
          | some pr =>
            rcases pr with ⟨lebNext, roMid⟩
            rw [hcp] at hchk; dsimp only at hchk
            obtain ⟨hlebNextDrop, hroMidDrop, hcpEq⟩ := checkEqList_sound hleb1Drop hroDrop hcp
            cases hzl : checkZeroList roMid z with
            | none => rw [hzl] at hchk; cases hchk
            | some roNext =>
              rw [hzl] at hchk; dsimp only at hchk
              obtain ⟨hroNextDrop, hzEq⟩ := checkZeroList_sound hroMidDrop hzl
              cases hrem : checkStage1 (pos + 1 + len) (dst + len + z) lebNext roNext fuel' with
              | none => rw [hrem] at hchk; cases hchk
              | some stRem =>
                rw [hrem] at hchk; dsimp only at hchk; cases hchk
                have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 12) := by
                  simp only [hs2, SymState.toState_pc, rdTokBrSym.res, E.eval, CmpOp.eval, hs1_28, hnegF,
                    Bool.not_false, ↓reduceIte]
                  exact bv_reloc_off base _ _ _ rfl
                have hsub12 : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) rdLitPrep := by
                  simpa [rdLitPrep] using CodeAt.sub hc 12 4 (by decide)
                have hst12 := symRun_reloc rdLitPrepSym rdIndepLitPrep hsub12 s2 hs2pc
                  (by simp [Result.obligs, rdLitPrepSym.res, Oblig.all])
                set sMid := rdLitPrepSym.res.st.toState s2
                  (rdLitPrepSym.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hsMid
                have hsMid_r : RegsPreserved [.x5, .x28, .x29, .x30] s2 sMid := SymState.regsPreserved (by decide) s2 _
                have hse_eq : b.signExtend 64 = BitVec.ofNat 64 b.toNat := signExtend8_nonneg_eq b hneg
                have hb_lt : b.toNat < 256 := b.isLt
                have hlen_bv : (b.signExtend 64) >>> ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 len := by
                  rw [hse_eq, show (3#64 : Word).toNat % 64 = 3 from rfl]
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega),
                    bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]
                have hz_bv : (b.signExtend 64) &&& 7#64 = BitVec.ofNat 64 z := by
                  rw [hse_eq]
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega : b.toNat < 2 ^ 64),
                    bv_ofNat_toNat_of_lt (by omega : z < 2 ^ 64),
                    show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
                refine ⟨true, pos + 1, len, z, pos + 1 + len, 4, lebNext, roNext, sMid,
                  Steps.of_eq hst12 rfl rfl,
                  by simp only [hsMid, SymState.toState_pc, rdLitPrepSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
                  hlen1, hdstlen, hpos1, by simp; omega,
                  fun i hi => by simpa using hcpEq i hi,
                  hzEq, hlebNextDrop, hroNextDrop,
                  ⟨stRem, hrem, by omega⟩,
                  ?_, ?_, ?_, ?_, ?_, hsMid_r, SymState.memEq_of_nil rdMemLitPrep s2 _⟩
                · simp only [hsMid, SymState.toState_getReg, rdLitPrepSym.res, RegFile.get, E.eval, BinOp.eval,
                    hs2r, hs1r .x5 (by decide), ht0, hs1_28, hlen_bv, BitVec.add_assoc]
                  apply congrArg (LEB_BASE + ·); apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, BitVec.toNat_add,
                    bv_ofNat_toNat_of_lt (by omega : pos + 1 < 2 ^ 64),
                    show (1#64 : Word).toNat = 1 from rfl,
                    bv_ofNat_toNat_of_lt (by omega : len < 2 ^ 64),
                    bv_ofNat_toNat_of_lt (by omega : pos + 1 + len + 1 < 2 ^ 64)]; omega
                · rw [hsMid_r .x6 (by decide), hs2r, hs1r .x6 (by decide), ht1]
                · simp only [hsMid, SymState.toState_getReg, rdLitPrepSym.res, RegFile.get, E.eval, BinOp.eval,
                    hs2r, hs1_28]; exact hz_bv
                · simp only [hsMid, SymState.toState_getReg, rdLitPrepSym.res, RegFile.get, E.eval, BinOp.eval,
                    hs2r, hs1_28]; exact hlen_bv
                · simp only [hsMid, SymState.toState_getReg, rdLitPrepSym.res, RegFile.get, E.eval, BinOp.eval,
                    hs2r, hs1r .x5 (by decide), ht0, ↓reduceIte, BitVec.add_assoc]
                  exact congrArg (LEB_BASE + ·) (bv_ofNat_add (pos + 1) 1)
      obtain ⟨isLit, src, len, z, pos', prepSteps, lebNext, roNext, sMid, hstPrep, hsMid_pc, hlen1, hdstlen, hpos',
        hsrc, hcpChk, hzChk, hlebNextDrop, hroNextDrop, ⟨stRem, hrem, hstEq⟩, hsMid_5, hsMid_6, hsMid_28, hsMid_29, hsMid_30,
        hsMid_r, hsMid_m⟩ := hbranch
      have hpr0M : RegsPreserved [.x5, .x28, .x29, .x30] s sMid := fun r hr =>
        (hsMid_r r hr).trans ((hs2r r).trans (hs1r.mono (by decide) r hr))
      have hm0M : ∀ a, sMid.getMem a = s.getMem a := fun a => (hsMid_m a).trans (hs2m a)
      -- [16] `add t4, t1, t4`
      have hsub16 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) rdCpStart := by
        simpa [rdCpStart] using CodeAt.sub hc 16 1 (by decide)
      have hst16 := symRun_reloc rdCpStartSym rdIndepCpStart hsub16 sMid hsMid_pc
        (by simp [Result.obligs, rdCpStartSym.res, Oblig.all])
      set sCp0 := rdCpStartSym.res.st.toState sMid
        (rdCpStartSym.res.pc.eval sMid + ((base + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hsCp0
      have hsCp0_pc : sCp0.pc = base + BitVec.ofNat 64 (4 * 17) := by
        simp only [hsCp0, SymState.toState_pc, rdCpStartSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hsCp0_r : RegsPreserved [.x29] sMid sCp0 := SymState.regsPreserved (by decide) sMid _
      have hsCp0_m : ∀ a, sCp0.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil rdMemCpStart sMid _ a).trans (hm0M a)
      have hsCp0_29 : sCp0.getReg .x29 = DATA_BASE + BitVec.ofNat 64 (dst + len) := by
        simp only [hsCp0, SymState.toState_getReg, rdCpStartSym.res, RegFile.get, E.eval, BinOp.eval,
          hsMid_6, hsMid_29, BitVec.add_assoc]
        exact congrArg (DATA_BASE + ·) (bv_ofNat_add dst len)
      -- [17..21] inner copy loop (`5 * len` steps)
      obtain ⟨sCp1, hstCp, hsCp1_pc, hsCp1_6, hsCp1_r, hsCp1_m, hsCp1_done, hsCp1_zero, hsCp1_leb⟩ :=
        rodec_cp_loop hc isLit len src dst (dst + len) rfl (by omega) (by omega) hsrc hcpChk sCp0 hsCp0_pc
          ((hsCp0_r .x6 (by decide)).trans hsMid_6) hsCp0_29 ((hsCp0_r .x30 (by decide)).trans hsMid_30)
          (fun i hi => by unfold MachineState.getByte; rw [hsCp0_m]; exact hdone i hi)
          (fun i h1 h2 => by unfold MachineState.getByte; rw [hsCp0_m]; exact hzero i h1 h2)
          (fun i hi => by unfold MachineState.getByte; rw [hsCp0_m]; exact hleb i hi)
      -- [22..23] `add t1, t1, t3; bltu t1, a3, [4]`
      have hsub22 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) rdTokNext := by
        simpa [rdTokNext] using CodeAt.sub hc 22 2 (by decide)
      have hst22 := symRun_reloc rdTokNextSym rdIndepTokNext hsub22 sCp1 hsCp1_pc
        (by simp [Result.obligs, rdTokNextSym.res, Oblig.all])
      set sNext := rdTokNextSym.res.st.toState sCp1
        (rdTokNextSym.res.pc.eval sCp1 + ((base + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hsNext
      have hsNext_r : RegsPreserved [.x6] sCp1 sNext := SymState.regsPreserved (by decide) sCp1 _
      have hsNext_m : ∀ a, sNext.getMem a = sCp1.getMem a := SymState.memEq_of_nil rdMemTokNext sCp1 _
      have hsCp1_28 : sCp1.getReg .x28 = BitVec.ofNat 64 z :=
        (hsCp1_r .x28 (by decide)).trans ((hsCp0_r .x28 (by decide)).trans hsMid_28)
      have hsCp1_13 : sCp1.getReg .x13 = DATA_BASE + BitVec.ofNat 64 1040 :=
        (hsCp1_r .x13 (by decide)).trans ((hsCp0_r .x13 (by decide)).trans ((hpr0M .x13 (by decide)).trans ha3))
      have hsNext_5 : sNext.getReg .x5 = LEB_BASE + BitVec.ofNat 64 (pos' + 1) :=
        (hsNext_r .x5 (by decide)).trans ((hsCp1_r .x5 (by decide)).trans ((hsCp0_r .x5 (by decide)).trans hsMid_5))
      have hsNext_6 : sNext.getReg .x6 = DATA_BASE + BitVec.ofNat 64 (dst + len + z) := by
        simp only [hsNext, SymState.toState_getReg, rdTokNextSym.res, RegFile.get, E.eval, BinOp.eval,
          hsCp1_6, hsCp1_28, BitVec.add_assoc]
        exact congrArg (DATA_BASE + ·) (bv_ofNat_add (dst + len) z)
      have hpr0N : RegsPreserved [.x5, .x6, .x28, .x29, .x30, .x31] s sNext := fun r hr =>
        (hsNext_r.mono (by decide) r hr).trans
          ((hsCp1_r.mono (by decide) r hr).trans
            ((hsCp0_r.mono (by decide) r hr).trans (hpr0M.mono (by decide) r hr)))
      have hm0N : MemEqOutside [(RODATA_LO, RODATA_LO + 1040)] s sNext := fun a ha =>
        (hsNext_m a).trans ((hsCp1_m a ha).trans (hsCp0_m a))
      have hsNext_done : ∀ i < dst + len + z, sNext.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8 := by
        intro i hi
        have hgb : sNext.getByte (DATA_BASE + BitVec.ofNat 64 i) = sCp1.getByte (DATA_BASE + BitVec.ofNat 64 i) := by
          unfold MachineState.getByte; rw [hsNext_m]
        rw [hgb]
        by_cases hlt : i < dst + len
        · exact hsCp1_done i hlt
        · rw [hsCp1_zero i (by omega) (by omega)]
          have hz := hzChk (i - (dst + len)) (by omega)
          simpa [show dst + len + (i - (dst + len)) = i by omega] using hz.symm
      have hsNext_zero : ∀ i, dst + len + z ≤ i → i < 1040 → sNext.getByte (DATA_BASE + BitVec.ofNat 64 i) = 0#8 := by
        intro i h1 h2
        have hgb : sNext.getByte (DATA_BASE + BitVec.ofNat 64 i) = sCp1.getByte (DATA_BASE + BitVec.ofNat 64 i) := by
          unfold MachineState.getByte; rw [hsNext_m]
        rw [hgb]; exact hsCp1_zero i (by omega) h2
      have hsNext_leb : ∀ i < 731, sNext.getByte (LEB_BASE + BitVec.ofNat 64 i) = lebBytes.getD i 0#8 := by
        intro i hi
        have hgb : sNext.getByte (LEB_BASE + BitVec.ofNat 64 i) = sCp1.getByte (LEB_BASE + BitVec.ofNat 64 i) := by
          unfold MachineState.getByte; rw [hsNext_m]
        rw [hgb]; exact hsCp1_leb i hi
      have hult : (DATA_BASE + BitVec.ofNat 64 (dst + len) + BitVec.ofNat 64 z).ult (DATA_BASE + BitVec.ofNat 64 1040) =
          decide (dst + len + z < 1040) := by
        have hadd : DATA_BASE + BitVec.ofNat 64 (dst + len) + BitVec.ofNat 64 z =
            DATA_BASE + BitVec.ofNat 64 (dst + len + z) := by
          rw [BitVec.add_assoc]; exact congrArg (DATA_BASE + ·) (bv_ofNat_add (dst + len) z)
        rw [hadd, BitVec.ult, rodata_addr_toNat_full (dst + len + z) (by omega),
          rodata_addr_toNat_full 1040 (by decide)]
        by_cases hlt : dst + len + z < 1040 <;> simp [hlt]
      have hstOne : Steps image s (2 + prepSteps + 1 + 5 * len + 2) (2 + prepSteps + 1 + 5 * len + 2) sNext :=
        Steps.of_eq (((((hst4.trans hst5).trans hstPrep).trans hst16).trans hstCp).trans hst22)
          (by change 1 + 1 + prepSteps + 1 + 5 * len + 2 = _; omega)
          (by change 1 + 1 + prepSteps + 1 + 5 * len + 2 = _; omega)
      by_cases hdoneAll : dst + len + z = 1040
      · have hfin : pos' = 328 ∧ stRem = 0 := by
          cases fuel' with
          | zero =>
            unfold checkStage1 at hrem
            simp only [hdoneAll, beq_self_eq_true, Bool.true_and] at hrem
            by_cases hp : pos' = 328
            · subst hp; simp at hrem; exact ⟨rfl, hrem.symm⟩
            · simp [hp] at hrem
          | succ _ =>
            unfold checkStage1 at hrem
            simp only [hdoneAll, beq_self_eq_true, ↓reduceIte] at hrem
            by_cases hp : pos' = 328
            · subst hp; simp at hrem; exact ⟨rfl, hrem.symm⟩
            · simp [hp] at hrem
        have hsNext_pc : sNext.pc = base + BitVec.ofNat 64 (4 * 24) := by
          simp only [hsNext, SymState.toState_pc, rdTokNextSym.res, E.eval, CmpOp.eval, BinOp.eval,
            hsCp1_6, hsCp1_28, hsCp1_13, hult, show ¬(dst + len + z < 1040) by omega,
            decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ (by decide)
        refine ⟨sNext, Steps.of_eq hstOne (by omega) (by omega), hsNext_pc,
          by rw [hsNext_5, hfin.1], by rw [hsNext_6, hdoneAll], hpr0N, hm0N,
          by simpa only [hdoneAll] using hsNext_done, hsNext_leb⟩
      · have hsNext_pc : sNext.pc = base + BitVec.ofNat 64 (4 * 4) := by
          simp only [hsNext, SymState.toState_pc, rdTokNextSym.res, E.eval, CmpOp.eval, BinOp.eval,
            hsCp1_6, hsCp1_28, hsCp1_13, hult, show dst + len + z < 1040 by omega,
            decide_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ (by decide)
        obtain ⟨t, hstR, htpc, ht5, ht6, htpr, htm, htdone, htleb⟩ :=
          ih pos' (dst + len + z) stRem lebNext roNext (by omega) hpos' hlebNextDrop hroNextDrop hrem sNext hsNext_pc
            hsNext_5 hsNext_6 ((hpr0N .x13 (by decide)).trans ha3) hsNext_done hsNext_zero hsNext_leb
        refine ⟨t, Steps.of_eq (hstOne.trans hstR) (by omega) (by omega), htpc, ht5, ht6,
          fun r hr => (htpr r hr).trans (hpr0N r hr),
          fun a ha => (htm a ha).trans (hm0N a ha),
          htdone, htleb⟩

/-! ### Stage 2 Paired-Increment Loop (`[29..40]`) -/

private theorem rodec_inc_loop {image : Image} {base : Word}
    (hc : CodeAt image base CODE_rodec_body) :
    ∀ (rem k c0 cML : Nat) (incRest ro0 roML : List Byte),
      k + rem = 403 → 0 < rem →
      lebBytes.drop (328 + k) = incRest →
      rodataBytes.drop (1040 + 2 * k) = ro0 →
      rodataBytes.drop (if k < 18 then 1846 else 1810 + 2 * k) = roML →
      checkStage2List k c0 cML incRest ro0 roML rem = true →
      ∀ (s : MachineState),
        s.pc = base + BitVec.ofNat 64 (4 * 29) →
        s.getReg .x5 = LEB_BASE + BitVec.ofNat 64 (328 + k + 1) →
        s.getReg .x6 = DATA_BASE + BitVec.ofNat 64 (1810 + 2 * k) →
        s.getReg .x12 = BitVec.ofNat 64 c0 →
        s.getReg .x14 = DATA_BASE + BitVec.ofNat 64 2272 →
        s.getReg .x16 = BitVec.ofNat 64 cML →
        s.getReg .x31 = DATA_BASE + BitVec.ofNat 64 2616 →
        (∀ i < 1040 + 2 * k, s.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8) →
        (∀ i, 1846 ≤ i → i < 1810 + 2 * k → s.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8) →
        (∀ j, k ≤ j → j < 403 → s.getByte (LEB_BASE + BitVec.ofNat 64 (328 + j)) = lebBytes.getD (328 + j) 0#8) →
        ∃ t : MachineState,
          let steps := 11 * rem + (if k ≤ 231 then 1 else 0)
          Steps image s steps steps t ∧
          t.pc = base + BitVec.ofNat 64 (4 * 41) ∧
          t.getReg .x6 = DATA_BASE + BitVec.ofNat 64 2616 ∧
          RegsPreserved [.x5, .x6, .x12, .x16, .x28, .x30] s t ∧
          MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s t ∧
          (∀ i < 2616, t.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ hpos; omega
  | succ rem' ih =>
    intro k c0 cML incRest ro0 roML hsum _ hincDrop hro0Drop hroMLDrop hchk s hpc ht0 ht1 ha2 ha4 ha6 ht6 hlo hhi hinc
    have hstep_cons : ∃ (incB : Byte) (inc' ro0' roML' : List Byte),
        lebBytes.getD (328 + k) 0#8 = incB ∧
        lebBytes.drop (328 + k + 1) = inc' ∧
        rodataBytes.drop (1040 + 2 * k + 1 + 1) = ro0' ∧
        rodataBytes.drop (if k + 1 < 18 then 1846 else 1810 + 2 * (k + 1)) = roML' ∧
        checkStage2List (k + 1) (c0 + incB.toNat % 8) ((if k = 231 then 0 else cML) + incB.toNat / 8) inc' ro0' roML' rem' = true ∧
        ((BitVec.ofNat 64 (c0 + incB.toNat % 8)).truncate 16).truncate 8 = rodataBytes.getD (1040 + 2 * k) 0#8 ∧
        (((BitVec.ofNat 64 (c0 + incB.toNat % 8)).truncate 16) >>> 8).truncate 8 = rodataBytes.getD (1040 + 2 * k + 1) 0#8 ∧
        (¬(k < 18) →
          ((BitVec.ofNat 64 ((if k = 231 then 0 else cML) + incB.toNat / 8)).truncate 16).truncate 8 = rodataBytes.getD (1810 + 2 * k) 0#8 ∧
          (((BitVec.ofNat 64 ((if k = 231 then 0 else cML) + incB.toNat / 8)).truncate 16) >>> 8).truncate 8 = rodataBytes.getD (1810 + 2 * k + 1) 0#8) := by
      cases incRest with
      | nil => unfold checkStage2List at hchk; simp at hchk
      | cons incB inc' =>
        cases ro0 with
        | nil => unfold checkStage2List at hchk; simp at hchk
        | cons r0a ro0_1 =>
          cases ro0_1 with
          | nil => unfold checkStage2List at hchk; simp at hchk
          | cons r0b ro0' =>
            obtain ⟨hb_getD, hincDrop'⟩ := getD_of_drop_cons hincDrop
            obtain ⟨hr0a_getD, hro0_1Drop⟩ := getD_of_drop_cons hro0Drop
            obtain ⟨hr0b_getD, hro0Drop'⟩ := getD_of_drop_cons hro0_1Drop
            unfold checkStage2List at hchk; dsimp only at hchk
            by_cases hk18 : k < 18
            · simp only [hk18, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
              obtain ⟨⟨h0a, h0b⟩, hnext⟩ := hchk
              refine ⟨incB, inc', ro0', roML, hb_getD, hincDrop', hro0Drop', ?_, hnext,
                by rw [trunc16_lo8, h0a, hr0a_getD], by rw [trunc16_hi8, h0b, hr0b_getD],
                fun h => False.elim (h hk18)⟩
              by_cases hk17 : k + 1 < 18
              · simpa [hk17, hk18] using hroMLDrop
              · have hk_eq : k = 17 := by omega
                simpa [hk17, hk18, hk_eq] using hroMLDrop
            · simp only [hk18, ↓reduceIte] at hchk hroMLDrop
              cases roML with
              | nil => simp at hchk
              | cons rMa roML_1 =>
                cases roML_1 with
                | nil => simp at hchk
                | cons rMb roML' =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                  obtain ⟨⟨⟨h0a, h0b⟩, ⟨hMa, hMb⟩⟩, hnext⟩ := hchk
                  obtain ⟨hrMa_getD, hroML_1Drop⟩ := getD_of_drop_cons hroMLDrop
                  obtain ⟨hrMb_getD, hroMLDrop'⟩ := getD_of_drop_cons hroML_1Drop
                  refine ⟨incB, inc', ro0', roML', hb_getD, hincDrop', hro0Drop', ?_, hnext,
                    by rw [trunc16_lo8, h0a, hr0a_getD], by rw [trunc16_hi8, h0b, hr0b_getD],
                    fun _ => ⟨by rw [trunc16_lo8, hMa, hrMa_getD], by rw [trunc16_hi8, hMb, hrMb_getD]⟩⟩
                  have h18' : ¬(k + 1 < 18) := by omega
                  simp only [h18', ↓reduceIte]
                  simpa [show 1810 + 2 * k + 1 + 1 = 1810 + 2 * (k + 1) by omega] using hroMLDrop'
    obtain ⟨incB, inc', ro0', roML', hb_getD, hincDrop', hro0Drop', hroMLDrop', hchk', hok0_lo, hok0_hi, hokML_fn⟩ := hstep_cons
    set b := incB.toNat
    set c0' := c0 + b % 8
    set cML' := (if k = 231 then 0 else cML) + b / 8
    -- [29..30] Reset `a6` iff `k = 231` (`t1 == a4`)
    have hsub29 : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) rdIncChk := by
      simpa [rdIncChk] using CodeAt.sub hc 29 1 (by decide)
    have hst29 := symRun_reloc rdIncChkSym rdIndepIncChk hsub29 s hpc
      (by simp [Result.obligs, rdIncChkSym.res, Oblig.all])
    set s1 := rdIncChkSym.res.st.toState s
      (rdIncChkSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hs1
    have hs1r : ∀ r, s1.getReg r = s.getReg r := fun r => by
      rw [hs1, SymState.toState_getReg]; cases r <;> rfl
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemIncChk s _
    have hne_231 : (DATA_BASE + BitVec.ofNat 64 (1810 + 2 * k) != DATA_BASE + BitVec.ofNat 64 2272) =
        decide (k ≠ 231) := by
      by_cases hk : k = 231
      · subst hk; simp
      · have hinj := data_addr_inj (i := 1810 + 2 * k) (j := 2272) (by omega) (by decide)
        simp only [bne_iff_ne, ne_eq, hinj, show 1810 + 2 * k ≠ 2272 by omega,
          not_false_eq_true, hk, decide_true]
    have hreset : ∃ s2 : MachineState,
        Steps image s1 (if k = 231 then 1 else 0) (if k = 231 then 1 else 0) s2 ∧
        s2.pc = base + BitVec.ofNat 64 (4 * 31) ∧
        s2.getReg .x16 = BitVec.ofNat 64 (if k = 231 then 0 else cML) ∧
        RegsPreserved [.x16] s s2 ∧
        (∀ a, s2.getMem a = s.getMem a) := by
      by_cases hk : k = 231
      · have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 30) := by
          simp only [hs1, SymState.toState_pc, rdIncChkSym.res, E.eval, CmpOp.eval, ht1, ha4, hne_231,
            hk, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsub30 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) rdIncRst := by
          simpa [rdIncRst] using CodeAt.sub hc 30 1 (by decide)
        have hst30 := symRun_reloc rdIncRstSym rdIndepIncRst hsub30 s1 hs1pc
          (by simp [Result.obligs, rdIncRstSym.res, Oblig.all])
        set s2 := rdIncRstSym.res.st.toState s1
          (rdIncRstSym.res.pc.eval s1 + ((base + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hs2
        refine ⟨s2, Steps.of_eq hst30 (by simp [hk, rdIncRstSym.res]) (by simp [hk, rdIncRstSym.res]),
          by simp only [hs2, SymState.toState_pc, rdIncRstSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp [hs2, rdIncRstSym.res, RegFile.get, E.eval, hk],
          fun r hr => (SymState.regsPreserved (by decide) s1 _ r hr).trans (hs1r r),
          fun a => (SymState.memEq_of_nil rdMemIncRst s1 _ a).trans (hs1m a)⟩
      · have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 31) := by
          simp only [hs1, SymState.toState_pc, rdIncChkSym.res, E.eval, CmpOp.eval, ht1, ha4, hne_231,
            hk, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        refine ⟨s1, by simp only [hk, ↓reduceIte]; exact Steps.refl s1,
          hs1pc, by rw [hs1r, ha6, if_neg hk], fun r _ => hs1r r, hs1m⟩
    obtain ⟨s2, hstRst, hs2pc, hs2_16, hs2r, hs2m⟩ := hreset
    -- [31] `lbu t3, -1(t0)`
    have haddr31 : s2.getReg .x5 + signExtend12 0xfff#12 = LEB_BASE + BitVec.ofNat 64 (328 + k) := by
      rw [hs2r .x5 (by decide), ht0, BitVec.add_assoc]
      apply congrArg (LEB_BASE + ·); apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show (signExtend12 0xfff#12).toNat = 2 ^ 64 - 1 from rfl,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hv31 : accessValid (s2.getReg .x5 + signExtend12 0xfff#12) 1 = true := by
      rw [haddr31]
      exact accessValid_of_nat _ 1 (by rw [leb_addr_toNat (328 + k) (by omega)]; unfold LEB_LO MEMORY_BYTES; omega) (by omega)
    have hf31 : fetch image s2 = some (.base (.LBU .x28 .x5 0xfff#12)) := by
      rw [CodeAt.fetch_at hc 31 0xfff2ce03#32 rfl s2 hs2pc]; rfl
    have hst31 := Steps.of_lbu hf31 hv31
    set s3 := (s2.setReg .x28 ((s2.getByte (s2.getReg .x5 + signExtend12 0xfff#12)).zeroExtend 64)).setPC (s2.pc + 4#64) with hs3
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 32) := by
      rw [hs3, pc_setPC, hs2pc, BitVec.add_assoc]; congr 1
    have hs3r : RegsPreserved [.x28] s2 s3 := fun r hr => by
      rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
    have hs3m : ∀ a, s3.getMem a = s.getMem a := fun a => by
      rw [hs3, MachineState.getMem_setPC, MachineState.getMem_setReg, hs2m]
    have hs3_28 : s3.getReg .x28 = BitVec.ofNat 64 b := by
      have hb : s2.getByte (LEB_BASE + BitVec.ofNat 64 (328 + k)) = incB := by
        have h1 : s2.getByte (LEB_BASE + BitVec.ofNat 64 (328 + k)) = s.getByte (LEB_BASE + BitVec.ofNat 64 (328 + k)) := by
          unfold MachineState.getByte; rw [hs2m]
        rw [h1, hinc k le_rfl (by omega), hb_getD]
      rw [hs3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr31, hb]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.zeroExtend, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by have := incB.isLt; omega)]
      exact Nat.mod_eq_of_lt (by have := incB.isLt; omega)
    -- [32..36] ALU
    have hsub32 : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) rdIncAlu := by
      simpa [rdIncAlu] using CodeAt.sub hc 32 5 (by decide)
    have hst32 := symRun_reloc rdIncAluSym rdIndepIncAlu hsub32 s3 hs3pc
      (by simp [Result.obligs, rdIncAluSym.res, Oblig.all])
    set s4 := rdIncAluSym.res.st.toState s3
      (rdIncAluSym.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * 32)) - 0x1000#64)) with hs4
    have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 37) := by
      simp only [hs4, SymState.toState_pc, rdIncAluSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hs4r : RegsPreserved [.x5, .x12, .x16, .x28, .x30] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hs4m : ∀ a, s4.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil rdMemIncAlu s3 _ a).trans (hs3m a)
    have hb_lt : b < 256 := incB.isLt
    have hs4_5 : s4.getReg .x5 = LEB_BASE + BitVec.ofNat 64 (328 + (k + 1) + 1) := by
      simp only [hs4, SymState.toState_getReg, rdIncAluSym.res, RegFile.get, E.eval, BinOp.eval,
        hs3r .x5 (by decide), hs2r .x5 (by decide), ht0, BitVec.add_assoc]
      apply congrArg (LEB_BASE + ·); apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega
    have hs4_12 : s4.getReg .x12 = BitVec.ofNat 64 c0' := by
      have hand : (BitVec.ofNat 64 b &&& 7#64) = BitVec.ofNat 64 (b % 8) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega : b < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : b % 8 < 2 ^ 64),
          show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp only [hs4, SymState.toState_getReg, rdIncAluSym.res, RegFile.get, E.eval, BinOp.eval,
        hs3r .x12 (by decide), hs2r .x12 (by decide), ha2, hs3_28, hand]
      exact bv_ofNat_add c0 (b % 8)
    have hs4_16 : s4.getReg .x16 = BitVec.ofNat 64 cML' := by
      have hshr : (BitVec.ofNat 64 b) >>> ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (b / 8) := by
        rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega : b < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : b / 8 < 2 ^ 64), Nat.shiftRight_eq_div_pow]
      simp only [hs4, SymState.toState_getReg, rdIncAluSym.res, RegFile.get, E.eval, BinOp.eval,
        hs3r .x16 (by decide), hs2_16, hs3_28, hshr]
      exact bv_ofNat_add (if k = 231 then 0 else cML) (b / 8)
    have hs4_6 : s4.getReg .x6 = DATA_BASE + BitVec.ofNat 64 (1810 + 2 * k) :=
      (hs4r .x6 (by decide)).trans ((hs3r .x6 (by decide)).trans ((hs2r .x6 (by decide)).trans ht1))
    -- [37] `sh a2, -770(t1)` -> `DATA_BASE + (1040 + 2 * k)`
    have hsh0_addr : s4.getReg .x6 + signExtend12 0xcfe#12 = DATA_BASE + BitVec.ofNat 64 (1040 + 2 * k) := by
      rw [hs4_6, BitVec.add_assoc]
      apply congrArg (DATA_BASE + ·); apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show (signExtend12 0xcfe#12).toNat = 2 ^ 64 - 770 from rfl,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hsh0_toNat : (DATA_BASE + BitVec.ofNat 64 (1040 + 2 * k)).toNat = RODATA_LO + 1040 + 2 * k := by
      simpa [Nat.add_assoc] using rodata_addr_toNat_full (1040 + 2 * k) (by omega)
    have hv37 : accessValid (s4.getReg .x6 + signExtend12 0xcfe#12) 2 = true := by
      rw [hsh0_addr]
      exact accessValid_of_nat _ 2 (by rw [hsh0_toNat]; unfold RODATA_LO MEMORY_BYTES; omega)
        (by rw [hsh0_toNat]; unfold RODATA_LO; omega)
    have hf37 : fetch image s4 = some (.base (.SH .x6 .x12 0xcfe#12)) := by
      rw [CodeAt.fetch_at hc 37 0xcec31f23#32 rfl s4 hs4pc]; rfl
    have hst37 := Steps.of_sh hf37 hv37
    set s5 := (s4.setHalfword (s4.getReg .x6 + signExtend12 0xcfe#12) ((s4.getReg .x12).truncate 16)).setPC (s4.pc + 4#64) with hs5
    have hs5pc : s5.pc = base + BitVec.ofNat 64 (4 * 38) := by
      rw [hs5, pc_setPC, hs4pc, BitVec.add_assoc]; congr 1
    have hs5r : ∀ r, s5.getReg r = s4.getReg r := fun r => by
      rw [hs5, MachineState.getReg_setPC, getReg_setHalfword]
    -- [38] `sh a6, 0(t1)` -> `DATA_BASE + (1810 + 2 * k)`
    have hsh1_addr : s5.getReg .x6 + signExtend12 0#12 = DATA_BASE + BitVec.ofNat 64 (1810 + 2 * k) := by
      rw [hs5r, hs4_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hsh1_toNat : (DATA_BASE + BitVec.ofNat 64 (1810 + 2 * k)).toNat = RODATA_LO + 1810 + 2 * k := by
      simpa [Nat.add_assoc] using rodata_addr_toNat_full (1810 + 2 * k) (by omega)
    have hv38 : accessValid (s5.getReg .x6 + signExtend12 0#12) 2 = true := by
      rw [hsh1_addr]
      exact accessValid_of_nat _ 2 (by rw [hsh1_toNat]; unfold RODATA_LO MEMORY_BYTES; omega)
        (by rw [hsh1_toNat]; unfold RODATA_LO; omega)
    have hf38 : fetch image s5 = some (.base (.SH .x6 .x16 0#12)) := by
      rw [CodeAt.fetch_at hc 38 0x01031023#32 rfl s5 hs5pc]; rfl
    have hst38 := Steps.of_sh hf38 hv38
    set s6 := (s5.setHalfword (s5.getReg .x6 + signExtend12 0#12) ((s5.getReg .x16).truncate 16)).setPC (s5.pc + 4#64) with hs6
    have hs6pc : s6.pc = base + BitVec.ofNat 64 (4 * 39) := by
      rw [hs6, pc_setPC, hs5pc, BitVec.add_assoc]; congr 1
    have hs6r : ∀ r, s6.getReg r = s5.getReg r := fun r => by
      rw [hs6, MachineState.getReg_setPC, getReg_setHalfword]
    -- [39..40] `addi t1, t1, 2; bltu t1, t6, [29]`
    have hsub39 : CodeAt image (base + BitVec.ofNat 64 (4 * 39)) rdIncNext := by
      simpa [rdIncNext] using CodeAt.sub hc 39 2 (by decide)
    have hst39 := symRun_reloc rdIncNextSym rdIndepIncNext hsub39 s6 hs6pc
      (by simp [Result.obligs, rdIncNextSym.res, Oblig.all])
    set s7 := rdIncNextSym.res.st.toState s6
      (rdIncNextSym.res.pc.eval s6 + ((base + BitVec.ofNat 64 (4 * 39)) - 0x1000#64)) with hs7
    have hs7r : RegsPreserved [.x6] s6 s7 := SymState.regsPreserved (by decide) s6 _
    have hs7m : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil rdMemIncNext s6 _
    have hpr07 : RegsPreserved [.x5, .x6, .x12, .x16, .x28, .x30] s s7 := fun r hr =>
      (hs7r.mono (by decide) r hr).trans
        ((hs6r r).trans ((hs5r r).trans
          ((hs4r.mono (by decide) r hr).trans
            ((hs3r.mono (by decide) r hr).trans (hs2r.mono (by decide) r hr)))))
    have hm07 : MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s s7 := fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [hs7m, hs6, MachineState.getMem_setPC, hsh1_addr]
      unfold MachineState.setHalfword
      rw [MachineState.getMem_setMem_ne (by
        intro heq; have := congrArg BitVec.toNat heq
        rw [alignToDword_toNat, hsh1_toNat] at this; unfold RODATA_LO MEMORY_BYTES at h0; unfold RODATA_LO at this; omega)]
      rw [hs5, MachineState.getMem_setPC, hsh0_addr]
      unfold MachineState.setHalfword
      rw [MachineState.getMem_setMem_ne (by
        intro heq; have := congrArg BitVec.toNat heq
        rw [alignToDword_toNat, hsh0_toNat] at this; unfold RODATA_LO MEMORY_BYTES at h0; unfold RODATA_LO at this; omega)]
      exact hs4m a
    have hstep1 : Steps image s (11 + (if k = 231 then 1 else 0)) (11 + (if k = 231 then 1 else 0)) s7 :=
      Steps.of_eq ((((((hst29.trans hstRst).trans hst31).trans hst32).trans hst37).trans hst38).trans hst39)
        (by dsimp only [rdIncChkSym.res, rdIncAluSym.res, rdIncNextSym.res]; split_ifs <;> omega)
        (by dsimp only [rdIncChkSym.res, rdIncAluSym.res, rdIncNextSym.res]; split_ifs <;> omega)
    -- Byte preservation & updates
    have hsh0_p1 : DATA_BASE + BitVec.ofNat 64 (1040 + 2 * k) + 1#64 = DATA_BASE + BitVec.ofNat 64 (1040 + 2 * k + 1) := by
      rw [BitVec.add_assoc]; exact congrArg (DATA_BASE + ·) (bv_ofNat_add (1040 + 2 * k) 1)
    have hsh1_p1 : DATA_BASE + BitVec.ofNat 64 (1810 + 2 * k) + 1#64 = DATA_BASE + BitVec.ofNat 64 (1810 + 2 * k + 1) := by
      rw [BitVec.add_assoc]; exact congrArg (DATA_BASE + ·) (bv_ofNat_add (1810 + 2 * k) 1)
    have hs6_getByte : ∀ a : Word, s6.getByte a =
        if a = DATA_BASE + BitVec.ofNat 64 (1810 + 2 * k) then ((BitVec.ofNat 64 cML').truncate 16).truncate 8
        else if a = DATA_BASE + BitVec.ofNat 64 (1810 + 2 * k + 1) then (((BitVec.ofNat 64 cML').truncate 16) >>> 8).truncate 8
        else if a = DATA_BASE + BitVec.ofNat 64 (1040 + 2 * k) then ((BitVec.ofNat 64 c0').truncate 16).truncate 8
        else if a = DATA_BASE + BitVec.ofNat 64 (1040 + 2 * k + 1) then (((BitVec.ofNat 64 c0').truncate 16) >>> 8).truncate 8
        else s.getByte a := fun a => by
      have hs6_step : s6.getByte a =
          (s5.setHalfword (DATA_BASE + BitVec.ofNat 64 (1810 + 2 * k)) ((BitVec.ofNat 64 cML').truncate 16)).getByte a := by
        unfold MachineState.getByte; rw [hs6, MachineState.getMem_setPC, hsh1_addr, hs5r, hs4_16]
      have hs5_step : s5.getByte a =
          (s4.setHalfword (DATA_BASE + BitVec.ofNat 64 (1040 + 2 * k)) ((BitVec.ofNat 64 c0').truncate 16)).getByte a := by
        unfold MachineState.getByte; rw [hs5, MachineState.getMem_setPC, hsh0_addr, hs4_12]
      rw [hs6_step, getByte_setHalfword _ _ _ (by rw [hsh1_toNat]; unfold RODATA_LO; omega)
          (by rw [hsh1_toNat]; unfold RODATA_LO; omega), hsh1_p1,
        hs5_step, getByte_setHalfword _ _ _ (by rw [hsh0_toNat]; unfold RODATA_LO; omega)
          (by rw [hsh0_toNat]; unfold RODATA_LO; omega), hsh0_p1]
      have hs4_gb : s4.getByte a = s.getByte a := by unfold MachineState.getByte; rw [hs4m]
      rw [hs4_gb]
    have hs7_lo : ∀ i < 1040 + 2 * (k + 1), s7.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8 := by
      intro i hi
      have hb : s7.getByte (DATA_BASE + BitVec.ofNat 64 i) = s6.getByte (DATA_BASE + BitVec.ofNat 64 i) := by
        unfold MachineState.getByte; rw [hs7m]
      rw [hb, hs6_getByte,
        if_neg (mt (data_addr_inj (by omega) (by omega)).mp (by omega)),
        if_neg (mt (data_addr_inj (by omega) (by omega)).mp (by omega))]
      by_cases h0 : i = 1040 + 2 * k
      · subst h0; rw [if_pos rfl]; exact hok0_lo
      · rw [if_neg (mt (data_addr_inj (by omega) (by omega)).mp h0)]
        by_cases h1 : i = 1040 + 2 * k + 1
        · subst h1; rw [if_pos rfl]; exact hok0_hi
        · rw [if_neg (mt (data_addr_inj (by omega) (by omega)).mp h1)]; exact hlo i (by omega)
    have hs7_hi : ∀ i, 1846 ≤ i → i < 1810 + 2 * (k + 1) →
        s7.getByte (DATA_BASE + BitVec.ofNat 64 i) = rodataBytes.getD i 0#8 := by
      intro i hi1 hi2
      have hk18 : ¬(k < 18) := by omega
      have hokML := hokML_fn hk18
      have hb : s7.getByte (DATA_BASE + BitVec.ofNat 64 i) = s6.getByte (DATA_BASE + BitVec.ofNat 64 i) := by
        unfold MachineState.getByte; rw [hs7m]
      rw [hb, hs6_getByte]
      by_cases h0 : i = 1810 + 2 * k
      · subst h0; rw [if_pos rfl]; exact hokML.1
      · rw [if_neg (mt (data_addr_inj (by omega) (by omega)).mp h0)]
        by_cases h1 : i = 1810 + 2 * k + 1
        · subst h1; rw [if_pos rfl]; exact hokML.2
        · rw [if_neg (mt (data_addr_inj (by omega) (by omega)).mp h1),
            if_neg (mt (data_addr_inj (by omega) (by omega)).mp (by omega)),
            if_neg (mt (data_addr_inj (by omega) (by omega)).mp (by omega))]
          exact hhi i hi1 (by omega)
    have hs7_inc : ∀ j, k + 1 ≤ j → j < 403 →
        s7.getByte (LEB_BASE + BitVec.ofNat 64 (328 + j)) = lebBytes.getD (328 + j) 0#8 := by
      intro j hj1 hj2
      have haddrEq : LEB_BASE + BitVec.ofNat 64 (328 + j) = DATA_BASE + BitVec.ofNat 64 (2216 + j) := by
        apply BitVec.eq_of_toNat_eq
        rw [leb_addr_toNat (328 + j) (by omega), rodata_addr_toNat_full (2216 + j) (by omega)]
        unfold LEB_LO RODATA_LO; omega
      have hb : s7.getByte (LEB_BASE + BitVec.ofNat 64 (328 + j)) = s6.getByte (DATA_BASE + BitVec.ofNat 64 (2216 + j)) := by
        unfold MachineState.getByte; rw [hs7m, haddrEq]
      rw [hb, hs6_getByte,
        if_neg (mt (data_addr_inj (by omega) (by omega)).mp (by omega)),
        if_neg (mt (data_addr_inj (by omega) (by omega)).mp (by omega)),
        if_neg (mt (data_addr_inj (by omega) (by omega)).mp (by omega)),
        if_neg (mt (data_addr_inj (by omega) (by omega)).mp (by omega)), ← haddrEq]
      exact hinc j (by omega) hj2
    have hs7_6 : s7.getReg .x6 = DATA_BASE + BitVec.ofNat 64 (1810 + 2 * (k + 1)) := by
      simp only [hs7, SymState.toState_getReg, rdIncNextSym.res, RegFile.get, E.eval, BinOp.eval,
        hs6r, hs5r, hs4_6, BitVec.add_assoc]
      apply congrArg (DATA_BASE + ·); apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (2#64 : Word).toNat = 2 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega
    have ht1_ult : (DATA_BASE + BitVec.ofNat 64 (1810 + 2 * k) + 2#64).ult (DATA_BASE + BitVec.ofNat 64 2616) =
        decide (k + 1 < 403) := by
      have hadd : DATA_BASE + BitVec.ofNat 64 (1810 + 2 * k) + 2#64 =
          DATA_BASE + BitVec.ofNat 64 (1810 + 2 * (k + 1)) := by
        rw [BitVec.add_assoc]; apply congrArg (DATA_BASE + ·); apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (2#64 : Word).toNat = 2 from rfl,
          bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hadd, BitVec.ult, rodata_addr_toNat_full (1810 + 2 * (k + 1)) (by omega),
        rodata_addr_toNat_full 2616 (by decide)]
      by_cases hlt : k + 1 < 403 <;> (simp [hlt]; omega)
    have hs4_31 : s4.getReg .x31 = DATA_BASE + BitVec.ofNat 64 2616 :=
      (hs4r .x31 (by decide)).trans ((hs3r .x31 (by decide)).trans ((hs2r .x31 (by decide)).trans ht6))
    cases rem' with
    | zero =>
      have hk402 : k = 402 := by omega
      have hs7pc : s7.pc = base + BitVec.ofNat 64 (4 * 41) := by
        simp only [hs7, SymState.toState_pc, rdIncNextSym.res, E.eval, CmpOp.eval, BinOp.eval,
          hs6r, hs5r, hs4_6, hs4_31, ht1_ult, show ¬(k + 1 < 403) by omega,
          decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ (by decide)
      refine ⟨s7, Steps.of_eq hstep1 (by subst hk402; decide) (by subst hk402; decide), hs7pc,
        by rw [hs7_6, hk402], hpr07, hm07, fun i hi => by
          by_cases hlt : i < 1846
          · exact hs7_lo i (by omega)
          · exact hs7_hi i (by omega) (by omega)⟩
    | succ rem'' =>
      have hs7pc : s7.pc = base + BitVec.ofNat 64 (4 * 29) := by
        simp only [hs7, SymState.toState_pc, rdIncNextSym.res, E.eval, CmpOp.eval, BinOp.eval,
          hs6r, hs5r, hs4_6, hs4_31, ht1_ult, show k + 1 < 403 by omega,
          decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ (by decide)
      obtain ⟨t, hstR, htpc, ht6', htpr, htm, htdone⟩ :=
        ih (k + 1) c0' cML' inc' ro0' roML' (by omega) (Nat.succ_pos rem'')
          (by simpa [Nat.add_assoc] using hincDrop')
          (by simpa [show 1040 + 2 * k + 1 + 1 = 1040 + 2 * (k + 1) by omega] using hro0Drop')
          hroMLDrop' hchk' s7 hs7pc
          ((hs7r .x5 (by decide)).trans ((hs6r .x5).trans ((hs5r .x5).trans hs4_5)))
          hs7_6
          ((hs7r .x12 (by decide)).trans ((hs6r .x12).trans ((hs5r .x12).trans hs4_12)))
          ((hpr07 .x14 (by decide)).trans ha4)
          ((hs7r .x16 (by decide)).trans ((hs6r .x16).trans ((hs5r .x16).trans hs4_16)))
          ((hpr07 .x31 (by decide)).trans ht6)
          hs7_lo hs7_hi hs7_inc
      refine ⟨t, Steps.of_eq (hstep1.trans hstR) (by split_ifs <;> omega) (by split_ifs <;> omega),
        htpc, ht6',
        fun r hr => (htpr r hr).trans (hpr07 r hr),
        fun a ha => (htm a ha).trans (hm07 a ha),
        htdone⟩

/-! ### Top-Level Unpacker Specifications -/

/-- Complete specification of the 43-instruction RODATA unpacker body (`CODE_rodec_body`). -/
theorem rodec_body_spec {image : Image} {base : Word}
    (hc : CodeAt image base CODE_rodec_body)
    (s : MachineState) (hpc : s.pc = base)
    (hsp : s.getReg .x2 = LEB_BASE)
    (hleb : LebAt s) :
    ∃ t : MachineState,
      Steps image s 9238 9238 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 43) ∧
      t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x2 = DATA_BASE ∧
      t.getReg .x10 = s.getReg .x10 ∧
      RodataAt t ∧
      MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s t := by
  -- [0..3] Stage 1 setup
  have hsub0 : CodeAt image base rdSetup1 := by
    simpa [rdSetup1] using CodeAt.sub hc 0 4 (by decide)
  have hst0 := symRun_reloc rdSetup1Sym rdIndepSetup1 hsub0 s hpc
    (by simp [Result.obligs, rdSetup1Sym.res, Oblig.all])
  set s1 := rdSetup1Sym.res.st.toState s (rdSetup1Sym.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 4) := by
    simp only [hs1, SymState.toState_pc, rdSetup1Sym.res, E.eval]
    have := bv_reloc_off base 0#64 0x1010#64 (BitVec.ofNat 64 (4 * 4)) (by decide)
    simpa using this
  have hs1r : RegsPreserved [.x5, .x6, .x7, .x13] s s1 := SymState.regsPreserved (by decide) s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemSetup1 s _
  have hs1_5 : s1.getReg .x5 = LEB_BASE + BitVec.ofNat 64 (0 + 1) := by
    simp [hs1, rdSetup1Sym.res, RegFile.get, E.eval, BinOp.eval, hsp]
  have hs1_6 : s1.getReg .x6 = DATA_BASE + BitVec.ofNat 64 0 := by
    simp [hs1, rdSetup1Sym.res, RegFile.get, E.eval, BinOp.eval, luiVal, DATA_BASE]
  have hs1_7 : s1.getReg .x7 = 0x1000000#64 := by
    simp [hs1, rdSetup1Sym.res, RegFile.get, E.eval, BinOp.eval, luiVal]
  have hs1_13 : s1.getReg .x13 = DATA_BASE + BitVec.ofNat 64 1040 := by
    simp [hs1, rdSetup1Sym.res, RegFile.get, E.eval, BinOp.eval, luiVal, DATA_BASE]
  -- [4..23] Stage 1 LZ + zero-skip loop (`4793` steps)
  obtain ⟨s2, hstS1, hs2pc, hs2_5, _, hs2r, hs2m, hs2_done, hs2_leb⟩ :=
    rodec_lz_loop hc 100 0 0 4793 lebBytes rodataBytes (by decide) (by decide) rfl rfl stage1_cert s1 hs1pc
      hs1_5 hs1_6 hs1_13
      (fun _ h => by omega)
      (fun i _ hi2 => by unfold MachineState.getByte; rw [hs1m]; exact hleb.2 i hi2)
      (fun i hi => by unfold MachineState.getByte; rw [hs1m]; exact hleb.1 i hi)
  have hs2_7 : s2.getReg .x7 = 0x1000000#64 := (hs2r .x7 (by decide)).trans hs1_7
  have hs2_13 : s2.getReg .x13 = DATA_BASE + BitVec.ofNat 64 1040 := (hs2r .x13 (by decide)).trans hs1_13
  -- [24..28] Stage 2 setup
  have hsub24 : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) rdSetup2 := by
    simpa [rdSetup2] using CodeAt.sub hc 24 5 (by decide)
  have hst24 := symRun_reloc rdSetup2Sym rdIndepSetup2 hsub24 s2 hs2pc
    (by simp [Result.obligs, rdSetup2Sym.res, Oblig.all])
  set s3 := rdSetup2Sym.res.st.toState s2
    (rdSetup2Sym.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 24)) - 0x1000#64)) with hs3
  have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 29) := by
    simp only [hs3, SymState.toState_pc, rdSetup2Sym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hs3r : RegsPreserved [.x6, .x12, .x14, .x16, .x31] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hs3m : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemSetup2 s2 _
  have hs3_6 : s3.getReg .x6 = DATA_BASE + BitVec.ofNat 64 (1810 + 2 * 0) := by
    simp only [hs3, SymState.toState_getReg, rdSetup2Sym.res, RegFile.get, E.eval, BinOp.eval, hs2_13]; decide
  have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 0 := by
    simp [hs3, rdSetup2Sym.res, RegFile.get, E.eval]
  have hs3_14 : s3.getReg .x14 = DATA_BASE + BitVec.ofNat 64 2272 := by
    simp only [hs3, SymState.toState_getReg, rdSetup2Sym.res, RegFile.get, E.eval, BinOp.eval, hs2_13]; decide
  have hs3_16 : s3.getReg .x16 = BitVec.ofNat 64 0 := by
    simp [hs3, rdSetup2Sym.res, RegFile.get, E.eval]
  have hs3_31 : s3.getReg .x31 = DATA_BASE + BitVec.ofNat 64 2616 := by
    simp only [hs3, SymState.toState_getReg, rdSetup2Sym.res, RegFile.get, E.eval, BinOp.eval, hs2_7]; decide
  -- [29..40] Stage 2 paired-increment loop (`4434` steps)
  obtain ⟨s4, hstS2, hs4pc, hs4_6, hs4r, hs4m, hs4_done⟩ :=
    rodec_inc_loop hc 403 0 0 0 (lebBytes.drop 328) (rodataBytes.drop 1040) (rodataBytes.drop 1846)
      rfl (by decide) rfl rfl rfl stage2_cert s3 hs3pc
      ((hs3r .x5 (by decide)).trans hs2_5) hs3_6 hs3_12 hs3_14 hs3_16 hs3_31
      (fun i hi => by unfold MachineState.getByte; rw [hs3m]; exact hs2_done i (by omega))
      (fun _ h1 h2 => by omega)
      (fun j _ hj2 => by unfold MachineState.getByte; rw [hs3m]; exact hs2_leb (328 + j) (by omega))
  have hs4_13 : s4.getReg .x13 = DATA_BASE + BitVec.ofNat 64 1040 :=
    (hs4r .x13 (by decide)).trans ((hs3r .x13 (by decide)).trans hs2_13)
  -- [41] `sd zero, 0(t1)` -> zero `0xfffff8..0x1000000`
  have hf41 : fetch image s4 = some (.base (.SD .x6 .x0 0#12)) := by
    rw [CodeAt.fetch_at hc 41 0x00033023#32 rfl s4 hs4pc]; rfl
  have htail_toNat : (DATA_BASE + BitVec.ofNat 64 2616).toNat = RODATA_LO + 2616 :=
    rodata_addr_toNat_full 2616 (by decide)
  have hv41 : accessValid (s4.getReg .x6 + signExtend12 0#12) 8 = true := by
    rw [hs4_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    exact accessValid_of_nat _ 8 (by rw [htail_toNat]; unfold RODATA_LO MEMORY_BYTES; decide)
      (by rw [htail_toNat]; unfold RODATA_LO; decide)
  have hst41 := Steps.of_sd hf41 hv41
  set s5 := (s4.setMem (s4.getReg .x6 + signExtend12 0#12) (s4.getReg .x0)).setPC (s4.pc + 4#64) with hs5
  have hs5pc : s5.pc = base + BitVec.ofNat 64 (4 * 42) := by
    rw [hs5, pc_setPC, hs4pc, BitVec.add_assoc]; congr 1
  have hs5r : ∀ r, s5.getReg r = s4.getReg r := fun r => by
    rw [hs5, MachineState.getReg_setPC, getReg_setMem]
  have hs5_addr : s4.getReg .x6 + signExtend12 0#12 = DATA_BASE + BitVec.ofNat 64 2616 := by
    rw [hs4_6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs5_ro : RodataAt s5 := by
    intro i hi
    have hstep : s5.getByte (DATA_BASE + BitVec.ofNat 64 i) =
        (s4.setMem (DATA_BASE + BitVec.ofNat 64 2616) 0#64).getByte (DATA_BASE + BitVec.ofNat 64 i) := by
      unfold MachineState.getByte
      rw [hs5, MachineState.getMem_setPC, hs5_addr, getReg_zero]
    rw [hstep, getByte_setMem_aligned _ _ _ (by rw [htail_toNat]; unfold RODATA_LO; decide)]
    have hi_toNat : (DATA_BASE + BitVec.ofNat 64 i).toNat = RODATA_LO + i := rodata_addr_toNat_full i hi
    by_cases hlt : i < 2616
    · rw [if_neg (by
        intro heq; have := congrArg BitVec.toNat heq
        rw [alignToDword_toNat, hi_toNat, htail_toNat] at this; unfold RODATA_LO at this; omega)]
      exact hs4_done i hlt
    · have hal : alignToDword (DATA_BASE + BitVec.ofNat 64 i) = DATA_BASE + BitVec.ofNat 64 2616 := by
        apply BitVec.eq_of_toNat_eq
        rw [alignToDword_toNat, hi_toNat, htail_toNat]; unfold RODATA_LO; omega
      rw [if_pos hal]
      have h0 : extractByte 0#64 (byteOffset (DATA_BASE + BitVec.ofNat 64 i)) = 0#8 := by simp [extractByte]
      rw [h0]
      have hz := rodata_tail8_getD (i - 2616) (by omega)
      simpa [show 2616 + (i - 2616) = i by omega] using hz.symm
  have hs5m_out : MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s4 s5 := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    rw [hs5, MachineState.getMem_setPC, hs5_addr, MachineState.getMem_setMem_ne (by
      intro heq; have := congrArg BitVec.toNat heq; rw [htail_toNat] at this
      unfold RODATA_LO at h0 this; unfold MEMORY_BYTES at h0; omega)]
  -- [42] `addi sp, a3, -1040` -> `sp = DATA_BASE`
  have hsub42 : CodeAt image (base + BitVec.ofNat 64 (4 * 42)) rdEnd := by
    simpa [rdEnd] using CodeAt.sub hc 42 1 (by decide)
  have hst42 := symRun_reloc rdEndSym rdIndepEnd hsub42 s5 hs5pc
    (by simp [Result.obligs, rdEndSym.res, Oblig.all])
  set t := rdEndSym.res.st.toState s5
    (rdEndSym.res.pc.eval s5 + ((base + BitVec.ofNat 64 (4 * 42)) - 0x1000#64)) with ht
  have htr : RegsPreserved [.x2] s5 t := SymState.regsPreserved (by decide) s5 _
  have htm : ∀ a, t.getMem a = s5.getMem a := SymState.memEq_of_nil rdMemEnd s5 _
  have hstTot := ((((hst0.trans hstS1).trans hst24).trans hstS2).trans hst41).trans hst42
  refine ⟨t, Steps.of_eq hstTot
      (by dsimp only [rdSetup1Sym.res, rdSetup2Sym.res, rdEndSym.res]; decide)
      (by dsimp only [rdSetup1Sym.res, rdSetup2Sym.res, rdEndSym.res]; decide),
    by simp only [ht, SymState.toState_pc, rdEndSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
    by rw [htr .x1 (by decide), hs5r, hs4r .x1 (by decide), hs3r .x1 (by decide),
         hs2r .x1 (by decide), hs1r .x1 (by decide)],
    by simp only [ht, SymState.toState_getReg, rdEndSym.res, RegFile.get, E.eval, BinOp.eval, hs5r, hs4_13]
       decide,
    by rw [htr .x10 (by decide), hs5r, hs4r .x10 (by decide), hs3r .x10 (by decide),
         hs2r .x10 (by decide), hs1r .x10 (by decide)],
    hs5_ro.of_getMem_eq (fun a _ => htm a),
    fun a ha => by
      have h0 := ha _ List.mem_cons_self
      rw [htm, hs5m_out a ha, hs4m a ha, hs3m,
        hs2m a (by intro r hr; simp at hr; subst hr; unfold RODATA_LO MEMORY_BYTES at h0; unfold RODATA_LO; omega),
        hs1m]⟩

private theorem codeAt_VF_rodec_body : CodeAt verifyImage 0x2918#64 CODE_rodec_body := by
  have h := CodeAt.sub codeAt_VF_rodec 0 43 (by decide)
  have he : (CODE_rodec_VF.drop 0).take 43 = CODE_rodec_body := by decide
  rw [he, show (0x2918#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x2918#64 from rfl] at h
  exact h

private theorem codeAt_SG_rodec_body : CodeAt signImage 0x3520#64 CODE_rodec_body := by
  have h := CodeAt.sub codeAt_SG_rodec 0 43 (by decide)
  have he : (CODE_rodec_SG.drop 0).take 43 = CODE_rodec_body := by decide
  rw [he, show (0x3520#64 : Word) + BitVec.ofNat 64 (4 * 0) = 0x3520#64 from rfl] at h
  exact h

/-- Verify-image unpacker (`0x2918` → `0x1ccc` `unpack_sig`), 9,239 steps/cycles. -/
theorem rodec_vf_spec (s : MachineState) (hpc : s.pc = 0x2918#64)
    (hsp : s.getReg .x2 = LEB_BASE) (hleb : LebAt s) :
    ∃ t : MachineState,
      Steps verifyImage s 9239 9239 t ∧
      t.pc = 0x1ccc#64 ∧
      t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x2 = DATA_BASE ∧
      RodataAt t ∧
      MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s t := by
  obtain ⟨u, hst, hupc, hu1, hu2, _, hro, hm⟩ := rodec_body_spec codeAt_VF_rodec_body s hpc hsp hleb
  have hf : fetch verifyImage u = some (.base (.JAL .x0 0x1ff308#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_rodec 43 0xb08ff06f#32 rfl u hupc]; rfl
  have hj := Steps.of_jal_zero hf
  refine ⟨u.setPC (u.pc + signExtend21 0x1ff308#21), hst.trans hj,
    by rw [pc_setPC, hupc]; decide,
    by rw [MachineState.getReg_setPC, hu1],
    by rw [MachineState.getReg_setPC, hu2],
    hro.setPC _,
    fun a ha => by rw [MachineState.getMem_setPC]; exact hm a ha⟩

/-- Sign-image unpacker (`0x3520` → `0x1828` `build_l3_heap`), 9,239 steps/cycles. -/
theorem rodec_sg_spec (s : MachineState) (hpc : s.pc = 0x3520#64)
    (hsp : s.getReg .x2 = LEB_BASE) (hleb : LebAt s) :
    ∃ t : MachineState,
      Steps signImage s 9239 9239 t ∧
      t.pc = 0x1828#64 ∧
      t.getReg .x1 = s.getReg .x1 ∧
      t.getReg .x2 = DATA_BASE ∧
      t.getReg .x10 = s.getReg .x10 ∧
      RodataAt t ∧
      MemEqOutside [(RODATA_LO, MEMORY_BYTES)] s t := by
  obtain ⟨u, hst, hupc, hu1, hu2, hu10, hro, hm⟩ := rodec_body_spec codeAt_SG_rodec_body s hpc hsp hleb
  have hf : fetch signImage u = some (.base (.JAL .x0 0x1fe25c#21)) := by
    rw [CodeAt.fetch_at codeAt_SG_rodec 43 0xa5cfe06f#32 rfl u hupc]; rfl
  have hj := Steps.of_jal_zero hf
  refine ⟨u.setPC (u.pc + signExtend21 0x1fe25c#21), hst.trans hj,
    by rw [pc_setPC, hupc]; decide,
    by rw [MachineState.getReg_setPC, hu1],
    by rw [MachineState.getReg_setPC, hu2],
    by rw [MachineState.getReg_setPC, hu10],
    hro.setPC _,
    fun a ha => by rw [MachineState.getMem_setPC]; exact hm a ha⟩

end ShrincsGolfCandidate.M167_2832.Machine.Rodec
