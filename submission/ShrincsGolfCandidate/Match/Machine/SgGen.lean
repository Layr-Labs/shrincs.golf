import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.Rodec

/-! The shared search-table generator from #717, adapted to the 2,760-byte scheme.
Four-byte headers contain aligned tip values, row counts, and packed radix and offset flags.
The first row keeps a full-width coefficient. All remaining rows use one halfword. -/

namespace ShrincsGolfCandidate.S2769.Machine.SgGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem Steps.of_lbu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .bu rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)

/-! ### Data facts & pure `msWords` generator -/

theorem data_length : sgData.length = 687 := by decide +kernel

/-- All 687 bytes of `sgData` sit at `SG_DB = 0xfffd50`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 687, s.getByte (BitVec.ofNat 64 (0xfffd50 + i)) = sgData.getD i 0#8

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfffd50 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfffd50#64 sgData) := by
  intro i hi
  have hlen := data_length
  have h := getByte_writeBytesAsWords_eq s 0xfffd50#64 sgData (by decide) (by rw [hlen]; decide) i (by omega)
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

/-- Number of active rows `H` for each of the 7 trees. -/
def treeHs : List Nat := [8, 9, 8, 8, 4, 5, 6]
/-- Byte offset in `msParams` where tree `t`'s 3-byte header starts (`treeOff 7 = 138`). -/
def treeOffs : List Nat := [0, 22, 46, 68, 90, 104, 120, 138]

def treeH (t : Nat) : Nat := treeHs.getD t 0
def treeOff (t : Nat) : Nat := treeOffs.getD t 0

def rowOff (t r : Nat) : Nat := treeOff t + if r = 1 then 4 else 4 + 2 * r

def rowPair (off : Nat) : Word :=
  (msParams.getD off 0#8).zeroExtend 64 ||| ((msParams.getD (off + 1) 0#8).zeroExtend 64 <<< 8)

def rowC5 (off : Nat) (first : Prop) [Decidable first] : Word :=
  if first then (msParams.getD (off + 2) 0#8).zeroExtend 64 else rowPair off &&& 15#64

def rowC2 (off : Nat) (first : Prop) [Decidable first] : Word :=
  if first then rowPair off else rowPair off >>> 4

/-- Pure RV64IM-exact computation of row `r` (`1 ≤ r ≤ H`) of tree `t` from `msParams` at `off`. -/
def genRow (t H r : Nat) (cur0 cur7 : Word) (off : Nat) : List Word × Word × Word :=
  let c5 := rowC5 off (r = 1)
  let c2 := rowC2 off (r = 1)
  let isFts : Word := BitVec.ofNat 64 t >>> 2
  let rw : Word := BitVec.ofNat 64 r
  let hw : Word := BitVec.ofNat 64 H
  let c1_48 : Word := c2 * 48#64
  let c1 : Word := if r = H then c1_48 >>> 1 else c1_48
  let sh : Word := c1 <<< (rw.toNat % 64)
  let c0 : Word := cur0 - sh
  let cur0' : Word := cur0 + sh
  let c3 : Word := (1#64 <<< ((c5 + 0xfffffffffffffffd#64).toNat % 64)) + 0xffffffffffffffff#64
  let d : Word := 1#64 <<< ((c5 + rw).toNat % 64)
  let c4 : Word := cur7 - d
  let c7 : Word := if r = 1 then c4 else cur7
  let cur7' : Word := cur7 + (if r = 1 then d else d <<< 1)
  let c6 : Word :=
    if isFts ≠ 0#64 ∧ r = H then 0x500#64
    else
      let base := ((((hw - rw) - isFts) <<< 28) + (isFts <<< 10)) + 0x200#64
      let withT := if isFts = 0#64 then base + (BitVec.ofNat 64 t <<< 12) else base
      withT - (0x10000#64 <<< (rw.toNat % 64))
  ([c0, c1, c2, c3, c4, c5, c6, c7], cur0', cur7')

/-- Accumulate `(cur0, cur7)` across rows `1 .. k` of tree `t`. -/
def rowState (t : Nat) : Nat → Word × Word
  | 0 => (0x190000#64, 0x5b8000#64)
  | k + 1 =>
    let (c0, c7) := rowState t k
    let (_, c0', c7') := genRow t (treeH t) (k + 1) c0 c7 (rowOff t (k + 1))
    (c0', c7')

/-- The 8 words generated for row `r` (`1 ≤ r ≤ treeH t`) of tree `t`. -/
def rowWords (t r : Nat) : List Word :=
  let (c0, c7) := rowState t (r - 1)
  (genRow t (treeH t) r c0 c7 (rowOff t r)).1

/-- The 4 non-zero header words generated for tree `t`. -/
def hdrWords (t : Nat) : List Word :=
  let off := treeOff t
  let tip0 : Word := rowPair off
  let R : Word := (msParams.getD (off + 3) 0#8).zeroExtend 64 &&& 127#64
  let isFts : Word := BitVec.ofNat 64 t >>> 2
  let hasOff : Word := (msParams.getD (off + 3) 0#8).zeroExtend 64 >>> 7
  [tip0, R, isFts * 7#64, hasOff]

def msWordRaw (k : Nat) : Word :=
  if k = 159 then msWords.getD 159 0 + 256#64
  else if k = 311 then msWords.getD 311 0 + 800#64
  else msWords.getD k 0

theorem treeParam_ok : ∀ t < 7,
    1 ≤ treeH t ∧ treeH t ≤ 9 ∧
    treeOff (t + 1) = treeOff t + 6 + 2 * treeH t ∧
    treeOff (t + 1) ≤ 138 ∧
    (msParams.getD (treeOff t + 2) 0#8).zeroExtend 64 = BitVec.ofNat 64 (treeH t) := by decide +kernel

theorem treeOff_7 : treeOff 7 = 138 := by decide
private theorem treeOff_even : ∀ t < 7, treeOff t % 2 = 0 := by decide +kernel

theorem slt_small : ∀ a < 16, ∀ b < 16,
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by decide

theorem hdrWords_eq : ∀ t < 7, ∀ j < 4,
    (hdrWords t).getD j 0 = msWordRaw (80 * t + j) := by decide +kernel

theorem hdrZero_eq : ∀ t < 7, ∀ j < 4,
    msWordRaw (80 * t + 4 + j) = 0#64 := by decide +kernel

theorem rowWords_eq : ∀ t < 7, ∀ r < 9, ∀ j < 8,
    (if r < treeH t then (rowWords t (r + 1)).getD j 0 else 0#64) =
      msWordRaw (80 * t + 8 * (r + 1) + j) := by decide +kernel

private theorem sgData_ms_all : ∀ i < 138, sgData.getD i 0#8 = msParams.getD i 0#8 := by decide +kernel
private theorem sgData_ms {i : Nat} (hi : i < 138) : sgData.getD i 0#8 = msParams.getD i 0#8 := sgData_ms_all i hi

/-! ### `lbu` helper & symbolic blocks at fixed PCs -/

private theorem lbu_step {s : MachineState} {rd rs1 : Reg} {off : BitVec 12} {A : Nat}
    (hrd : rd ≠ .x0)
    (hf : fetch signImage s = some (.base (.LBU rd rs1 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A)
    (hlt : A + 1 ≤ 0x1000000) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = s.pc + 4#64 ∧
      t.getReg rd = (s.getByte (BitVec.ofNat 64 A)).zeroExtend 64 ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true := by
    rw [hA]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst := Steps.of_lbu hf hv
  refine ⟨_, hst, rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

/-- The two byte addresses of an aligned halfword share a doubleword. -/
private theorem getHalfword_eq_bytes (s : MachineState) (A : Nat) (ha : A % 2 = 0)
    (hlt : A + 1 < 2 ^ 64) :
    (s.getHalfword (BitVec.ofNat 64 A)).zeroExtend 64 =
      (s.getByte (BitVec.ofNat 64 A)).zeroExtend 64 |||
        ((s.getByte (BitVec.ofNat 64 (A + 1))).zeroExtend 64 <<< 8) := by
  have hx : (BitVec.ofNat 64 A).toNat = A := bv_ofNat_toNat_of_lt (by omega)
  have hy : (BitVec.ofNat 64 (A + 1)).toNat = A + 1 := bv_ofNat_toNat_of_lt hlt
  have hw : alignToDword (BitVec.ofNat 64 (A + 1)) = alignToDword (BitVec.ofNat 64 A) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, alignToDword_toNat, hx, hy]
    omega
  have hcases : A % 8 = 0 ∨ A % 8 = 2 ∨ A % 8 = 4 ∨ A % 8 = 6 := by omega
  unfold MachineState.getHalfword MachineState.getByte
  rw [hw, byteOffset_eq, byteOffset_eq, hx, hy, Nat.add_mod]
  generalize s.getMem (alignToDword (BitVec.ofNat 64 A)) = w
  rcases hcases with h | h | h | h <;> rw [h] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [extractHalfword, extractByte, BitVec.zeroExtend_eq_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  all_goals
    by_cases h₁ : i < 8
    · simp [hi, h₁, show i < 16 by omega]
    · by_cases h₂ : i < 16
      · simp [hi, h₁, h₂, show i - 8 < 8 by omega, show i - 8 < 64 by omega]
        all_goals congr 1 <;> omega
      · simp [hi, h₁, h₂, show ¬ i - 8 < 8 by omega]

private theorem lhu_step {s : MachineState} {rd rs1 : Reg} {off : BitVec 12} {A : Nat}
    (hrd : rd ≠ .x0)
    (hf : fetch signImage s = some (.base (.LHU rd rs1 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A)
    (ha : A % 2 = 0) (hlt : A + 2 ≤ 0x1000000) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = s.pc + 4#64 ∧
      t.getReg rd = ((s.getByte (BitVec.ofNat 64 A)).zeroExtend 64 |||
        ((s.getByte (BitVec.ofNat 64 (A + 1))).zeroExtend 64 <<< 8)) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true := by
    rw [hA]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rwa [bv_ofNat_toNat_of_lt (by omega)]
  have hs : ordinaryStep s (.base (.LHU rd rs1 off)) =
      some ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .hu rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, Steps.step hf hs (Steps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA, getHalfword_eq_bytes s A ha (by omega)]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

abbrev SG_PC_sg_gen_a : Word := SG_PC_sg_mt_boot
def CODE_sg_gen_a : List (BitVec 32) := CODE_SG_mt_boot.take 76
theorem codeAt_SG_sg_gen_a : CodeAt signImage SG_PC_sg_gen_a CODE_sg_gen_a := by
  exact CodeAt.sub codeAt_SG_sg_mt_boot 0 76 (by decide)

private def saBlk (i n : Nat) : List (BitVec 32) := (CODE_sg_gen_a.drop i).take n

private theorem codeAt_sa (i n : Nat) (h : i + n ≤ 76) :
    CodeAt signImage (SG_PC_sg_gen_a + BitVec.ofNat 64 (4 * i)) (saBlk i n) :=
  CodeAt.sub codeAt_SG_sg_gen_a i n h

shrincs_block symInit    := symRun {} (saBlk 0 6)   0x354c#64 7
shrincs_block symHdr     := symRun {} (saBlk 9 13)  0x3570#64 15
shrincs_block symR1      := symRun {} (saBlk 30 3)  0x35c4#64 4
shrincs_block symLast    := symRun {} (saBlk 33 1)  0x35d0#64 2
shrincs_block symR2      := symRun {} (saBlk 34 11) 0x35d4#64 12
shrincs_block symRgt1    := symRun {} (saBlk 45 2)  0x3600#64 3
shrincs_block symR3      := symRun {} (saBlk 47 3)  0x3608#64 4
shrincs_block symFtsChk  := symRun {} (saBlk 50 1)  0x3614#64 2
shrincs_block symFtsLast := symRun {} (saBlk 51 2)  0x3618#64 3
shrincs_block symC6Com   := symRun {} (saBlk 53 5)  0x3620#64 6
shrincs_block symC6Fts   := symRun {} (saBlk 58 1)  0x3634#64 2
shrincs_block symC6Sub1  := symRun {} (saBlk 59 2)  0x3638#64 3
shrincs_block symC6Sub2  := symRun {} (saBlk 61 1)  0x3640#64 2
shrincs_block symStore   := symRun {} (saBlk 62 11) 0x3644#64 12
shrincs_block symNextTr  := symRun {} (saBlk 73 3)  0x3670#64 4

private theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

private theorem eq_ofNat_add_iff {base a b : Nat} (ha : base + a < 2 ^ 64) (hb : base + b < 2 ^ 64) :
    (BitVec.ofNat 64 (base + a) = BitVec.ofNat 64 (base + b)) ↔ a = b := by
  constructor
  · intro h; have h2 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2; omega
  · intro h; subst h; rfl

private theorem eq_ofNat_add_zero_iff {base a : Nat} (ha : base + a < 2 ^ 64) :
    (BitVec.ofNat 64 (base + a) = BitVec.ofNat 64 base) ↔ a = 0 := by
  simpa using eq_ofNat_add_iff (base := base) (a := a) (b := 0) ha (by omega)

private theorem addr_accessValid (A : Nat) (hlt : A + 8 ≤ 0x1000000) (h8 : A % 8 = 0) :
    accessValid (BitVec.ofNat 64 A) 8 = true := by
  apply accessValid_of_nat
  · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8

shrincs_block symRowBranch := symRun {} (saBlk 23 1) 0x35a8#64 2
shrincs_block symRowSmall  := symRun {} (saBlk 27 3) 0x35b8#64 4
shrincs_block symRowFirst  := symRun {} (saBlk 25 2) 0x35b0#64 3

private theorem row_load (t r : Nat) (ht : t < 7) (hr : 1 ≤ r) (hrH : r ≤ treeH t)
    (s : MachineState) (hpc : s.pc = 0x35a4#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + rowOff t r))
    (ha7 : s.getReg .x17 = 1#64) (hs9 : s.getReg .x25 = BitVec.ofNat 64 r) (hdata : LebAt s) :
    ∃ u k, k ≤ 6 ∧ Steps signImage s k k u ∧ u.pc = 0x35c4#64 ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + rowOff t (r + 1)) ∧
      u.getReg .x26 = rowC5 (rowOff t r) (r = 1) ∧ u.getReg .x30 = rowC2 (rowOff t r) (r = 1) ∧
      (∀ reg, reg ∉ [Reg.x2, .x26, .x30] → u.getReg reg = s.getReg reg) ∧
      (∀ a, u.getMem a = s.getMem a) := by
  have htp := treeParam_ok t ht
  have hal := treeOff_even t ht
  set off := rowOff t r with hoff
  have hal' : (0xfffd50 + off) % 2 = 0 := by unfold rowOff at hoff; split at hoff <;> omega
  have hbound : off + (if r = 1 then 4 else 2) ≤ 138 := by
    subst off
    unfold rowOff
    split <;> omega
  obtain ⟨x, hx, px, rx, rxne, mx⟩ := lhu_step (rd := .x30) (rs1 := .x2) (off := 0#12) (A := 0xfffd50 + off)
    (by decide)
    (by rw [CodeAt.fetch_at codeAt_SG_sg_gen_a 22 0x00015f03#32 rfl s (by rw [hpc]; rfl)]; rfl)
    (by rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero])
    hal' (by by_cases he : r = 1 <;> (try rw [if_pos he] at hbound) <;> (try rw [if_neg he] at hbound) <;> omega)
  have hxs : x.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + off) := (rxne .x2 (by decide)).trans hsp
  have r30 : x.getReg .x30 = rowPair off := by
    rw [rx, show 0xfffd50 + off + 1 = 0xfffd50 + (off + 1) by omega,
      hdata off (by by_cases he : r = 1 <;> (try rw [if_pos he] at hbound) <;> (try rw [if_neg he] at hbound) <;> omega),
      hdata (off+1) (by by_cases he : r = 1 <;> (try rw [if_pos he] at hbound) <;> (try rw [if_neg he] at hbound) <;> omega),
      sgData_ms (by by_cases he : r = 1 <;> (try rw [if_pos he] at hbound) <;> (try rw [if_neg he] at hbound) <;> omega),
      sgData_ms (by by_cases he : r = 1 <;> (try rw [if_pos he] at hbound) <;> (try rw [if_neg he] at hbound) <;> omega), rowPair]
  have hb := symRun_sound symRowBranch (codeAt_sa 23 1 (by decide)) x (by rw [px, hpc]; rfl) trivial
  let v := symRowBranch.res.toState x
  have hv : ∀ reg, v.getReg reg = x.getReg reg := fun reg =>
    (SymState.regsPreserved (clob := []) (by decide : regFilePreserved [] symRowBranch.res.st.regs = true) x _) reg (by simp)
  have hmemv : ∀ a, v.getMem a = s.getMem a := fun a => mx a
  have vp : v.pc = if r = 1 then 0x35ac#64 else 0x35b8#64 := by
    change (if x.getReg .x25 != x.getReg .x17 then 0x35b8#64 else 0x35ac#64) = _
    rw [rxne .x25 (by decide), rxne .x17 (by decide), hs9, ha7]
    by_cases he : r = 1
    · subst r; decide
    · have hn : (BitVec.ofNat 64 r : Word) ≠ 1#64 := by
        intro h; have hn := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at hn; exact he hn
      rw [bne_iff_ne.mpr hn]; simp [he]
  by_cases he : r = 1
  · rw [if_pos he] at hbound
    obtain ⟨y, hy, py, ry, ryne, my⟩ := lbu_step (rd := .x26) (rs1 := .x2) (off := 2#12) (A := 0xfffd50 + (off + 2))
      (by decide)
      (by rw [CodeAt.fetch_at codeAt_SG_sg_gen_a 24 0x00214d03#32 rfl v (by rw [vp, if_pos he]; rfl)]; rfl)
      (by rw [hv .x2, hxs, show signExtend12 2#12 = 2#64 from rfl, bv_ofNat_add]; congr 1)
      (by omega)
    have hz := symRun_sound symRowFirst (codeAt_sa 25 2 (by decide)) y (by rw [py, vp, if_pos he]; rfl) trivial
    let u := symRowFirst.res.toState y
    refine ⟨u, 5, by decide, (((hx.trans hb).trans hy).trans hz), rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change y.getReg .x2 + 4#64 = _
      rw [ryne .x2 (by decide), hv .x2, hxs, bv_ofNat_add, hoff]
      congr 1
      unfold rowOff
      rw [if_pos he, if_neg (by omega)]
      omega
    · change y.getReg .x26 = _
      rw [ry, getByte_of_memEq hmemv,
        hdata (off + 2) (by omega), sgData_ms (by omega), rowC5, if_pos he]
    · change y.getReg .x30 = _
      rw [ryne .x30 (by decide), hv .x30, r30, rowC2, if_pos he]
    · intro reg h
      have h2 : reg ≠ .x2 := fun e => h (by simp [e])
      have h26 : reg ≠ .x26 := fun e => h (by simp [e])
      have h30 : reg ≠ .x30 := fun e => h (by simp [e])
      have hr := SymState.regsPreserved (clob := [.x2])
        (by decide : regFilePreserved [.x2] symRowFirst.res.st.regs = true) y u.pc
      exact (hr reg (by simpa using h2)).trans ((ryne reg h26).trans ((hv reg).trans (rxne reg h30)))
    · intro a
      exact (my a).trans (hmemv a)
  · rw [if_neg he] at hbound
    have hz := symRun_sound symRowSmall (codeAt_sa 27 3 (by decide)) v (by rw [vp, if_neg he]) trivial
    let u := symRowSmall.res.toState v
    refine ⟨u, 5, by decide, ((hx.trans hb).trans hz), rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change v.getReg .x2 + 2#64 = _
      rw [hv .x2, hxs, bv_ofNat_add, hoff]
      congr 1
      unfold rowOff
      rw [if_neg he, if_neg (by omega)]
      omega
    · change v.getReg .x30 &&& 15#64 = _
      rw [hv .x30, r30, rowC5, if_neg he]
    · change v.getReg .x30 >>> 4 = _
      rw [hv .x30, r30, rowC2, if_neg he]
    · intro reg h
      have h2 : reg ≠ .x2 := fun e => h (by simp [e])
      have h26 : reg ≠ .x26 := fun e => h (by simp [e])
      have h30 : reg ≠ .x30 := fun e => h (by simp [e])
      have hr := SymState.regsPreserved (clob := [.x2, .x26, .x30])
        (by decide : regFilePreserved [.x2, .x26, .x30] symRowSmall.res.st.regs = true) v u.pc
      exact (hr reg h).trans ((hv reg).trans (rxne reg h30))
    · intro a
      exact hmemv a

set_option maxHeartbeats 1200000 in
private theorem row_step (t r : Nat) (ht : t < 7) (hr1 : 1 ≤ r) (hrH : r ≤ treeH t)
    (s : MachineState) (hpc : s.pc = 0x35a4#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + rowOff t r))
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t))
    (ht2 : s.getReg .x7 = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * r))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 t)
    (ha5 : s.getReg .x15 = 7#64)
    (ha6 : s.getReg .x16 = 0x10000#64)
    (ha7 : s.getReg .x17 = 1#64)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 (treeH t))
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 t >>> 2)
    (hs7 : s.getReg .x23 = (rowState t (r - 1)).1)
    (hs8 : s.getReg .x24 = (rowState t (r - 1)).2)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 r)
    (hs11 : s.getReg .x27 = 0xffe7f0#64)
    (hdata : LebAt s) :
    ∃ u k cyc, k ≤ 65 ∧ cyc ≤ 70 ∧ Steps signImage s k cyc u ∧
      u.pc = (if r < treeH t then 0x35a4#64 else 0x3670#64) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + rowOff t (r + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
      u.getReg .x7 = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * (r + 1)) ∧
      u.getReg .x8 = BitVec.ofNat 64 t ∧
      u.getReg .x15 = 7#64 ∧
      u.getReg .x16 = 0x10000#64 ∧
      u.getReg .x17 = 1#64 ∧
      u.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧
      u.getReg .x21 = BitVec.ofNat 64 t >>> 2 ∧
      u.getReg .x23 = (rowState t r).1 ∧
      u.getReg .x24 = (rowState t r).2 ∧
      u.getReg .x25 = BitVec.ofNat 64 (r + 1) ∧
      u.getReg .x27 = 0xffe7f0#64 ∧
      (∀ j < 8, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * r + 8 * j)) = (rowWords t r).getD j 0) ∧
      (∀ a : Word, a.toNat < 0xffe7f0 + 640 * t + 64 * r ∨ 0xffe7f0 + 640 * t + 64 * (r + 1) ≤ a.toNat →
        u.getMem a = s.getMem a) := by
  have hH : treeH t ≤ 9 := (treeParam_ok t ht).2.1
  have hr9 : r ≤ 9 := le_trans hrH hH
  set off := rowOff t r
  set rowA := 0xffe7f0 + 640 * t + 64 * r
  set cur0 := (rowState t (r - 1)).1
  set cur7 := (rowState t (r - 1)).2
  set c5w := rowC5 off (r = 1)
  set c2w := rowC2 off (r = 1)
  obtain ⟨s3, kL, hkL, stL, p3', s3_2, s3_26, s3_30, s3_reg, s3_mem⟩ :=
    row_load t r ht hr1 hrH s hpc hsp ha7 hs9 hdata
  have stR1 := symRun_sound symR1 (codeAt_sa 30 3 (by decide)) s3 p3' trivial
  set s4 := symR1.res.toState s3 with hs4_def
  set c1w : Word := if r = treeH t then (c2w * 48#64) >>> 1 else c2w * 48#64
  have h5_ex : ∃ s5 k5 cyc5, k5 ≤ 10 ∧ cyc5 ≤ 13 ∧ Steps signImage s k5 cyc5 s5 ∧
      s5.pc = 0x35d4#64 ∧
      s5.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + rowOff t (r + 1)) ∧
      s5.getReg .x5 = c1w ∧
      s5.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
      s5.getReg .x7 = BitVec.ofNat 64 rowA ∧
      s5.getReg .x8 = BitVec.ofNat 64 t ∧
      s5.getReg .x15 = 7#64 ∧
      s5.getReg .x16 = 0x10000#64 ∧
      s5.getReg .x17 = 1#64 ∧
      s5.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧
      s5.getReg .x21 = BitVec.ofNat 64 t >>> 2 ∧
      s5.getReg .x23 = cur0 ∧
      s5.getReg .x24 = cur7 ∧
      s5.getReg .x25 = BitVec.ofNat 64 r ∧
      s5.getReg .x26 = c5w ∧
      s5.getReg .x27 = 0xffe7f0#64 ∧
      s5.getReg .x30 = c2w ∧
      (∀ a, s5.getMem a = s.getMem a) := by
    have s4_2 : s4.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + rowOff t (r + 1)) := s3_2
    have s4_30 : s4.getReg .x30 = c2w := s3_30
    have s4_5 : s4.getReg .x5 = c2w * 48#64 := by
      change s3.getReg .x30 * 48#64 = _
      rw [s3_30]
    have s4_pc : s4.pc = if s3.getReg .x25 != s3.getReg .x20 then 0x35d4#64 else 0x35d0#64 := rfl
    rw [s3_reg .x25 (by decide), s3_reg .x20 (by decide), hs9, hs4] at s4_pc
    have hneq_eq : (BitVec.ofNat 64 r != BitVec.ofNat 64 (treeH t)) = decide (r ≠ treeH t) := by
      by_cases hc : r = treeH t
      · subst hc; simp
      · rw [decide_eq_true hc, bne_iff_ne]; exact ofNat_ne hc (by omega) (by omega)
    rw [hneq_eq] at s4_pc
    by_cases hlast : r = treeH t
    · rw [if_neg (by simp [hlast])] at s4_pc
      have stLast := symRun_sound symLast (codeAt_sa 33 1 (by decide)) s4 s4_pc trivial
      refine ⟨symLast.res.toState s4, _, _, by simp [symR1.res, symLast.res]; omega, by simp [symR1.res, symLast.res]; omega,
        (stL.trans stR1).trans stLast, rfl, s4_2, ?_,
        (s3_reg .x6 (by decide)).trans ht1, (s3_reg .x7 (by decide)).trans ht2, (s3_reg .x8 (by decide)).trans hs0,
        (s3_reg .x15 (by decide)).trans ha5, (s3_reg .x16 (by decide)).trans ha6, (s3_reg .x17 (by decide)).trans ha7, (s3_reg .x20 (by decide)).trans hs4,
        (s3_reg .x21 (by decide)).trans hs5, (s3_reg .x23 (by decide)).trans hs7, (s3_reg .x24 (by decide)).trans hs8,
        (s3_reg .x25 (by decide)).trans hs9, s3_26, (s3_reg .x27 (by decide)).trans hs11, s4_30, s3_mem⟩
      rw [Result.toState, SymState.toState_getReg]
      simp only [symLast.res, RegFile.get, E.eval, BinOp.eval, s4_5, c1w, hlast, ↓reduceIte]; rfl
    · rw [if_pos (by simp [hlast])] at s4_pc
      refine ⟨s4, _, _, by simp [symR1.res]; omega, by simp [symR1.res]; omega,
        stL.trans stR1, s4_pc, s4_2, ?_,
        (s3_reg .x6 (by decide)).trans ht1, (s3_reg .x7 (by decide)).trans ht2, (s3_reg .x8 (by decide)).trans hs0,
        (s3_reg .x15 (by decide)).trans ha5, (s3_reg .x16 (by decide)).trans ha6, (s3_reg .x17 (by decide)).trans ha7, (s3_reg .x20 (by decide)).trans hs4,
        (s3_reg .x21 (by decide)).trans hs5, (s3_reg .x23 (by decide)).trans hs7, (s3_reg .x24 (by decide)).trans hs8,
        (s3_reg .x25 (by decide)).trans hs9, s3_26, (s3_reg .x27 (by decide)).trans hs11, s4_30, s3_mem⟩
      rw [s4_5]; simp [c1w, hlast]
  obtain ⟨s5, k5, cyc5, hk5, hc5, st5, p5, r5_2, r5_5, r5_6, r5_7, r5_8, r5_15, r5_16, r5_17, r5_20, r5_21, r5_23, r5_24, r5_25, r5_26, r5_27, r5_30, m5⟩ := h5_ex
  -- Block R2 (`0x35e0..0x360c`) + `r != 1` branch -> `s6` at `0x3614`
  have stR2 := symRun_sound symR2 (codeAt_sa 34 11 (by decide)) s5 p5 trivial
  set s5b := symR2.res.toState s5 with hs5b
  set sh : Word := c1w <<< ((BitVec.ofNat 64 r).toNat % 64)
  set c0w : Word := cur0 - sh
  set cur0' : Word := cur0 + sh
  set c3w : Word := (1#64 <<< ((c5w + 0xfffffffffffffffd#64).toNat % 64)) + 0xffffffffffffffff#64
  set dw : Word := 1#64 <<< ((c5w + BitVec.ofNat 64 r).toNat % 64)
  set c4w : Word := cur7 - dw
  set c7w : Word := if r = 1 then c4w else cur7
  set d_upd : Word := if r = 1 then dw else dw <<< 1
  have h6_ex : ∃ s6 k6 cyc6, k6 ≤ 23 ∧ cyc6 ≤ 26 ∧ Steps signImage s k6 cyc6 s6 ∧
      s6.pc = 0x3608#64 ∧
      s6.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + rowOff t (r + 1)) ∧
      s6.getReg .x5 = c1w ∧ s6.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
      s6.getReg .x7 = BitVec.ofNat 64 rowA ∧ s6.getReg .x8 = BitVec.ofNat 64 t ∧
      s6.getReg .x10 = c0w ∧ s6.getReg .x11 = c3w ∧ s6.getReg .x12 = c4w ∧ s6.getReg .x13 = c7w ∧
      s6.getReg .x15 = 7#64 ∧ s6.getReg .x16 = 0x10000#64 ∧ s6.getReg .x17 = 1#64 ∧
      s6.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧ s6.getReg .x21 = BitVec.ofNat 64 t >>> 2 ∧
      s6.getReg .x23 = cur0' ∧ s6.getReg .x24 = cur7 ∧ s6.getReg .x25 = BitVec.ofNat 64 r ∧
      s6.getReg .x26 = c5w ∧ s6.getReg .x27 = 0xffe7f0#64 ∧ s6.getReg .x30 = c2w ∧
      s6.getReg .x31 = d_upd ∧ (∀ a, s6.getMem a = s.getMem a) := by
    have s5b_10 : s5b.getReg .x10 = c0w := by
      rw [hs5b, Result.toState, SymState.toState_getReg]
      simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_23, r5_5, r5_25]; rfl
    have s5b_23 : s5b.getReg .x23 = cur0' := by
      rw [hs5b, Result.toState, SymState.toState_getReg]
      simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_23, r5_5, r5_25]; rfl
    have s5b_11 : s5b.getReg .x11 = c3w := by
      rw [hs5b, Result.toState, SymState.toState_getReg]
      simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_17, r5_26]; rfl
    have s5b_31 : s5b.getReg .x31 = dw := by
      rw [hs5b, Result.toState, SymState.toState_getReg]
      simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_17, r5_26, r5_25]; rfl
    have s5b_12 : s5b.getReg .x12 = c4w := by
      rw [hs5b, Result.toState, SymState.toState_getReg]
      simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_24, r5_17, r5_26, r5_25]; rfl
    have s5b_13 : s5b.getReg .x13 = c4w := by
      rw [hs5b, Result.toState, SymState.toState_getReg]
      simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_24, r5_17, r5_26, r5_25]; rfl
    have s5b_pc : s5b.pc = if s5.getReg .x25 == s5.getReg .x17 then 0x3608#64 else 0x3600#64 := rfl
    rw [r5_25, r5_17] at s5b_pc
    by_cases hr1' : r = 1
    · rw [hr1', show (BitVec.ofNat 64 1 == 1#64) = true from by decide, if_pos rfl] at s5b_pc
      refine ⟨s5b, _, _, by simp [symR2.res]; omega,
        by simp [symR2.res]; omega, st5.trans stR2, s5b_pc,
        r5_2, r5_5, r5_6, r5_7, r5_8, s5b_10, s5b_11, s5b_12, ?_, r5_15, r5_16, r5_17, r5_20, r5_21,
        s5b_23, r5_24, r5_25, r5_26, r5_27, r5_30, ?_, m5⟩
      · show s5b.getReg .x13 = c7w
        rw [s5b_13]; simp [c7w, hr1']
      · show s5b.getReg .x31 = d_upd
        rw [s5b_31]; simp [d_upd, hr1']
    · have hne1 : (BitVec.ofNat 64 r == 1#64) = false := by
        rw [beq_false_of_ne]; exact ofNat_ne hr1' (by omega) (by decide)
      rw [hne1, if_neg (by decide)] at s5b_pc
      have stGt := symRun_sound symRgt1 (codeAt_sa 45 2 (by decide)) s5b s5b_pc trivial
      refine ⟨symRgt1.res.toState s5b, _, _, by simp [symR2.res, symRgt1.res]; omega,
        by simp [symR2.res, symRgt1.res]; omega, (st5.trans stR2).trans stGt, rfl,
        r5_2, r5_5, r5_6, r5_7, r5_8, s5b_10, s5b_11, s5b_12, ?_, r5_15, r5_16, r5_17, r5_20, r5_21,
        s5b_23, r5_24, r5_25, r5_26, r5_27, r5_30, ?_, m5⟩
      · rw [Result.toState, SymState.toState_getReg]
        simp only [symRgt1.res, RegFile.get, E.eval, BinOp.eval, c7w, hr1', ↓reduceIte]; exact r5_24
      · rw [Result.toState, SymState.toState_getReg]
        simp only [symRgt1.res, RegFile.get, E.eval, BinOp.eval, s5b_31, d_upd, hr1', ↓reduceIte]; rfl
  obtain ⟨s6, k6, cyc6, hk6, hc6, st6, p6, r6_2, r6_5, r6_6, r6_7, r6_8, r6_10, r6_11, r6_12, r6_13,
    r6_15, r6_16, r6_17, r6_20, r6_21, r6_23, r6_24, r6_25, r6_26, r6_27, r6_30, r6_31, m6⟩ := h6_ex
  -- Block R3 (`0x3614`) + `c6` computation -> `s7` at `0x3650` (`store_row`)
  have stR3 := symRun_sound symR3 (codeAt_sa 47 3 (by decide)) s6 p6 trivial
  set s6b := symR3.res.toState s6 with hs6b
  set cur7' : Word := cur7 + d_upd
  set isFts : Word := BitVec.ofNat 64 t >>> 2
  set c6w : Word :=
    if isFts ≠ 0#64 ∧ r = treeH t then 0x500#64
    else
      let base := ((((BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r) - isFts) <<< 28) + (isFts <<< 10)) + 0x200#64
      let withT := if isFts = 0#64 then base + (BitVec.ofNat 64 t <<< 12) else base
      withT - (0x10000#64 <<< ((BitVec.ofNat 64 r).toNat % 64))
  have h7_ex : ∃ s7 k7 cyc7, k7 ≤ 52 ∧ cyc7 ≤ 57 ∧ Steps signImage s k7 cyc7 s7 ∧
      s7.pc = 0x3644#64 ∧
      s7.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + rowOff t (r + 1)) ∧
      s7.getReg .x5 = c1w ∧ s7.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
      s7.getReg .x7 = BitVec.ofNat 64 rowA ∧ s7.getReg .x8 = BitVec.ofNat 64 t ∧
      s7.getReg .x10 = c0w ∧ s7.getReg .x11 = c3w ∧ s7.getReg .x12 = c4w ∧
      s7.getReg .x13 = c7w ∧ s7.getReg .x14 = c6w ∧
      s7.getReg .x15 = 7#64 ∧ s7.getReg .x16 = 0x10000#64 ∧ s7.getReg .x17 = 1#64 ∧
      s7.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧ s7.getReg .x21 = isFts ∧
      s7.getReg .x23 = cur0' ∧ s7.getReg .x24 = cur7' ∧ s7.getReg .x25 = BitVec.ofNat 64 r ∧
      s7.getReg .x26 = c5w ∧ s7.getReg .x27 = 0xffe7f0#64 ∧ s7.getReg .x30 = c2w ∧
      (∀ a, s7.getMem a = s.getMem a) := by
    have s6b_24 : s6b.getReg .x24 = cur7' := by
      rw [hs6b, Result.toState, SymState.toState_getReg]
      simp only [symR3.res, RegFile.get, E.eval, BinOp.eval, r6_24, r6_31]; rfl
    have s6b_14 : s6b.getReg .x14 = BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r := by
      rw [hs6b, Result.toState, SymState.toState_getReg]
      simp only [symR3.res, RegFile.get, E.eval, BinOp.eval, r6_20, r6_25]
    have s6b_pc : s6b.pc = if s6.getReg .x21 == 0#64 then 0x3620#64 else 0x3614#64 := rfl
    rw [r6_21] at s6b_pc
    have from_com : ∀ (u0 : MachineState) (ku cu : Nat),
        ku ≤ 30 → cu ≤ 34 → Steps signImage s ku cu u0 → u0.pc = 0x3620#64 →
        ¬ (isFts ≠ 0#64 ∧ r = treeH t) →
        u0.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + rowOff t (r + 1)) →
        u0.getReg .x5 = c1w → u0.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) →
        u0.getReg .x7 = BitVec.ofNat 64 rowA → u0.getReg .x8 = BitVec.ofNat 64 t →
        u0.getReg .x10 = c0w → u0.getReg .x11 = c3w → u0.getReg .x12 = c4w →
        u0.getReg .x13 = c7w → u0.getReg .x14 = BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r →
        u0.getReg .x15 = 7#64 → u0.getReg .x16 = 0x10000#64 → u0.getReg .x17 = 1#64 →
        u0.getReg .x20 = BitVec.ofNat 64 (treeH t) → u0.getReg .x21 = isFts →
        u0.getReg .x23 = cur0' → u0.getReg .x24 = cur7' → u0.getReg .x25 = BitVec.ofNat 64 r →
        u0.getReg .x26 = c5w → u0.getReg .x27 = 0xffe7f0#64 → u0.getReg .x30 = c2w →
        (∀ a, u0.getMem a = s.getMem a) →
        ∃ s7 k7 cyc7, k7 ≤ 52 ∧ cyc7 ≤ 57 ∧ Steps signImage s k7 cyc7 s7 ∧
          s7.pc = 0x3644#64 ∧
          s7.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + rowOff t (r + 1)) ∧
          s7.getReg .x5 = c1w ∧ s7.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
          s7.getReg .x7 = BitVec.ofNat 64 rowA ∧ s7.getReg .x8 = BitVec.ofNat 64 t ∧
          s7.getReg .x10 = c0w ∧ s7.getReg .x11 = c3w ∧ s7.getReg .x12 = c4w ∧
          s7.getReg .x13 = c7w ∧ s7.getReg .x14 = c6w ∧
          s7.getReg .x15 = 7#64 ∧ s7.getReg .x16 = 0x10000#64 ∧ s7.getReg .x17 = 1#64 ∧
          s7.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧ s7.getReg .x21 = isFts ∧
          s7.getReg .x23 = cur0' ∧ s7.getReg .x24 = cur7' ∧ s7.getReg .x25 = BitVec.ofNat 64 r ∧
          s7.getReg .x26 = c5w ∧ s7.getReg .x27 = 0xffe7f0#64 ∧ s7.getReg .x30 = c2w ∧
          (∀ a, s7.getMem a = s.getMem a) := by
      intro u0 ku cu hku hcu stu0 pu0 hnot u2 u5 u6 u7 u8 u10 u11 u12 u13 u14 u15 u16 u17 u20 u21 u23 u24 u25 u26 u27 u30 um
      have stCom := symRun_sound symC6Com (codeAt_sa 53 5 (by decide)) u0 pu0 trivial
      set u1 := symC6Com.res.toState u0 with hu1
      set base0 : Word := (((BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r) - isFts) <<< 28) + 0x200#64
      have u1_14 : u1.getReg .x14 = base0 := by
        rw [hu1, Result.toState, SymState.toState_getReg]
        simp only [symC6Com.res, RegFile.get, E.eval, BinOp.eval, u14, u21]; rfl
      have u1_31 : u1.getReg .x31 = BitVec.ofNat 64 t <<< 12 := by
        rw [hu1, Result.toState, SymState.toState_getReg]
        simp only [symC6Com.res, RegFile.get, E.eval, BinOp.eval, u8]; rfl
      have u1_pc : u1.pc = if u0.getReg .x21 == 0#64 then 0x3638#64 else 0x3634#64 := rfl
      rw [u21] at u1_pc
      have finish_sub : ∀ (u2' : MachineState) (ku2 cu2 : Nat),
          ku2 ≤ 40 → cu2 ≤ 44 → Steps signImage s ku2 cu2 u2' → u2'.pc = 0x3638#64 →
          u2'.getReg .x14 = base0 →
          u2'.getReg .x31 = (if isFts = 0#64 then BitVec.ofNat 64 t <<< 12 else 0x400#64) →
          u2'.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + rowOff t (r + 1)) →
          u2'.getReg .x5 = c1w → u2'.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) →
          u2'.getReg .x7 = BitVec.ofNat 64 rowA → u2'.getReg .x8 = BitVec.ofNat 64 t →
          u2'.getReg .x10 = c0w → u2'.getReg .x11 = c3w → u2'.getReg .x12 = c4w →
          u2'.getReg .x13 = c7w → u2'.getReg .x15 = 7#64 → u2'.getReg .x16 = 0x10000#64 → u2'.getReg .x17 = 1#64 →
          u2'.getReg .x20 = BitVec.ofNat 64 (treeH t) → u2'.getReg .x21 = isFts →
          u2'.getReg .x23 = cur0' → u2'.getReg .x24 = cur7' → u2'.getReg .x25 = BitVec.ofNat 64 r →
          u2'.getReg .x26 = c5w → u2'.getReg .x27 = 0xffe7f0#64 → u2'.getReg .x30 = c2w →
          (∀ a, u2'.getMem a = s.getMem a) →
          ∃ s7 k7 cyc7, k7 ≤ 52 ∧ cyc7 ≤ 57 ∧ Steps signImage s k7 cyc7 s7 ∧
            s7.pc = 0x3644#64 ∧
            s7.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + rowOff t (r + 1)) ∧
            s7.getReg .x5 = c1w ∧ s7.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
            s7.getReg .x7 = BitVec.ofNat 64 rowA ∧ s7.getReg .x8 = BitVec.ofNat 64 t ∧
            s7.getReg .x10 = c0w ∧ s7.getReg .x11 = c3w ∧ s7.getReg .x12 = c4w ∧
            s7.getReg .x13 = c7w ∧ s7.getReg .x14 = c6w ∧
            s7.getReg .x15 = 7#64 ∧ s7.getReg .x16 = 0x10000#64 ∧ s7.getReg .x17 = 1#64 ∧
            s7.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧ s7.getReg .x21 = isFts ∧
            s7.getReg .x23 = cur0' ∧ s7.getReg .x24 = cur7' ∧ s7.getReg .x25 = BitVec.ofNat 64 r ∧
            s7.getReg .x26 = c5w ∧ s7.getReg .x27 = 0xffe7f0#64 ∧ s7.getReg .x30 = c2w ∧
            (∀ a, s7.getMem a = s.getMem a) := by
        intro u2' ku2 cu2 hku2 hcu2 stu2 pu2 w14 w31 w2 w5 w6 w7 w8 w10 w11 w12 w13 w15 w16 w17 w20 w21 w23 w24 w25 w26 w27 w30 wm
        have stS1 := symRun_sound symC6Sub1 (codeAt_sa 59 2 (by decide)) u2' pu2 trivial
        set u3 := symC6Sub1.res.toState u2' with hu3
        have stS2 := symRun_sound symC6Sub2 (codeAt_sa 61 1 (by decide)) u3 rfl trivial
        refine ⟨symC6Sub2.res.toState u3, _, _, by simp [symC6Sub1.res, symC6Sub2.res]; omega,
          by simp [symC6Sub1.res, symC6Sub2.res]; omega, (stu2.trans stS1).trans stS2, rfl,
          w2, w5, w6, w7, w8, w10, w11, w12, w13, ?_, w15, w16, w17, w20, w21, w23, w24, w25, w26, w27, w30, wm⟩
        have u3_31 : u3.getReg .x31 = 0x10000#64 <<< ((BitVec.ofNat 64 r).toNat % 64) := by
          rw [hu3, Result.toState, SymState.toState_getReg]
          simp only [symC6Sub1.res, RegFile.get, E.eval, BinOp.eval, w16, w25]
        have u3_14 : u3.getReg .x14 = base0 + (if isFts = 0#64 then BitVec.ofNat 64 t <<< 12 else 0x400#64) := by
          rw [hu3, Result.toState, SymState.toState_getReg]
          simp only [symC6Sub1.res, RegFile.get, E.eval, BinOp.eval, w14, w31]
        have hbase_eq : base0 + (if isFts = 0#64 then BitVec.ofNat 64 t <<< 12 else 0x400#64) =
            (if isFts = 0#64 then
              ((((BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r) - isFts) <<< 28) + (isFts <<< 10) + 0x200#64) + (BitVec.ofNat 64 t <<< 12)
            else
              ((((BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r) - isFts) <<< 28) + (isFts <<< 10) + 0x200#64)) := by
          by_cases hf : isFts = 0#64
          · simp [base0, hf]
          · have hf1 : isFts = 1#64 := by
              rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 by omega) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hf | decide
            have h10 : (1#64 : Word) <<< 10 = 0x400#64 := by decide
            have hne10 : ¬ ((1#64 : Word) = 0#64) := by decide
            simp only [base0, if_neg hf, hf1, h10, if_neg hne10]
            rw [BitVec.add_assoc, BitVec.add_comm 0x200#64 0x400#64, ← BitVec.add_assoc]
        rw [Result.toState, SymState.toState_getReg]
        simp only [symC6Sub2.res, RegFile.get, E.eval, BinOp.eval, u3_14, u3_31, hbase_eq, c6w, if_neg hnot]
      by_cases hfts0 : isFts = 0#64
      · rw [hfts0, beq_self_eq_true, if_pos rfl] at u1_pc
        refine finish_sub u1 _ _ (by simp [symC6Com.res]; omega) (by simp [symC6Com.res]; omega)
          (stu0.trans stCom) u1_pc u1_14 (by rw [u1_31, if_pos hfts0])
          u2 u5 u6 u7 u8 u10 u11 u12 u13 u15 u16 u17 u20 u21 u23 u24 u25 u26 u27 u30 um
      · rw [beq_false_of_ne hfts0, if_neg (by decide)] at u1_pc
        have stF := symRun_sound symC6Fts (codeAt_sa 58 1 (by decide)) u1 u1_pc trivial
        refine finish_sub (symC6Fts.res.toState u1) _ _ (by simp [symC6Com.res, symC6Fts.res]; omega)
          (by simp [symC6Com.res, symC6Fts.res]; omega) ((stu0.trans stCom).trans stF) rfl
          u1_14 (by rw [Result.toState, SymState.toState_getReg]; simp [symC6Fts.res, RegFile.get, E.eval, hfts0])
          u2 u5 u6 u7 u8 u10 u11 u12 u13 u15 u16 u17 u20 u21 u23 u24 u25 u26 u27 u30 um
    by_cases hfts0 : isFts = 0#64
    · rw [hfts0, beq_self_eq_true, if_pos rfl] at s6b_pc
      exact from_com s6b _ _ (by simp [symR3.res]; omega) (by simp [symR3.res]; omega) (st6.trans stR3)
        s6b_pc (by simp [hfts0]) r6_2 r6_5 r6_6 r6_7 r6_8 r6_10 r6_11 r6_12 r6_13 s6b_14
        r6_15 r6_16 r6_17 r6_20 r6_21 r6_23 s6b_24 r6_25 r6_26 r6_27 r6_30 m6
    · rw [beq_false_of_ne hfts0, if_neg (by decide)] at s6b_pc
      have stFC := symRun_sound symFtsChk (codeAt_sa 50 1 (by decide)) s6b s6b_pc trivial
      set s6c := symFtsChk.res.toState s6b
      have s6c_pc : s6c.pc = if s6b.getReg .x14 != 0#64 then 0x3620#64 else 0x3618#64 := rfl
      rw [s6b_14] at s6c_pc
      by_cases hlast : r = treeH t
      · rw [hlast, BitVec.sub_self, show ((0#64 : Word) != 0#64) = false from rfl, if_neg (by decide)] at s6c_pc
        have stFL := symRun_sound symFtsLast (codeAt_sa 51 2 (by decide)) s6c s6c_pc trivial
        refine ⟨symFtsLast.res.toState s6c, _, _, by simp [symR3.res, symFtsChk.res, symFtsLast.res]; omega,
          by simp [symR3.res, symFtsChk.res, symFtsLast.res]; omega, ((st6.trans stR3).trans stFC).trans stFL, rfl,
          r6_2, r6_5, r6_6, r6_7, r6_8, r6_10, r6_11, r6_12, r6_13, ?_,
          r6_15, r6_16, r6_17, r6_20, r6_21, r6_23, s6b_24, r6_25, r6_26, r6_27, r6_30, m6⟩
        change 0x500#64 = c6w; simp [c6w, hfts0, hlast]
      · have hsub_ne : BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r ≠ 0#64 := by
          intro h; apply hlast
          have h1 : BitVec.ofNat 64 (treeH t) = BitVec.ofNat 64 r := by bv_omega
          have h2 := congrArg BitVec.toNat h1
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2; omega
        rw [bne_iff_ne.mpr hsub_ne, if_pos rfl] at s6c_pc
        exact from_com s6c _ _ (by simp [symR3.res, symFtsChk.res]; omega)
          (by simp [symR3.res, symFtsChk.res]; omega) ((st6.trans stR3).trans stFC) s6c_pc
          (by simp [hlast]) r6_2 r6_5 r6_6 r6_7 r6_8 r6_10 r6_11 r6_12 r6_13 s6b_14
          r6_15 r6_16 r6_17 r6_20 r6_21 r6_23 s6b_24 r6_25 r6_26 r6_27 r6_30 m6
  obtain ⟨s7, k7, cyc7, hk7, hc7, st7, p7, r7_2, r7_5, r7_6, r7_7, r7_8, r7_10, r7_11, r7_12, r7_13, r7_14,
    r7_15, r7_16, r7_17, r7_20, r7_21, r7_23, r7_24, r7_25, r7_26, r7_27, r7_30, m7⟩ := h7_ex
  -- Block Store (`0x3650..0x367c`, 11w): 8 `sd`s + `t2 += 64; s9 += 1; bge s4, s9, 0x35b0`
  have hob : symStore.res.obligs s7 := by
    simp only [Result.obligs, symStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r7_7, BitVec.add_zero, bv_ofNat_add]
    repeat' constructor
    all_goals first | exact addr_accessValid _ (by omega) (by omega) | trivial
  have stSt := symRun_sound symStore (codeAt_sa 62 11 (by decide)) s7 p7 hob
  set u := symStore.res.toState s7 with hu
  have hu_pc : u.pc = if !BitVec.slt (BitVec.ofNat 64 (treeH t)) (BitVec.ofNat 64 (r + 1)) then 0x35a4#64 else 0x3670#64 := by
    change (if !(s7.getReg .x20).slt (s7.getReg .x25 + 1#64) then 0x35a4#64 else 0x3670#64) = _
    rw [r7_20, r7_25, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hslt_eq : (!BitVec.slt (BitVec.ofNat 64 (treeH t)) (BitVec.ofNat 64 (r + 1))) = decide (r < treeH t) := by
    rw [slt_small (treeH t) (by omega) (r + 1) (by omega)]
    by_cases hc : r < treeH t <;> simp [hc] <;> omega
  have hrs : rowState t r = (cur0', cur7') := by
    have hrm : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hrm]
    unfold rowState
    simp only [genRow, cur0, cur7, cur0', cur7', sh, d_upd, dw, c1w, c2w, c5w, off,
      show r - 1 + 1 = r by omega]
  have hrw : rowWords t r = [c0w, c1w, c2w, c3w, c4w, c5w, c6w, c7w] := by
    unfold rowWords
    simp only [genRow, cur0, cur7, c0w, c1w, c2w, c3w, c4w, c5w, c6w, c7w, sh, dw, isFts, c5w, off]
  refine ⟨u, _, _, by simp [symStore.res]; omega, by simp [symStore.res]; omega, st7.trans stSt, ?_,
    r7_2, r7_6, ?_, r7_8, r7_15, r7_16, r7_17, r7_20, r7_21, by rw [hrs]; exact r7_23, by rw [hrs]; exact r7_24, ?_, r7_27, ?_, ?_⟩
  · rw [hu_pc, hslt_eq]; by_cases hc : r < treeH t <;> simp [hc]
  · change s7.getReg .x7 + 64#64 = _; rw [r7_7, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  · change s7.getReg .x25 + 1#64 = _; rw [r7_25, bv_ofNat_add]
  · intro j hj
    rw [hrw, hu, Result.toState, SymState.toState_getMem]
    have h56 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 56)) ↔ 8 * j = 56 := eq_ofNat_add_iff (by omega) (by omega)
    have h48 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 48)) ↔ 8 * j = 48 := eq_ofNat_add_iff (by omega) (by omega)
    have h40 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 40)) ↔ 8 * j = 40 := eq_ofNat_add_iff (by omega) (by omega)
    have h32 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 32)) ↔ 8 * j = 32 := eq_ofNat_add_iff (by omega) (by omega)
    have h24 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 24)) ↔ 8 * j = 24 := eq_ofNat_add_iff (by omega) (by omega)
    have h16 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 16)) ↔ 8 * j = 16 := eq_ofNat_add_iff (by omega) (by omega)
    have h8  : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 8))  ↔ 8 * j = 8  := eq_ofNat_add_iff (by omega) (by omega)
    have h0  : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 rowA)        ↔ 8 * j = 0  := eq_ofNat_add_zero_iff (by omega)
    simp only [symStore.res, memEval, Addr.eval, E.eval, r7_7, BitVec.add_zero, bv_ofNat_add,
      h56, h48, h40, h32, h24, h16, h8, h0]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [List.getD_cons_zero, List.getD_cons_succ, r7_10, r7_5, r7_30, r7_11, r7_12, r7_26, r7_14, r7_13]; rfl
  · intro a ha
    rw [hu, Result.toState, SymState.toState_getMem]
    simp only [symStore.res, memEval, Addr.eval, E.eval, r7_7, BitVec.add_zero, bv_ofNat_add]
    have hne : ∀ d < 64, a ≠ BitVec.ofNat 64 (rowA + d) := fun d hd heq => by
      rw [heq, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [if_neg (hne 56 (by decide)), if_neg (hne 48 (by decide)), if_neg (hne 40 (by decide)),
      if_neg (hne 32 (by decide)), if_neg (hne 24 (by decide)), if_neg (hne 16 (by decide)),
      if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
    exact m7 a

/-- All `treeH t` rows of tree `t`. -/
private theorem row_loop (t : Nat) (ht : t < 7) :
    ∀ n r (s : MachineState), r + n = treeH t → 1 ≤ r →
      s.pc = 0x35a4#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + rowOff t r) →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) →
      s.getReg .x7 = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * r) →
      s.getReg .x8 = BitVec.ofNat 64 t →
      s.getReg .x15 = 7#64 →
      s.getReg .x16 = 0x10000#64 →
      s.getReg .x17 = 1#64 →
      s.getReg .x20 = BitVec.ofNat 64 (treeH t) →
      s.getReg .x21 = BitVec.ofNat 64 t >>> 2 →
      s.getReg .x23 = (rowState t (r - 1)).1 →
      s.getReg .x24 = (rowState t (r - 1)).2 →
      s.getReg .x25 = BitVec.ofNat 64 r →
      s.getReg .x27 = 0xffe7f0#64 →
      LebAt s →
      (∀ r' < r - 1, ∀ j < 8,
        s.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0) →
      ∃ u k cyc, k ≤ 65 * (n + 1) ∧ cyc ≤ 70 * (n + 1) ∧ Steps signImage s k cyc u ∧
        u.pc = 0x3670#64 ∧
        u.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + treeOff (t + 1)) ∧
        u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
        u.getReg .x8 = BitVec.ofNat 64 t ∧
        u.getReg .x15 = 7#64 ∧
        u.getReg .x16 = 0x10000#64 ∧
        u.getReg .x17 = 1#64 ∧
        u.getReg .x27 = 0xffe7f0#64 ∧
        (∀ r' < treeH t, ∀ j < 8,
          u.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0) ∧
        (∀ a : Word, a.toNat < 0xffe7f0 + 640 * t + 64 * r ∨ 0xffe7f0 + 640 * t + 64 * (treeH t + 1) ≤ a.toNat →
          u.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro r s hrn hr1 hpc hsp ht1 ht2 hs0 ha5 ha6 ha7 hs4 hs5 hs7 hs8 hs9 hs11 hdata hprev
    have hrH : r = treeH t := by omega
    have htp := treeParam_ok t ht
    obtain ⟨u, k, cyc, hk, hcyc, hst, upc, u2, u6, _, u8, u15, u16, u17, _, _, _, _, _, u27, uw, um⟩ :=
      row_step t r ht hr1 (by omega) s hpc hsp ht1 ht2 hs0 ha5 ha6 ha7 hs4 hs5 hs7 hs8 hs9 hs11 hdata
    refine ⟨u, k, cyc, by omega, by omega, hst, by rw [upc, if_neg (by omega)],
      by rw [u2]; unfold rowOff; rw [if_neg (by omega)]; congr 1; omega,
      u6, u8, u15, u16, u17, u27, fun r' hr' j hj => ?_, fun a ha => um a (by omega)⟩
    by_cases heq : r' + 1 = r
    · rw [heq]; exact uw j hj
    · rw [um _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hprev r' (by omega) j hj
  | succ n ih =>
    intro r s hrn hr1 hpc hsp ht1 ht2 hs0 ha5 ha6 ha7 hs4 hs5 hs7 hs8 hs9 hs11 hdata hprev
    have htp := treeParam_ok t ht
    obtain ⟨s1, k1, c1, hk1, hc1, st1, p1, r1_2, r1_6, r1_7, r1_8, r1_15, r1_16, r1_17, r1_20, r1_21, r1_23, r1_24, r1_25, r1_27, w1, m1⟩ :=
      row_step t r ht hr1 (by omega) s hpc hsp ht1 ht2 hs0 ha5 ha6 ha7 hs4 hs5 hs7 hs8 hs9 hs11 hdata
    have hdata1 : LebAt s1 := hdata.of_getMem_eq fun a ha => m1 a (.inr (by omega))
    have hprev1 : ∀ r' < r, ∀ j < 8,
        s1.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0 := by
      intro r' hr' j hj
      by_cases heq : r' + 1 = r
      · rw [heq]; exact w1 j hj
      · rw [m1 _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
        exact hprev r' (by omega) j hj
    obtain ⟨u, k2, c2, hk2, hc2, st2, upc, u2, u6, u8, u15, u16, u17, u27, uw, um⟩ :=
      ih (r + 1) s1 (by omega) (by omega) (by rw [p1, if_pos (by omega)]) r1_2 r1_6 r1_7 r1_8 r1_15 r1_16 r1_17
        r1_20 r1_21 r1_23 r1_24 r1_25 r1_27 hdata1 hprev1
    refine ⟨u, k1 + k2, c1 + c2, by omega, by omega, st1.trans st2, upc, u2, u6, u8, u15, u16, u17, u27, uw, fun a ha => ?_⟩
    rw [um a (by omega), m1 a (by omega)]

/-- One full tree `t` (`tree_lp` at `0x3058` through `blt s0, 7, tree_lp` at `0x31d0`). -/
private theorem tree_step (t : Nat) (ht : t < 7) (s : MachineState) (hpc : s.pc = 0x3564#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + treeOff t))
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 t)
    (ha5 : s.getReg .x15 = 7#64) (ha6 : s.getReg .x16 = 0x10000#64) (ha7 : s.getReg .x17 = 1#64) (hs11 : s.getReg .x27 = 0xffe7f0#64)
    (hdata : LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 + 640 * t ≤ a.toNat → a.toNat < 0xffe7f0 + 640 * (t + 1) → s.getMem a = 0#64) :
    ∃ u k cyc, k ≤ 610 ∧ cyc ≤ 660 ∧ Steps signImage s k cyc u ∧
      u.pc = (if t + 1 < 7 then 0x3564#64 else 0x367c#64) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + treeOff (t + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * (t + 1)) ∧
      u.getReg .x8 = BitVec.ofNat 64 (t + 1) ∧
      u.getReg .x15 = 7#64 ∧ u.getReg .x16 = 0x10000#64 ∧ u.getReg .x17 = 1#64 ∧ u.getReg .x27 = 0xffe7f0#64 ∧
      (∀ i < 80, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * i)) = msWordRaw (80 * t + i)) ∧
      (∀ a : Word, a.toNat < 0xffe7f0 + 640 * t ∨ 0xffe7f0 + 640 * (t + 1) ≤ a.toNat → u.getMem a = s.getMem a) := by
  have htp := treeParam_ok t ht
  have hoff_le : treeOff t + 4 ≤ 138 := by omega
  set off := treeOff t
  have hal : (0xfffd50 + off) % 2 = 0 := by have := treeOff_even t ht; omega
  obtain ⟨s1, st1, p1, r1_20, r1_ne, m1⟩ := lbu_step (rd := .x20) (rs1 := .x2) (off := 2#12) (A := 0xfffd50 + (off + 2))
    (by decide)
    (by rw [CodeAt.fetch_at codeAt_SG_sg_gen_a 6 0x00214a03#32 rfl s (by rw [hpc]; rfl)]; rfl)
    (by rw [hsp, show signExtend12 2#12 = 2#64 from rfl, bv_ofNat_add];
        exact congrArg (BitVec.ofNat 64) (by omega)) (by omega)
  have r1_20' : s1.getReg .x20 = BitVec.ofNat 64 (treeH t) := by
    rw [r1_20, hdata (off+2) (by omega), sgData_ms (by omega), htp.2.2.2.2]
  obtain ⟨s2, st2, p2, r2_18, r2_ne, m2⟩ := lhu_step (rd := .x18) (rs1 := .x2) (off := 0#12) (A := 0xfffd50 + off)
    (by decide)
    (by rw [CodeAt.fetch_at codeAt_SG_sg_gen_a 7 0x00015903#32 rfl s1 (by rw [p1, hpc]; rfl)]; rfl)
    (by rw [r1_ne .x2 (by decide), hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero])
    hal (by omega)
  have r2_18' : s2.getReg .x18 = rowPair off := by
    rw [r2_18, getByte_of_memEq m1, getByte_of_memEq m1,
      show 0xfffd50 + off + 1 = 0xfffd50 + (off+1) by omega,
      hdata off (by omega), hdata (off+1) (by omega), sgData_ms (by omega), sgData_ms (by omega), rowPair]
  obtain ⟨sh, st3, p3, r3_19, r3_ne, m3⟩ := lbu_step (rd := .x19) (rs1 := .x2) (off := 3#12) (A := 0xfffd50 + (off + 3))
    (by decide)
    (by rw [CodeAt.fetch_at codeAt_SG_sg_gen_a 8 0x00314983#32 rfl s2 (by rw [p2, p1, hpc]; rfl)]; rfl)
    (by rw [r2_ne .x2 (by decide), r1_ne .x2 (by decide), hsp, show signExtend12 3#12 = 3#64 from rfl, bv_ofNat_add];
        exact congrArg (BitVec.ofNat 64) (by omega)) (by omega)
  have sh_19 : sh.getReg .x19 = (msParams.getD (off + 3) 0#8).zeroExtend 64 := by
    rw [r3_19, getByte_of_memEq m2, getByte_of_memEq m1, hdata (off+3) (by omega), sgData_ms (by omega)]
  have sh_mem : ∀ a, sh.getMem a = s.getMem a := fun a => by rw [m3, m2, m1]
  have sh_reg : ∀ reg, reg ∉ [Reg.x18, .x19, .x20] → sh.getReg reg = s.getReg reg := fun reg hr => by
    rw [r3_ne reg (fun h => hr (by rw [h]; simp)), r2_ne reg (fun h => hr (by rw [h]; simp)),
      r1_ne reg (fun h => hr (by rw [h]; simp))]
  have sh_18 : sh.getReg .x18 = rowPair off := by rw [r3_ne .x18 (by decide), r2_18']
  have sh_20 : sh.getReg .x20 = BitVec.ofNat 64 (treeH t) := by
    rw [r3_ne .x20 (by decide), r2_ne .x20 (by decide), r1_20']
  have ph' : sh.pc = 0x3570#64 := by rw [p3, p2, p1, hpc]; decide
  have hobH : symHdr.res.obligs sh := by
    simp only [Result.obligs, symHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      sh_reg .x6 (by decide), ht1, BitVec.add_zero, bv_ofNat_add]
    repeat' constructor
    all_goals first | exact addr_accessValid _ (by omega) (by omega) | trivial
  have stH := symRun_sound symHdr (codeAt_sa 9 13 (by decide)) sh ph' hobH
  set s4 := symHdr.res.toState sh with hs4_def
  have s4_hdr : ∀ j < 4, s4.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * j)) = (hdrWords t).getD j 0 := by
    intro j hj
    rw [hs4_def, Result.toState, SymState.toState_getMem]
    have h24 : (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * j) = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 24)) ↔ 8 * j = 24 := eq_ofNat_add_iff (by omega) (by omega)
    have h16 : (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * j) = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 16)) ↔ 8 * j = 16 := eq_ofNat_add_iff (by omega) (by omega)
    have h8  : (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * j) = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8))  ↔ 8 * j = 8  := eq_ofNat_add_iff (by omega) (by omega)
    have h0  : (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * j) = BitVec.ofNat 64 (0xffe7f0 + 640 * t))      ↔ 8 * j = 0  := eq_ofNat_add_zero_iff (by omega)
    simp only [symHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
      sh_reg .x6 (by decide), ht1, BitVec.add_zero, bv_ofNat_add, h24, h16, h8, h0]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    · simp only [hdrWords, off, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
        sh_18, sh_19, sh_reg .x8 (by decide), sh_reg .x15 (by decide), ha5, hs0]; try rfl
  have s4_out : ∀ a : Word, a.toNat < 0xffe7f0 + 640 * t ∨ 0xffe7f0 + 640 * t + 32 ≤ a.toNat →
      s4.getMem a = s.getMem a := by
    intro a ha
    rw [hs4_def, Result.toState, SymState.toState_getMem]
    simp only [symHdr.res, memEval, Addr.eval, E.eval, sh_reg .x6 (by decide), ht1, BitVec.add_zero, bv_ofNat_add]
    have hne : ∀ d < 32, a ≠ BitVec.ofNat 64 (0xffe7f0 + 640 * t + d) := fun d hd heq => by
      rw [heq, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [if_neg (hne 24 (by decide)), if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)),
      if_neg (by simpa using hne 0 (by decide))]
    exact sh_mem a
  -- Row loop (`treeH t` rows)
  obtain ⟨s5, kR, cR, hkR, hcR, stR, p5, r5_2, r5_6, r5_8, r5_15, r5_16, r5_17, r5_27, wR, mR⟩ :=
    row_loop t ht (treeH t - 1) 1 s4 (by omega) le_rfl rfl
      (by rw [hs4_def, Result.toState, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_reg .x2 (by decide), hsp, bv_ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by simp [rowOff] <;> omega))
      ((sh_reg .x6 (by decide)).trans ht1)
      (by rw [hs4_def, Result.toState, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_reg .x6 (by decide), ht1, bv_ofNat_add])
      ((sh_reg .x8 (by decide)).trans hs0)
      ((sh_reg .x15 (by decide)).trans ha5) ((sh_reg .x16 (by decide)).trans ha6) ((sh_reg .x17 (by decide)).trans ha7)
      sh_20
      (by rw [hs4_def, Result.toState, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_reg .x8 (by decide), hs0]; rfl)
      rfl rfl rfl ((sh_reg .x27 (by decide)).trans hs11)
      (hdata.of_getMem_eq fun a ha => s4_out a (.inr (by omega)))
      (fun r' hr' => absurd hr' (Nat.not_lt_zero r'))
  -- Tree footer (`0x367c..0x368c`, 4w)
  have stN := symRun_sound symNextTr (codeAt_sa 73 3 (by decide)) s5 p5 trivial
  set u := symNextTr.res.toState s5 with hu
  have hu_pc : u.pc = if BitVec.slt (BitVec.ofNat 64 (t + 1)) 7#64 then 0x3564#64 else 0x367c#64 := by
    change (if (s5.getReg .x8 + 1#64).slt (s5.getReg .x15) then 0x3564#64 else 0x367c#64) = _
    rw [r5_8, r5_15, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hslt7 : BitVec.slt (BitVec.ofNat 64 (t + 1)) 7#64 = decide (t + 1 < 7) :=
    slt_small (t + 1) (by omega) 7 (by decide)
  refine ⟨u, _, _, by simp [symHdr.res, symNextTr.res]; omega, by simp [symHdr.res, symNextTr.res]; omega,
    ((((st1.trans st2).trans st3).trans stH).trans stR).trans stN, ?_, r5_2, ?_, ?_, r5_15, r5_16, r5_17, r5_27, ?_, ?_⟩
  · rw [hu_pc, hslt7]; by_cases hc : t + 1 < 7 <;> simp [hc]
  · change s5.getReg .x6 + 640#64 = _; rw [r5_6, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  · change s5.getReg .x8 + 1#64 = _; rw [r5_8, bv_ofNat_add]
  · intro i hi
    change s5.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * i)) = msWordRaw (80 * t + i)
    by_cases h4 : i < 4
    · rw [mR _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), s4_hdr i h4]
      exact hdrWords_eq t ht i h4
    · by_cases h8 : i < 8
      · rw [mR _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
          s4_out _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
          hzero _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have := (hdrZero_eq t ht (i - 4) (by omega)).symm
        rwa [show 80 * t + 4 + (i - 4) = 80 * t + i by omega] at this
      · set r' := (i - 8) / 8
        set j := (i - 8) % 8
        have hij : 0xffe7f0 + 640 * t + 8 * i = 0xffe7f0 + 640 * t + 64 * (r' + 1) + 8 * j := by omega
        have hi2 : 80 * t + i = 80 * t + 8 * (r' + 1) + j := by omega
        have hreq := rowWords_eq t ht r' (by omega) j (by omega)
        rw [hij, hi2, ← hreq]
        by_cases hrH : r' < treeH t
        · rw [if_pos hrH]; exact wR r' hrH j (by omega)
        · rw [if_neg hrH,
            mR _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            s4_out _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            hzero _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
  · intro a ha
    change s5.getMem a = s.getMem a
    rw [mR a (by omega), s4_out a (by omega)]

/-- All 7 trees (`t = 0 .. 6`). -/
private theorem tree_loop :
    ∀ n t (s : MachineState), t + n = 6 → s.pc = 0x3564#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd50 + treeOff t) →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) →
      s.getReg .x8 = BitVec.ofNat 64 t →
      s.getReg .x15 = 7#64 → s.getReg .x16 = 0x10000#64 → s.getReg .x17 = 1#64 → s.getReg .x27 = 0xffe7f0#64 →
      LebAt s →
      (∀ k < 80 * t, s.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWordRaw k) →
      (∀ a : Word, 0xffe7f0 + 640 * t ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) →
      ∃ u k cyc, k ≤ 610 * (n + 1) ∧ cyc ≤ 660 * (n + 1) ∧ Steps signImage s k cyc u ∧
        u.pc = 0x367c#64 ∧
        u.getReg .x2 = 0xfffdda#64 ∧
        u.getReg .x6 = 0xfff970#64 ∧ u.getReg .x17 = 1#64 ∧
        u.getReg .x27 = 0xffe7f0#64 ∧
        (∀ k < 560, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWordRaw k) ∧
        (∀ a : Word, a.toNat < 0xffe7f0 + 640 * t ∨ 0xfff970 ≤ a.toNat → u.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro t s htn hpc hsp ht1 hs0 ha5 ha6 ha7 hs11 hdata hprev hzero
    obtain rfl : t = 6 := by omega
    obtain ⟨u, k, cyc, hk, hc, hst, upc, u2, u6, _, _, _, u17, u27, uw, um⟩ :=
      tree_step 6 (by decide) s hpc hsp ht1 hs0 ha5 ha6 ha7 hs11 hdata (fun a h1 h2 => hzero a h1 (by omega))
    refine ⟨u, k, cyc, by omega, by omega, hst, by rw [upc]; rfl,
      by rw [u2, treeOff_7], u6, u17, u27, fun i hi => ?_, fun a ha => um a (by omega)⟩
    by_cases h480 : i < 480
    · rw [um _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hprev i h480
    · have := uw (i - 480) (by omega)
      rwa [show 0xffe7f0 + 640 * 6 + 8 * (i - 480) = 0xffe7f0 + 8 * i by omega,
        show 80 * 6 + (i - 480) = i by omega] at this
  | succ n ih =>
    intro t s htn hpc hsp ht1 hs0 ha5 ha6 ha7 hs11 hdata hprev hzero
    obtain ⟨s1, k1, c1, hk1, hc1, st1, p1, r1_2, r1_6, r1_8, r1_15, r1_16, r1_17, r1_27, w1, m1⟩ :=
      tree_step t (by omega) s hpc hsp ht1 hs0 ha5 ha6 ha7 hs11 hdata (fun a h1 h2 => hzero a h1 (by omega))
    have hprev1 : ∀ k < 80 * (t + 1), s1.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWordRaw k := by
      intro k hk
      by_cases hlt : k < 80 * t
      · rw [m1 _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]; exact hprev k hlt
      · have := w1 (k - 80 * t) (by omega)
        rwa [show 0xffe7f0 + 640 * t + 8 * (k - 80 * t) = 0xffe7f0 + 8 * k by omega,
          show 80 * t + (k - 80 * t) = k by omega] at this
    obtain ⟨u, k2, c2, hk2, hc2, st2, upc, u2, u6, u17, u27, uw, um⟩ :=
      ih (t + 1) s1 (by omega) (by rw [p1, if_pos (by omega)]) r1_2 r1_6 r1_8 r1_15 r1_16 r1_17 r1_27
        (hdata.of_getMem_eq fun a ha => m1 a (.inr (by omega))) hprev1
        (fun a h1 h2 => (m1 a (.inr h1)).trans (hzero a (by omega) h2))
    refine ⟨u, k1 + k2, c1 + c2, by omega, by omega, st1.trans st2, upc, u2, u6, u17, u27, uw, fun a ha => ?_⟩
    rw [um a (by omega), m1 a (by omega)]


shrincs_block symPatch := symRun { noAlias := true } ((CODE_SG_mt_boot.drop 76).take 6) 0x367c#64 8

/-- From the start of the table generator to the attached startup decoder. -/
theorem generate (s : MachineState) (hpc : s.pc = SG_PC_sg_gen_a)
    (hsp : s.getReg .x2 = 0xfffd50#64) (hs0 : s.getReg .x8 = 0#64) (hleb : LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ u k cyc, k ≤ 4285 ∧ cyc ≤ 4635 ∧ Steps signImage s k cyc u ∧
      u.pc = 0x3694#64 ∧ u.getReg .x2 = 0xfffdda#64 ∧ u.getReg .x6 = 0xfff970#64 ∧ u.getReg .x17 = 1#64 ∧
      u.getReg .x27 = 0xffe7f0#64 ∧
      (∀ k < 560, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8*k)) = msWords.getD k 0) ∧
      (∀ a : Word, a.toNat < 0xffe7f0 ∨ 0xfff970 ≤ a.toNat → u.getMem a = s.getMem a) := by
  have st := symRun_sound symInit (codeAt_sa 0 6 (by decide)) s hpc trivial
  set s1 := symInit.res.toState s
  obtain ⟨u0, k, c, hk, hc, hrun, hp, rs, rd, r17, r27, table, mem⟩ :=
    tree_loop 6 0 s1 rfl rfl (by change s.getReg .x2 = _; rw [hsp]; rfl) rfl
      (by change s.getReg .x8 = _; rw [hs0]) rfl rfl rfl rfl
      (hleb.of_getMem_eq fun _ _ => rfl) (fun k hk => absurd hk (Nat.not_lt_zero k)) hzero
  have hobP : symPatch.res.obligs u0 := by
    simp only [Result.obligs, symPatch.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r27, rd]; decide
  have stP := symRun_sound symPatch (CodeAt.sub codeAt_SG_sg_mt_boot 76 6 (by decide)) u0 hp hobP
  set u := symPatch.res.toState u0 with hu_def
  have hne159_311 : (0xffece8#64 : Word) ≠ 0xfff1a8#64 := by decide
  refine ⟨u, _, _, by simp [symInit.res, symPatch.res]; omega, by simp [symInit.res, symPatch.res]; omega,
    (st.trans hrun).trans stP, rfl,
    (SymState.regsPreserved (clob := [.x5]) rfl u0 _ .x2 (by decide)).trans rs,
    (SymState.regsPreserved (clob := [.x5]) rfl u0 _ .x6 (by decide)).trans rd,
    (SymState.regsPreserved (clob := [.x5]) rfl u0 _ .x17 (by decide)).trans r17,
    (SymState.regsPreserved (clob := [.x5]) rfl u0 _ .x27 (by decide)).trans r27, ?_, ?_⟩
  · intro i hi
    rw [hu_def, Result.toState, SymState.toState_getMem]
    simp only [symPatch.res, memEval, Addr.eval, E.eval, BinOp.eval, r27, rd]
    have ha159 : (0xffe7f0#64 + 1272#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 159) := by decide
    have ha311 : (0xfff970#64 + 18446744073709549624#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 311) := by decide
    rw [ha159, ha311]
    by_cases h311 : i = 311
    · subst h311
      rw [if_pos rfl, table 311 (by decide)]
      decide +kernel
    · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
      by_cases h159 : i = 159
      · subst h159
        rw [if_pos rfl, table 159 (by decide)]
        decide +kernel
      · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), table i hi]
        simp [msWordRaw, h159, h311]
  · intro a ha
    rw [hu_def, Result.toState, SymState.toState_getMem]
    simp only [symPatch.res, memEval, Addr.eval, E.eval, r27, rd]
    have hne1 : a ≠ (0xfff970#64 + 18446744073709549624#64 : Word) := fun h => by subst h; revert ha; decide
    have hne2 : a ≠ (0xffe7f0#64 + 1272#64 : Word) := fun h => by subst h; revert ha; decide
    rw [if_neg hne1, if_neg hne2]
    exact (mem a ha).trans rfl

end ShrincsGolfCandidate.S2769.Machine.SgGen
