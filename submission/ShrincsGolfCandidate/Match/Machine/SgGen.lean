import ShrincsGolfCandidate.Match.Machine.VmHybrid
import ShrincsGolfCandidate.Match.Machine.Rodec

/-! The shared search-table generator from #717, adapted to the 2,760-byte scheme.
Four-byte headers contain aligned tip values, row counts, and packed radix and offset flags.
The first row keeps a full-width coefficient. All remaining rows use one halfword. -/

namespace ShrincsGolfCandidate.S2769.Machine.SgGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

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

theorem data_length : sgData.length = 662 := by decide +kernel

/-- All 662 bytes of `sgData` sit at `SG_DB = 0xfffd60`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 662, s.getByte (BitVec.ofNat 64 (0xfffd60 + i)) = sgData.getD i 0#8

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfffd60 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfffd60#64 sgData) := by
  intro i hi
  have hlen := data_length
  have h := getByte_writeBytesAsWords_eq s 0xfffd60#64 sgData (by decide) (by rw [hlen]; decide) i (by omega)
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

/-- Number of active rows `H` for each of the 7 trees. -/
def treeHs : List Nat := [8, 9, 8, 8, 4, 5, 6]
/-- Byte offset in `msParams` where tree `t`'s 4-byte header starts (`treeOff 7 = 124`). -/
def treeOffs : List Nat := [0, 20, 42, 62, 82, 94, 108, 124]

def treeH (t : Nat) : Nat := treeHs.getD t 0
def treeOff (t : Nat) : Nat := treeOffs.getD t 0

def rowOff (t r : Nat) : Nat := treeOff t + 2 + 2 * r

def rowPair (off : Nat) : Word :=
  (msParams.getD off 0#8).zeroExtend 64 ||| ((msParams.getD (off + 1) 0#8).zeroExtend 64 <<< 8)

def rowC5 (off : Nat) (first : Prop) [Decidable first] : Word :=
  rowPair off &&& 31#64

/-- The high part of the cap field is implicit in the tree and row. -/
def capPrefix (t r : Nat) : Word :=
  if t = 2 then
    if r = 1 then 0x40000#64 else if r = 2 then 0x10000#64 else 0
  else if r = 1 then 0x30000#64 else 0

def rowC2 (t r off : Nat) : Word := (rowPair off ||| capPrefix t r) >>> 5

/-- The column-6 constant of tree `t`: the upper bits of its header halfword. -/
def treeK (t : Nat) : Word := rowPair (treeOff t) &&& 0xfffffffffffffe00#64

/-- Pure RV64IM-exact computation of row `r` (`1 ≤ r ≤ H`) of tree `t` from `msParams` at `off`. -/
def genRow (t H r : Nat) (cur0 cur7 : Word) (off : Nat) : List Word × Word × Word :=
  let c5 := rowC5 off (r = 1)
  let c2 := rowC2 t r off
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
    else ((((hw - rw) - isFts) <<< 28) + treeK t) - (0x10000#64 <<< (rw.toNat % 64))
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
  let tip0 : Word := rowPair off &&& 511#64
  let R : Word := (msParams.getD (off + 3) 0#8).zeroExtend 64
  let isFts : Word := BitVec.ofNat 64 t >>> 2
  let hasOff : Word := (msParams.getD (off + 2) 0#8).zeroExtend 64 >>> 7
  [tip0, R, (isFts <<< 4) - isFts, hasOff]

def msWordRaw (k : Nat) : Word :=
  if k = 159 then msWords.getD 159 0 + 256#64
  else if k = 311 then msWords.getD 311 0 + 800#64
  else if k = 522 then 78#64
  else msWords.getD k 0

theorem treeParam_ok : ∀ t < 7,
    1 ≤ treeH t ∧ treeH t ≤ 9 ∧
    treeOff (t + 1) = treeOff t + 4 + 2 * treeH t ∧
    treeOff (t + 1) ≤ 124 ∧
    (msParams.getD (treeOff t + 2) 0#8).zeroExtend 64 &&& 127#64 = BitVec.ofNat 64 (treeH t) := by decide +kernel

theorem treeOff_7 : treeOff 7 = 124 := by decide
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

private theorem sgData_ms_all : ∀ i < 124, sgData.getD i 0#8 = msParams.getD i 0#8 := by decide +kernel
private theorem sgData_ms {i : Nat} (hi : i < 124) : sgData.getD i 0#8 = msParams.getD i 0#8 := sgData_ms_all i hi

/-! ### `lbu` helper & symbolic blocks at fixed PCs -/

private theorem lbu_step {s : MachineState} {rd rs1 : Reg} {off : BitVec 12} {A : Nat}
    (hrd : rd ≠ .x0)
    (hf : fetch coldSignImage s = some (.base (.LBU rd rs1 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A)
    (hlt : A + 1 ≤ 0x1000000) (hlo : VM_HI ≤ A := by unfold VM_HI; omega) :
    ∃ t, SafeSteps coldSignImage s 1 1 t ∧ t.pc = s.pc + 4#64 ∧
      t.getReg rd = (s.getByte (BitVec.ofNat 64 A)).zeroExtend 64 ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true := by
    rw [hA]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst := SafeSteps.of_lbu hf hv (Or.inr (by rw [hA, bv_ofNat_toNat_of_lt (by omega)]; exact hlo))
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
    (hf : fetch coldSignImage s = some (.base (.LHU rd rs1 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A)
    (ha : A % 2 = 0) (hlt : A + 2 ≤ 0x1000000) (hlo : VM_HI ≤ A := by unfold VM_HI; omega) :
    ∃ t, SafeSteps coldSignImage s 1 1 t ∧ t.pc = s.pc + 4#64 ∧
      t.getReg rd = ((s.getByte (BitVec.ofNat 64 A)).zeroExtend 64 |||
        ((s.getByte (BitVec.ofNat 64 (A + 1))).zeroExtend 64 <<< 8)) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true := by
    rw [hA]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · rwa [bv_ofNat_toNat_of_lt (by omega)]
  have hsf : SafeInstr s (.base (.LHU rd rs1 off)) := by
    change SafeWord (s.getReg rs1 + signExtend12 off)
    rw [hA]; exact Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hlo)
  have hs : ordinaryStep s (.base (.LHU rd rs1 off)) =
      some ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .hu rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  refine ⟨_, SafeSteps.step hf hs hsf (SafeSteps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA, getHalfword_eq_bytes s A ha (by omega)]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

abbrev SG_PC_sg_gen_a : Word := SG_PC_sg_mt_boot
def CODE_sg_gen_a : List (BitVec 32) := CODE_SG_mt_boot.take 79
theorem codeAt_SG_sg_gen_a : CodeAt coldSignImage SG_PC_sg_gen_a CODE_sg_gen_a := by
  exact CodeAt.sub (codeAt_cold codeAt_SG_sg_mt_boot) 0 79 (by decide)

private def saBlk (i n : Nat) : List (BitVec 32) := (CODE_sg_gen_a.drop i).take n

private theorem codeAt_sa (i n : Nat) (h : i + n ≤ 79) :
    CodeAt coldSignImage (SG_PC_sg_gen_a + BitVec.ofNat 64 (4 * i)) (saBlk i n) :=
  CodeAt.sub codeAt_SG_sg_gen_a i n h

shrincs_block symInit    := symRun {} (saBlk 0 6)   0x2618#64 7
shrincs_block symHdr     := symRun {} (saBlk 9 16)  0x263c#64 17
shrincs_block symC6      := symRun {} (saBlk 39 6)  0x26b4#64 7
shrincs_block symR1      := symRun {} (saBlk 45 3)  0x26cc#64 4
shrincs_block symLast    := symRun {} (saBlk 48 2)  0x26d8#64 3
shrincs_block symFtsLast := symRun {} (saBlk 50 1)  0x26e0#64 2
shrincs_block symR2      := symRun {} (saBlk 51 11) 0x26e4#64 12
shrincs_block symRgt1    := symRun {} (saBlk 62 2)  0x2710#64 3
shrincs_block symR3      := symRun {} (saBlk 64 1)  0x2718#64 2
shrincs_block symStore   := symRun {} (saBlk 65 11) 0x271c#64 12
shrincs_block symNextTr  := symRun {} (saBlk 76 3)  0x2748#64 4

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

private theorem addr_accessValid (A : Nat) (hlt : A + 8 ≤ 0x1000000) (h8 : A % 8 = 0)
    (hlo : VM_HI ≤ A := by unfold VM_HI; omega) :
    safeAccessValid (BitVec.ofNat 64 A) 8 = true :=
  safeAccessValid_of_align8 h8 (by unfold MEMORY_BYTES; omega) (Or.inr hlo)

shrincs_block symRowA := symRun {} (saBlk 26 4) 0x2680#64 5
shrincs_block symRowSkip := symRun {} (saBlk 30 1) 0x2690#64 2
shrincs_block symRowExt := symRun {} (saBlk 31 2) 0x2694#64 3
shrincs_block symRowWide := symRun {} (saBlk 33 2) 0x269c#64 3
shrincs_block symRowOrd := symRun {} (saBlk 35 1) 0x26a4#64 2
shrincs_block symRowOrdFirst := symRun {} (saBlk 36 3) 0x26a8#64 4
shrincs_block symRowOr := symRun {} (saBlk 37 2) 0x26ac#64 3
shrincs_block symRowSh := symRun {} (saBlk 38 1) 0x26b0#64 2

private abbrev capClob : List Reg := [.x30, .x31]

/-- The instruction paths that supply the high bits of the compressed cap. -/
private theorem cap_decode (t r : Nat) (ht : t < 7) (hr : 1 ≤ r) (hr9 : r ≤ 9)
    (v : MachineState)
    (hpc : v.pc = if t = 2 then 0x2690#64 else 0x26a4#64)
    (h5 : v.getReg .x5 = 2#64) (h17 : v.getReg .x17 = 1#64)
    (h25 : v.getReg .x25 = BitVec.ofNat 64 r) :
    ∃ u k, k ≤ 7 ∧ SafeSteps coldSignImage v k k u ∧ u.pc = 0x26b4#64 ∧
      u.getReg .x30 = (v.getReg .x30 ||| capPrefix t r) >>> 5 ∧
      RegsPreserved capClob v u ∧ ∀ a, u.getMem a = v.getMem a := by
  have be1 (u : MachineState) (a : u.getReg .x25 = BitVec.ofNat 64 r) (b : u.getReg .x17 = 1#64) :
      (u.getReg .x25 != u.getReg .x17) = decide (r ≠ 1) := by
    rw [a, b]
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq]
    constructor
    · intro hn he
      exact hn (he ▸ rfl)
    · intro hn he
      apply hn
      have he' := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega)] at he'
      exact he'
  have finish (w : MachineState) (hs : w.pc = 0x26b0#64) :
      ∃ u, SafeSteps coldSignImage w 1 1 u ∧ u.pc = 0x26b4#64 ∧ u.getReg .x30 = w.getReg .x30 >>> 5 ∧
        RegsPreserved capClob w u ∧ ∀ a, u.getMem a = w.getMem a := by
    exact ⟨_, symRun_safe_sound symRowSh (codeAt_sa 38 1 (by decide)) w hs trivial,
      rfl, rfl, SymState.regsPreserved rfl w _, SymState.memEq_of_nil rfl w _⟩
  have addHi (w : MachineState) (hs : w.pc = 0x26ac#64) :
      ∃ u, SafeSteps coldSignImage w 2 2 u ∧ u.pc = 0x26b4#64 ∧
        u.getReg .x30 = (w.getReg .x30 ||| w.getReg .x31) >>> 5 ∧
        RegsPreserved capClob w u ∧ ∀ a, u.getMem a = w.getMem a := by
    exact ⟨_, symRun_safe_sound symRowOr (codeAt_sa 37 2 (by decide)) w hs trivial,
      rfl, rfl, SymState.regsPreserved rfl w _, SymState.memEq_of_nil rfl w _⟩
  have combine {w u : MachineState} (a : RegsPreserved capClob v w) (b : RegsPreserved capClob w u) :
      RegsPreserved capClob v u := a.trans b (fun _ h => h) (fun _ h => h)
  by_cases ht2 : t = 2
  · have st0 := symRun_safe_sound symRowSkip (codeAt_sa 30 1 (by decide)) v (hpc.trans (if_pos ht2)) trivial
    let w := symRowSkip.res.toState v
    have rw0 : ∀ reg, w.getReg reg = v.getReg reg := fun reg =>
      SymState.regsPreserved (clob := []) rfl v _ reg (by simp)
    have mw0 : ∀ a, w.getMem a = v.getMem a := fun _ => rfl
    have pw : w.pc = if 2 < r then 0x26b0#64 else 0x2694#64 := by
      change (if (v.getReg .x5).ult (v.getReg .x25) = true then 0x26b0#64 else 0x2694#64) = _
      rw [h5, h25]
      have h : (2#64).ult (BitVec.ofNat 64 r) = decide (2 < r) := by
        change decide (2 < (BitVec.ofNat 64 r).toNat) = _
        rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [h, decide_eq_true_eq]
    by_cases hr2 : 2 < r
    · obtain ⟨u, st, pu, x30, ru, mu⟩ := finish w (pw.trans (if_pos hr2))
      exact ⟨u, 2, by decide, st0.trans st, pu, by rw [x30, rw0]; simp [capPrefix, ht2, show r ≠ 1 by omega, show r ≠ 2 by omega],
        combine (fun reg _ => rw0 reg) ru, fun a => (mu a).trans (mw0 a)⟩
    · have st1 := symRun_safe_sound symRowExt (codeAt_sa 31 2 (by decide)) w (pw.trans (if_neg hr2)) trivial
      let y := symRowExt.res.toState w
      have py : y.pc = if r = 1 then 0x269c#64 else 0x26ac#64 := by
        change (if (w.getReg .x25 != w.getReg .x17) = true then 0x26ac#64 else 0x269c#64) = _
        rw [be1 w ((rw0 _).trans h25) ((rw0 _).trans h17)]
        by_cases h : r = 1 <;> simp [h]
      have ry : RegsPreserved capClob v y := combine (fun reg _ => rw0 reg) (SymState.regsPreserved rfl w _)
      have my : ∀ a, y.getMem a = v.getMem a := fun _ => rfl
      by_cases hr1 : r = 1
      · have st2 := symRun_safe_sound symRowWide (codeAt_sa 33 2 (by decide)) y (py.trans (if_pos hr1)) trivial
        let z := symRowWide.res.toState y
        obtain ⟨u, st3, pu, x30, ru, mu⟩ := addHi z rfl
        refine ⟨u, 7, by decide, ((st0.trans st1).trans st2).trans st3, pu, ?_,
          combine (combine ry (SymState.regsPreserved rfl y _)) ru, fun a => (mu a).trans (my a)⟩
        rw [x30]
        change (v.getReg .x30 ||| 0x40000#64) >>> 5 = _
        simp [capPrefix, ht2, hr1]
      · obtain ⟨u, st2, pu, x30, ru, mu⟩ := addHi y (py.trans (if_neg hr1))
        refine ⟨u, 5, by decide, (st0.trans st1).trans st2, pu, ?_, combine ry ru, fun a => (mu a).trans (my a)⟩
        rw [x30]
        change (v.getReg .x30 ||| 0x10000#64) >>> 5 = _
        simp [capPrefix, ht2, show r = 2 by omega]
  · have st0 := symRun_safe_sound symRowOrd (codeAt_sa 35 1 (by decide)) v (hpc.trans (if_neg ht2)) trivial
    let w := symRowOrd.res.toState v
    have rw0 : ∀ reg, w.getReg reg = v.getReg reg := fun reg =>
      SymState.regsPreserved (clob := []) rfl v _ reg (by simp)
    have pw : w.pc = if r = 1 then 0x26a8#64 else 0x26b0#64 := by
      change (if (v.getReg .x25 != v.getReg .x17) = true then 0x26b0#64 else 0x26a8#64) = _
      rw [be1 v h25 h17]
      by_cases h : r = 1 <;> simp [h]
    by_cases hr1 : r = 1
    · have st1 := symRun_safe_sound symRowOrdFirst (codeAt_sa 36 3 (by decide)) w (pw.trans (if_pos hr1)) trivial
      refine ⟨_, 4, by decide, st0.trans st1, rfl, ?_,
        combine (fun reg _ => rw0 reg) (SymState.regsPreserved rfl w _), fun _ => rfl⟩
      change (v.getReg .x30 ||| 0x30000#64) >>> 5 = _
      simp [capPrefix, ht2, hr1]
    · obtain ⟨u, st1, pu, x30, ru, mu⟩ := finish w (pw.trans (if_neg hr1))
      exact ⟨u, 2, by decide, st0.trans st1, pu, by rw [x30, rw0]; simp [capPrefix, ht2, hr1],
        combine (fun reg _ => rw0 reg) ru, fun a => mu a⟩

private theorem row_load (t r : Nat) (ht : t < 7) (hr : 1 ≤ r) (hrH : r ≤ treeH t)
    (s : MachineState) (hpc : s.pc = 0x267c#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t r))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 t) (ha7 : s.getReg .x17 = 1#64) (hs9 : s.getReg .x25 = BitVec.ofNat 64 r) (hdata : LebAt s) :
    ∃ u k, k ≤ 12 ∧ SafeSteps coldSignImage s k k u ∧ u.pc = 0x26b4#64 ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) ∧
      u.getReg .x26 = rowC5 (rowOff t r) (r = 1) ∧ u.getReg .x30 = rowC2 t r (rowOff t r) ∧
      (∀ reg, reg ∉ [Reg.x2, .x5, .x26, .x30, .x31] → u.getReg reg = s.getReg reg) ∧
      (∀ a, u.getMem a = s.getMem a) := by
  have htp := treeParam_ok t ht
  have hal := treeOff_even t ht
  set off := rowOff t r with hoff
  have hal' : (0xfffd60 + off) % 2 = 0 := by unfold rowOff at hoff; omega
  have hbound : off + 2 ≤ 124 := by
    subst off
    unfold rowOff
    omega
  obtain ⟨x, hx, px, rx, rxne, mx⟩ := lhu_step (rd := .x30) (rs1 := .x2) (off := 0#12) (A := 0xfffd60 + off)
    (by decide)
    (by rw [CodeAt.fetch_at codeAt_SG_sg_gen_a 25 0x00015f03#32 rfl s (by rw [hpc]; rfl)]; rfl)
    (by rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero])
    hal' (by omega)
  have hxs : x.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + off) := (rxne .x2 (by decide)).trans hsp
  have r30 : x.getReg .x30 = rowPair off := by
    rw [rx, show 0xfffd60 + off + 1 = 0xfffd60 + (off + 1) by omega,
      hdata off (by omega), hdata (off+1) (by omega), sgData_ms (by omega), sgData_ms (by omega), rowPair]
  -- `addi sp, sp, 2; andi s10, t5, 31; bne s9, a7, +12`
  have hb := symRun_safe_sound symRowA (codeAt_sa 26 4 (by decide)) x (by rw [px, hpc]; rfl) trivial
  set v := symRowA.res.toState x with hv_def
  have v2 : v.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) := by
    change x.getReg .x2 + 2#64 = _
    rw [hxs, bv_ofNat_add, hoff]
    congr 1 <;> (unfold rowOff; omega)
  have v26 : v.getReg .x26 = rowPair off &&& 31#64 := by
    change x.getReg .x30 &&& 31#64 = _
    rw [r30]
  have v30 : v.getReg .x30 = rowPair off := r30
  have vreg : ∀ reg, reg ∉ [Reg.x2, .x5, .x26] → v.getReg reg = x.getReg reg := fun reg h =>
    SymState.regsPreserved (clob := [.x2, .x5, .x26])
      (by decide : regFilePreserved [.x2, .x5, .x26] symRowA.res.st.regs = true) x _ reg h
  have vmem : ∀ a, v.getMem a = s.getMem a := fun a => mx a
  have vp : v.pc = if t = 2 then 0x2690#64 else 0x26a4#64 := by
    change (if x.getReg .x8 != 2#64 then 0x26a4#64 else 0x2690#64) = _
    rw [rxne .x8 (by decide), hs0]
    have e : ((BitVec.ofNat 64 t : Word) = 2#64) ↔ t = 2 := by
      constructor
      · intro h
        have h' := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at h'
        exact h'
      · rintro rfl; rfl
    by_cases h : t = 2
    · simp [e.mpr h, h]
    · rw [bne_iff_ne.mpr (fun hh => h (e.mp hh))]; simp [h]
  obtain ⟨u, k, hk, st, up, u30, ur, um⟩ := cap_decode t r ht hr (by omega) v vp rfl
    ((vreg _ (by decide)).trans ((rxne _ (by decide)).trans ha7))
    ((vreg _ (by decide)).trans ((rxne _ (by decide)).trans hs9))
  refine ⟨u, 5 + k, by omega, (hx.trans hb).trans st, up, (ur .x2 (by decide)).trans v2,
    (ur .x26 (by decide)).trans v26, by rw [u30, v30, rowC2], ?_, fun a => (um a).trans (vmem a)⟩
  intro reg hn
  have h30 : reg ≠ .x30 := fun he => hn (by simp [he])
  exact (ur reg (fun h => hn (by change reg ∈ capClob at h; simp_all [capClob])))
    |>.trans ((vreg reg (fun h => hn (by simp_all))).trans (rxne reg h30))

set_option maxHeartbeats 1200000 in
private theorem row_step (t r : Nat) (ht : t < 7) (hr1 : 1 ≤ r) (hrH : r ≤ treeH t)
    (s : MachineState) (hpc : s.pc = 0x267c#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t r))
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t))
    (ht2 : s.getReg .x7 = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * r))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 t)
    (ha5 : s.getReg .x15 = 7#64)
    (ha6 : s.getReg .x16 = 0x10000#64)
    (ha7 : s.getReg .x17 = 1#64)
    (hs2 : s.getReg .x18 = treeK t)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 (treeH t))
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 t >>> 2)
    (hs7 : s.getReg .x23 = (rowState t (r - 1)).1)
    (hs8 : s.getReg .x24 = (rowState t (r - 1)).2)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 r)
    (hs11 : s.getReg .x27 = 0xffe7f0#64)
    (hdata : LebAt s) :
    ∃ u k cyc, k ≤ 70 ∧ cyc ≤ 75 ∧ SafeSteps coldSignImage s k cyc u ∧
      u.pc = (if r < treeH t then 0x267c#64 else 0x2748#64) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) ∧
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
      u.getReg .x18 = treeK t ∧
      u.getReg .x12 = (rowWords t r).getD 4 0 ∧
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
  set c2w := rowC2 t r off
  obtain ⟨s3, kL, hkL, stL, p3', s3_2, s3_26, s3_30, s3_reg, s3_mem⟩ :=
    row_load t r ht hr1 hrH s hpc hsp hs0 ha7 hs9 hdata
  -- Column 6 by the general formula (`0x3680`, 6w); the last FTS row replaces it below.
  have stC6 := symRun_safe_sound symC6 (codeAt_sa 39 6 (by decide)) s3 p3' trivial
  set s3c := symC6.res.toState s3 with hs3c
  set c6g : Word :=
    ((((BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r) - (BitVec.ofNat 64 t >>> 2)) <<< 28) + treeK t) -
      (0x10000#64 <<< ((BitVec.ofNat 64 r).toNat % 64))
  have s3c_14 : s3c.getReg .x14 = c6g := by
    rw [hs3c, Result.toState, SymState.toState_getReg]
    simp only [symC6.res, RegFile.get, E.eval, BinOp.eval, s3_reg .x20 (by decide), s3_reg .x25 (by decide),
      s3_reg .x21 (by decide), s3_reg .x18 (by decide), s3_reg .x16 (by decide), hs4, hs9, hs5, hs2, ha6] <;> rfl
  have s3c_reg : ∀ reg, reg ∉ [Reg.x14, .x31] → s3c.getReg reg = s3.getReg reg := fun reg h =>
    SymState.regsPreserved (clob := [.x14, .x31])
      (by decide : regFilePreserved [.x14, .x31] symC6.res.st.regs = true) s3 _ reg h
  have c_reg : ∀ reg, reg ∉ [Reg.x14, .x31] → reg ∉ [Reg.x2, .x5, .x26, .x30, .x31] → s3c.getReg reg = s.getReg reg :=
    fun reg h1 h2 => (s3c_reg reg h1).trans (s3_reg reg h2)
  have s3c_2 : s3c.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) := (s3c_reg .x2 (by decide)).trans s3_2
  have s3c_26 : s3c.getReg .x26 = c5w := (s3c_reg .x26 (by decide)).trans s3_26
  have s3c_30 : s3c.getReg .x30 = c2w := (s3c_reg .x30 (by decide)).trans s3_30
  have s3c_mem : ∀ a, s3c.getMem a = s.getMem a := s3_mem
  have p3c : s3c.pc = 0x26cc#64 := rfl
  have stR1 := symRun_safe_sound symR1 (codeAt_sa 45 3 (by decide)) s3c p3c trivial
  set s4 := symR1.res.toState s3c with hs4_def
  set c1w : Word := if r = treeH t then (c2w * 48#64) >>> 1 else c2w * 48#64
  set c6w : Word := if (BitVec.ofNat 64 t >>> 2) ≠ 0#64 ∧ r = treeH t then 0x500#64 else c6g
  have h5_ex : ∃ s5 k5 cyc5, k5 ≤ 25 ∧ cyc5 ≤ 31 ∧ SafeSteps coldSignImage s k5 cyc5 s5 ∧
      s5.pc = 0x26e4#64 ∧
      s5.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) ∧
      s5.getReg .x5 = c1w ∧
      s5.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
      s5.getReg .x7 = BitVec.ofNat 64 rowA ∧
      s5.getReg .x8 = BitVec.ofNat 64 t ∧
      s5.getReg .x14 = c6w ∧
      s5.getReg .x15 = 7#64 ∧
      s5.getReg .x16 = 0x10000#64 ∧
      s5.getReg .x17 = 1#64 ∧
      s5.getReg .x18 = treeK t ∧
      s5.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧
      s5.getReg .x21 = BitVec.ofNat 64 t >>> 2 ∧
      s5.getReg .x23 = cur0 ∧
      s5.getReg .x24 = cur7 ∧
      s5.getReg .x25 = BitVec.ofNat 64 r ∧
      s5.getReg .x26 = c5w ∧
      s5.getReg .x27 = 0xffe7f0#64 ∧
      s5.getReg .x30 = c2w ∧
      (∀ a, s5.getMem a = s.getMem a) := by
    have s4_2 : s4.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) := s3c_2
    have s4_30 : s4.getReg .x30 = c2w := s3c_30
    have s4_26 : s4.getReg .x26 = c5w := s3c_26
    have s4_14 : s4.getReg .x14 = c6g := s3c_14
    have s4_5 : s4.getReg .x5 = c2w * 48#64 := by
      change s3c.getReg .x30 * 48#64 = _
      rw [s3c_30]
    have s4_pc : s4.pc = if s3c.getReg .x25 != s3c.getReg .x20 then 0x26e4#64 else 0x26d8#64 := rfl
    rw [c_reg .x25 (by decide) (by decide), c_reg .x20 (by decide) (by decide), hs9, hs4] at s4_pc
    have hneq_eq : (BitVec.ofNat 64 r != BitVec.ofNat 64 (treeH t)) = decide (r ≠ treeH t) := by
      by_cases hc : r = treeH t
      · subst hc; simp
      · rw [decide_eq_true hc, bne_iff_ne]; exact ofNat_ne hc (by omega) (by omega)
    rw [hneq_eq] at s4_pc
    by_cases hlast : r = treeH t
    · rw [if_neg (by simp [hlast])] at s4_pc
      have stLast := symRun_safe_sound symLast (codeAt_sa 48 2 (by decide)) s4 s4_pc trivial
      set s4b := symLast.res.toState s4 with hs4b
      have s4b_5 : s4b.getReg .x5 = c1w := by
        rw [hs4b, Result.toState, SymState.toState_getReg]
        simp only [symLast.res, RegFile.get, E.eval, BinOp.eval, s4_5, c1w, hlast, ↓reduceIte] <;> rfl
      have s4b_pc : s4b.pc = if s4.getReg .x21 == 0#64 then 0x26e4#64 else 0x26e0#64 := rfl
      rw [show s4.getReg .x21 = BitVec.ofNat 64 t >>> 2 from (c_reg .x21 (by decide) (by decide)).trans hs5] at s4b_pc
      by_cases hfts0 : BitVec.ofNat 64 t >>> 2 = 0#64
      · rw [hfts0, beq_self_eq_true, if_pos rfl] at s4b_pc
        refine ⟨s4b, _, _, by simp [symC6.res, symR1.res, symLast.res]; omega,
          by simp [symC6.res, symR1.res, symLast.res]; omega,
          ((stL.trans stC6).trans stR1).trans stLast, s4b_pc, s4_2, s4b_5,
          (c_reg .x6 (by decide) (by decide)).trans ht1, (c_reg .x7 (by decide) (by decide)).trans ht2,
          (c_reg .x8 (by decide) (by decide)).trans hs0, ?_,
          (c_reg .x15 (by decide) (by decide)).trans ha5, (c_reg .x16 (by decide) (by decide)).trans ha6,
          (c_reg .x17 (by decide) (by decide)).trans ha7, (c_reg .x18 (by decide) (by decide)).trans hs2,
          (c_reg .x20 (by decide) (by decide)).trans hs4, (c_reg .x21 (by decide) (by decide)).trans hs5,
          (c_reg .x23 (by decide) (by decide)).trans hs7, (c_reg .x24 (by decide) (by decide)).trans hs8,
          (c_reg .x25 (by decide) (by decide)).trans hs9, s4_26, (c_reg .x27 (by decide) (by decide)).trans hs11,
          s4_30, s3c_mem⟩
        show s4b.getReg .x14 = c6w
        rw [show s4b.getReg .x14 = c6g from s3c_14]; simp [c6w, hfts0]
      · rw [beq_false_of_ne hfts0, if_neg (by decide)] at s4b_pc
        have stFL := symRun_safe_sound symFtsLast (codeAt_sa 50 1 (by decide)) s4b s4b_pc trivial
        refine ⟨symFtsLast.res.toState s4b, _, _, by simp [symC6.res, symR1.res, symLast.res, symFtsLast.res]; omega,
          by simp [symC6.res, symR1.res, symLast.res, symFtsLast.res]; omega,
          (((stL.trans stC6).trans stR1).trans stLast).trans stFL, rfl, s4_2, s4b_5,
          (c_reg .x6 (by decide) (by decide)).trans ht1, (c_reg .x7 (by decide) (by decide)).trans ht2,
          (c_reg .x8 (by decide) (by decide)).trans hs0, ?_,
          (c_reg .x15 (by decide) (by decide)).trans ha5, (c_reg .x16 (by decide) (by decide)).trans ha6,
          (c_reg .x17 (by decide) (by decide)).trans ha7, (c_reg .x18 (by decide) (by decide)).trans hs2,
          (c_reg .x20 (by decide) (by decide)).trans hs4, (c_reg .x21 (by decide) (by decide)).trans hs5,
          (c_reg .x23 (by decide) (by decide)).trans hs7, (c_reg .x24 (by decide) (by decide)).trans hs8,
          (c_reg .x25 (by decide) (by decide)).trans hs9, s4_26, (c_reg .x27 (by decide) (by decide)).trans hs11,
          s4_30, s3c_mem⟩
        change 0x500#64 = c6w; simp [c6w, hfts0, hlast]
    · rw [if_pos (by simp [hlast])] at s4_pc
      refine ⟨s4, _, _, by simp [symC6.res, symR1.res]; omega, by simp [symC6.res, symR1.res]; omega,
        (stL.trans stC6).trans stR1, s4_pc, s4_2, ?_,
        (c_reg .x6 (by decide) (by decide)).trans ht1, (c_reg .x7 (by decide) (by decide)).trans ht2,
        (c_reg .x8 (by decide) (by decide)).trans hs0, ?_,
        (c_reg .x15 (by decide) (by decide)).trans ha5, (c_reg .x16 (by decide) (by decide)).trans ha6,
        (c_reg .x17 (by decide) (by decide)).trans ha7, (c_reg .x18 (by decide) (by decide)).trans hs2,
        (c_reg .x20 (by decide) (by decide)).trans hs4, (c_reg .x21 (by decide) (by decide)).trans hs5,
        (c_reg .x23 (by decide) (by decide)).trans hs7, (c_reg .x24 (by decide) (by decide)).trans hs8,
        (c_reg .x25 (by decide) (by decide)).trans hs9, s4_26, (c_reg .x27 (by decide) (by decide)).trans hs11,
        s4_30, s3c_mem⟩
      · rw [s4_5]; simp [c1w, hlast]
      · rw [s4_14]; simp [c6w, hlast]
  obtain ⟨s5, k5, cyc5, hk5, hc5, st5, p5, r5_2, r5_5, r5_6, r5_7, r5_8, r5_14, r5_15, r5_16, r5_17, r5_18, r5_20, r5_21,
    r5_23, r5_24, r5_25, r5_26, r5_27, r5_30, m5⟩ := h5_ex
  -- Block R2 (`0x36b0`, 11w) + `r != 1` branch -> `s6` at `0x36e4`
  have stR2 := symRun_safe_sound symR2 (codeAt_sa 51 11 (by decide)) s5 p5 trivial
  set s5b := symR2.res.toState s5 with hs5b
  set sh : Word := c1w <<< ((BitVec.ofNat 64 r).toNat % 64)
  set c0w : Word := cur0 - sh
  set cur0' : Word := cur0 + sh
  set c3w : Word := (1#64 <<< ((c5w + 0xfffffffffffffffd#64).toNat % 64)) + 0xffffffffffffffff#64
  set dw : Word := 1#64 <<< ((c5w + BitVec.ofNat 64 r).toNat % 64)
  set c4w : Word := cur7 - dw
  set c7w : Word := if r = 1 then c4w else cur7
  set d_upd : Word := if r = 1 then dw else dw <<< 1
  have h6_ex : ∃ s6 k6 cyc6, k6 ≤ 38 ∧ cyc6 ≤ 44 ∧ SafeSteps coldSignImage s k6 cyc6 s6 ∧
      s6.pc = 0x2718#64 ∧
      s6.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) ∧
      s6.getReg .x5 = c1w ∧ s6.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
      s6.getReg .x7 = BitVec.ofNat 64 rowA ∧ s6.getReg .x8 = BitVec.ofNat 64 t ∧
      s6.getReg .x10 = c0w ∧ s6.getReg .x11 = c3w ∧ s6.getReg .x12 = c4w ∧ s6.getReg .x13 = c7w ∧
      s6.getReg .x14 = c6w ∧
      s6.getReg .x15 = 7#64 ∧ s6.getReg .x16 = 0x10000#64 ∧ s6.getReg .x17 = 1#64 ∧
      s6.getReg .x18 = treeK t ∧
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
    have s5b_pc : s5b.pc = if s5.getReg .x25 == s5.getReg .x17 then 0x2718#64 else 0x2710#64 := rfl
    rw [r5_25, r5_17] at s5b_pc
    by_cases hr1' : r = 1
    · rw [hr1', show (BitVec.ofNat 64 1 == 1#64) = true from by decide, if_pos rfl] at s5b_pc
      refine ⟨s5b, _, _, by simp [symR2.res]; omega,
        by simp [symR2.res]; omega, st5.trans stR2, s5b_pc,
        r5_2, r5_5, r5_6, r5_7, r5_8, s5b_10, s5b_11, s5b_12, ?_, r5_14, r5_15, r5_16, r5_17, r5_18, r5_20, r5_21,
        s5b_23, r5_24, r5_25, r5_26, r5_27, r5_30, ?_, m5⟩
      · show s5b.getReg .x13 = c7w
        rw [s5b_13]; simp [c7w, hr1']
      · show s5b.getReg .x31 = d_upd
        rw [s5b_31]; simp [d_upd, hr1']
    · have hne1 : (BitVec.ofNat 64 r == 1#64) = false := by
        rw [beq_false_of_ne]; exact ofNat_ne hr1' (by omega) (by decide)
      rw [hne1, if_neg (by decide)] at s5b_pc
      have stGt := symRun_safe_sound symRgt1 (codeAt_sa 62 2 (by decide)) s5b s5b_pc trivial
      refine ⟨symRgt1.res.toState s5b, _, _, by simp [symR2.res, symRgt1.res]; omega,
        by simp [symR2.res, symRgt1.res]; omega, (st5.trans stR2).trans stGt, rfl,
        r5_2, r5_5, r5_6, r5_7, r5_8, s5b_10, s5b_11, s5b_12, ?_, r5_14, r5_15, r5_16, r5_17, r5_18, r5_20, r5_21,
        s5b_23, r5_24, r5_25, r5_26, r5_27, r5_30, ?_, m5⟩
      · rw [Result.toState, SymState.toState_getReg]
        simp only [symRgt1.res, RegFile.get, E.eval, BinOp.eval, c7w, hr1', ↓reduceIte]; exact r5_24
      · rw [Result.toState, SymState.toState_getReg]
        simp only [symRgt1.res, RegFile.get, E.eval, BinOp.eval, s5b_31, d_upd, hr1', ↓reduceIte]; rfl
  obtain ⟨s6, k6, cyc6, hk6, hc6, st6, p6, r6_2, r6_5, r6_6, r6_7, r6_8, r6_10, r6_11, r6_12, r6_13, r6_14,
    r6_15, r6_16, r6_17, r6_18, r6_20, r6_21, r6_23, r6_24, r6_25, r6_26, r6_27, r6_30, r6_31, m6⟩ := h6_ex
  -- Block R3 (`0x36e4`, 1w): the running column-7 value -> `s7` at `0x36e8` (`store_row`)
  have stR3 := symRun_safe_sound symR3 (codeAt_sa 64 1 (by decide)) s6 p6 trivial
  set s7 := symR3.res.toState s6 with hs7d
  set cur7' : Word := cur7 + d_upd
  have p7 : s7.pc = 0x271c#64 := rfl
  have r7_24 : s7.getReg .x24 = cur7' := by
    rw [hs7d, Result.toState, SymState.toState_getReg]
    simp only [symR3.res, RegFile.get, E.eval, BinOp.eval, r6_24, r6_31] <;> rfl
  have r7_2 : s7.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) := r6_2
  have r7_5 : s7.getReg .x5 = c1w := r6_5
  have r7_6 : s7.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) := r6_6
  have r7_7 : s7.getReg .x7 = BitVec.ofNat 64 rowA := r6_7
  have r7_8 : s7.getReg .x8 = BitVec.ofNat 64 t := r6_8
  have r7_10 : s7.getReg .x10 = c0w := r6_10
  have r7_11 : s7.getReg .x11 = c3w := r6_11
  have r7_12 : s7.getReg .x12 = c4w := r6_12
  have r7_13 : s7.getReg .x13 = c7w := r6_13
  have r7_14 : s7.getReg .x14 = c6w := r6_14
  have r7_15 : s7.getReg .x15 = 7#64 := r6_15
  have r7_16 : s7.getReg .x16 = 0x10000#64 := r6_16
  have r7_17 : s7.getReg .x17 = 1#64 := r6_17
  have r7_18 : s7.getReg .x18 = treeK t := r6_18
  have r7_20 : s7.getReg .x20 = BitVec.ofNat 64 (treeH t) := r6_20
  have r7_21 : s7.getReg .x21 = BitVec.ofNat 64 t >>> 2 := r6_21
  have r7_23 : s7.getReg .x23 = cur0' := r6_23
  have r7_25 : s7.getReg .x25 = BitVec.ofNat 64 r := r6_25
  have r7_26 : s7.getReg .x26 = c5w := r6_26
  have r7_27 : s7.getReg .x27 = 0xffe7f0#64 := r6_27
  have r7_30 : s7.getReg .x30 = c2w := r6_30
  have m7 : ∀ a, s7.getMem a = s.getMem a := m6
  have st7 := st6.trans stR3
  -- Block Store (`0x36e8`, 11w): 8 `sd`s + `t2 += 64; s9 += 1; bge s4, s9, row_lp`
  have hob : symStore.res.obligsSafe s7 := by
    simp only [Result.obligsSafe, symStore.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, r7_7, BitVec.add_zero, bv_ofNat_add]
    repeat' constructor
    all_goals first | exact addr_accessValid _ (by omega) (by omega) | trivial
  have stSt := symRun_safe_sound symStore (codeAt_sa 65 11 (by decide)) s7 p7 hob
  set u := symStore.res.toState s7 with hu
  have hu_pc : u.pc = if !BitVec.slt (BitVec.ofNat 64 (treeH t)) (BitVec.ofNat 64 (r + 1)) then 0x267c#64 else 0x2748#64 := by
    change (if !(s7.getReg .x20).slt (s7.getReg .x25 + 1#64) then 0x267c#64 else 0x2748#64) = _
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
    simp only [genRow, cur0, cur7, c0w, c1w, c2w, c3w, c4w, c5w, c6w, c6g, c7w, sh, dw, c5w, off]
  refine ⟨u, _, _, by simp [symR3.res, symStore.res]; omega, by simp [symR3.res, symStore.res]; omega, st7.trans stSt, ?_,
    r7_2, r7_6, ?_, r7_8, r7_15, r7_16, r7_17, r7_20, r7_21, by rw [hrs]; exact r7_23, by rw [hrs]; exact r7_24, ?_, r7_27,
    r7_18, by rw [hrw]; exact r7_12, ?_, ?_⟩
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
      s.pc = 0x267c#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t r) →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) →
      s.getReg .x7 = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * r) →
      s.getReg .x8 = BitVec.ofNat 64 t →
      s.getReg .x15 = 7#64 →
      s.getReg .x16 = 0x10000#64 →
      s.getReg .x17 = 1#64 →
      s.getReg .x18 = treeK t →
      s.getReg .x20 = BitVec.ofNat 64 (treeH t) →
      s.getReg .x21 = BitVec.ofNat 64 t >>> 2 →
      s.getReg .x23 = (rowState t (r - 1)).1 →
      s.getReg .x24 = (rowState t (r - 1)).2 →
      s.getReg .x25 = BitVec.ofNat 64 r →
      s.getReg .x27 = 0xffe7f0#64 →
      LebAt s →
      (∀ r' < r - 1, ∀ j < 8,
        s.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0) →
      ∃ u k cyc, k ≤ 70 * (n + 1) ∧ cyc ≤ 75 * (n + 1) ∧ SafeSteps coldSignImage s k cyc u ∧
        u.pc = 0x2748#64 ∧
        u.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + treeOff (t + 1)) ∧
        u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
        u.getReg .x8 = BitVec.ofNat 64 t ∧
        u.getReg .x15 = 7#64 ∧
        u.getReg .x16 = 0x10000#64 ∧
        u.getReg .x17 = 1#64 ∧
        u.getReg .x27 = 0xffe7f0#64 ∧
        u.getReg .x12 = (rowWords t (treeH t)).getD 4 0 ∧
        (∀ r' < treeH t, ∀ j < 8,
          u.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0) ∧
        (∀ a : Word, a.toNat < 0xffe7f0 + 640 * t + 64 * r ∨ 0xffe7f0 + 640 * t + 64 * (treeH t + 1) ≤ a.toNat →
          u.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro r s hrn hr1 hpc hsp ht1 ht2 hs0 ha5 ha6 ha7 hs2 hs4 hs5 hs7 hs8 hs9 hs11 hdata hprev
    have hrH : r = treeH t := by omega
    have htp := treeParam_ok t ht
    obtain ⟨u, k, cyc, hk, hcyc, hst, upc, u2, u6, _, u8, u15, u16, u17, _, _, _, _, _, u27, _, u12, uw, um⟩ :=
      row_step t r ht hr1 (by omega) s hpc hsp ht1 ht2 hs0 ha5 ha6 ha7 hs2 hs4 hs5 hs7 hs8 hs9 hs11 hdata
    refine ⟨u, k, cyc, by omega, by omega, hst, by rw [upc, if_neg (by omega)],
      by rw [u2]; unfold rowOff; congr 1; omega,
      u6, u8, u15, u16, u17, u27, by rw [← hrH]; exact u12, fun r' hr' j hj => ?_, fun a ha => um a (by omega)⟩
    by_cases heq : r' + 1 = r
    · rw [heq]; exact uw j hj
    · rw [um _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hprev r' (by omega) j hj
  | succ n ih =>
    intro r s hrn hr1 hpc hsp ht1 ht2 hs0 ha5 ha6 ha7 hs2 hs4 hs5 hs7 hs8 hs9 hs11 hdata hprev
    have htp := treeParam_ok t ht
    obtain ⟨s1, k1, c1, hk1, hc1, st1, p1, r1_2, r1_6, r1_7, r1_8, r1_15, r1_16, r1_17, r1_20, r1_21, r1_23, r1_24, r1_25, r1_27, r1_18, _, w1, m1⟩ :=
      row_step t r ht hr1 (by omega) s hpc hsp ht1 ht2 hs0 ha5 ha6 ha7 hs2 hs4 hs5 hs7 hs8 hs9 hs11 hdata
    have hdata1 : LebAt s1 := hdata.of_getMem_eq fun a ha => m1 a (.inr (by omega))
    have hprev1 : ∀ r' < r, ∀ j < 8,
        s1.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0 := by
      intro r' hr' j hj
      by_cases heq : r' + 1 = r
      · rw [heq]; exact w1 j hj
      · rw [m1 _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
        exact hprev r' (by omega) j hj
    obtain ⟨u, k2, c2, hk2, hc2, st2, upc, u2, u6, u8, u15, u16, u17, u27, u12, uw, um⟩ :=
      ih (r + 1) s1 (by omega) (by omega) (by rw [p1, if_pos (by omega)]) r1_2 r1_6 r1_7 r1_8 r1_15 r1_16 r1_17 r1_18
        r1_20 r1_21 r1_23 r1_24 r1_25 r1_27 hdata1 hprev1
    refine ⟨u, k1 + k2, c1 + c2, by omega, by omega, st1.trans st2, upc, u2, u6, u8, u15, u16, u17, u27, u12, uw, fun a ha => ?_⟩
    rw [um a (by omega), m1 a (by omega)]

/-- One full tree `t` (`tree_lp` at `0x3058` through `blt s0, 7, tree_lp` at `0x31d0`). -/
private theorem tree_step (t : Nat) (ht : t < 7) (s : MachineState) (hpc : s.pc = 0x2630#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + treeOff t))
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 t)
    (ha5 : s.getReg .x15 = 7#64) (ha6 : s.getReg .x16 = 0x10000#64) (ha7 : s.getReg .x17 = 1#64) (hs11 : s.getReg .x27 = 0xffe7f0#64)
    (hdata : LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 + 640 * t ≤ a.toNat → a.toNat < 0xffe7f0 + 640 * (t + 1) → s.getMem a = 0#64) :
    ∃ u k cyc, k ≤ 660 ∧ cyc ≤ 710 ∧ SafeSteps coldSignImage s k cyc u ∧
      u.pc = (if t + 1 < 7 then 0x2630#64 else 0x2754#64) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + treeOff (t + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * (t + 1)) ∧
      u.getReg .x8 = BitVec.ofNat 64 (t + 1) ∧
      u.getReg .x15 = 7#64 ∧ u.getReg .x16 = 0x10000#64 ∧ u.getReg .x17 = 1#64 ∧ u.getReg .x27 = 0xffe7f0#64 ∧
      u.getReg .x12 = (rowWords t (treeH t)).getD 4 0 ∧
      (∀ i < 80, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * i)) = msWordRaw (80 * t + i)) ∧
      (∀ a : Word, a.toNat < 0xffe7f0 + 640 * t ∨ 0xffe7f0 + 640 * (t + 1) ≤ a.toNat → u.getMem a = s.getMem a) := by
  have htp := treeParam_ok t ht
  have hoff_le : treeOff t + 4 ≤ 124 := by omega
  set off := treeOff t
  have hal : (0xfffd60 + off) % 2 = 0 := by have := treeOff_even t ht; omega
  obtain ⟨s1, st1, p1, r1_20, r1_ne, m1⟩ := lbu_step (rd := .x20) (rs1 := .x2) (off := 2#12) (A := 0xfffd60 + (off + 2))
    (by decide)
    (by rw [CodeAt.fetch_at codeAt_SG_sg_gen_a 6 0x00214a03#32 rfl s (by rw [hpc]; rfl)]; rfl)
    (by rw [hsp, show signExtend12 2#12 = 2#64 from rfl, bv_ofNat_add];
        exact congrArg (BitVec.ofNat 64) (by omega)) (by omega)
  have r1_20' : s1.getReg .x20 = (msParams.getD (off + 2) 0#8).zeroExtend 64 := by
    rw [r1_20, hdata (off+2) (by omega), sgData_ms (by omega)]
  obtain ⟨s2, st2, p2, r2_18, r2_ne, m2⟩ := lhu_step (rd := .x18) (rs1 := .x2) (off := 0#12) (A := 0xfffd60 + off)
    (by decide)
    (by rw [CodeAt.fetch_at codeAt_SG_sg_gen_a 7 0x00015903#32 rfl s1 (by rw [p1, hpc]; rfl)]; rfl)
    (by rw [r1_ne .x2 (by decide), hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero])
    hal (by omega)
  have r2_18' : s2.getReg .x18 = rowPair off := by
    rw [r2_18, getByte_of_memEq m1, getByte_of_memEq m1,
      show 0xfffd60 + off + 1 = 0xfffd60 + (off+1) by omega,
      hdata off (by omega), hdata (off+1) (by omega), sgData_ms (by omega), sgData_ms (by omega), rowPair]
  obtain ⟨sh, st3, p3, r3_19, r3_ne, m3⟩ := lbu_step (rd := .x19) (rs1 := .x2) (off := 3#12) (A := 0xfffd60 + (off + 3))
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
  have sh_20 : sh.getReg .x20 = (msParams.getD (off + 2) 0#8).zeroExtend 64 := by
    rw [r3_ne .x20 (by decide), r2_ne .x20 (by decide), r1_20']
  have ph' : sh.pc = 0x263c#64 := by rw [p3, p2, p1, hpc]; decide
  have hobH : symHdr.res.obligsSafe sh := by
    simp only [Result.obligsSafe, symHdr.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      sh_reg .x6 (by decide), ht1, BitVec.add_zero, bv_ofNat_add]
    repeat' constructor
    all_goals first | exact addr_accessValid _ (by omega) (by omega) | trivial
  have stH := symRun_safe_sound symHdr (codeAt_sa 9 16 (by decide)) sh ph' hobH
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
        sh_18, sh_19, sh_20, sh_reg .x8 (by decide), sh_reg .x15 (by decide), ha5, hs0]; try rfl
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
  obtain ⟨s5, kR, cR, hkR, hcR, stR, p5, r5_2, r5_6, r5_8, r5_15, r5_16, r5_17, r5_27, r5_12, wR, mR⟩ :=
    row_loop t ht (treeH t - 1) 1 s4 (by omega) le_rfl rfl
      (by rw [hs4_def, Result.toState, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_reg .x2 (by decide), hsp, bv_ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by simp [rowOff] <;> omega))
      ((sh_reg .x6 (by decide)).trans ht1)
      (by rw [hs4_def, Result.toState, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_reg .x6 (by decide), ht1, bv_ofNat_add])
      ((sh_reg .x8 (by decide)).trans hs0)
      ((sh_reg .x15 (by decide)).trans ha5) ((sh_reg .x16 (by decide)).trans ha6) ((sh_reg .x17 (by decide)).trans ha7)
      (by rw [hs4_def, Result.toState, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_18] <;> rfl)
      (by change sh.getReg .x20 &&& 127#64 = _; rw [sh_20]; exact htp.2.2.2.2)
      (by rw [hs4_def, Result.toState, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_reg .x8 (by decide), hs0]; rfl)
      rfl rfl rfl ((sh_reg .x27 (by decide)).trans hs11)
      (hdata.of_getMem_eq fun a ha => s4_out a (.inr (by omega)))
      (fun r' hr' => absurd hr' (Nat.not_lt_zero r'))
  -- Tree footer (`0x367c..0x368c`, 4w)
  have stN := symRun_safe_sound symNextTr (codeAt_sa 76 3 (by decide)) s5 p5 trivial
  set u := symNextTr.res.toState s5 with hu
  have hu_pc : u.pc = if BitVec.slt (BitVec.ofNat 64 (t + 1)) 7#64 then 0x2630#64 else 0x2754#64 := by
    change (if (s5.getReg .x8 + 1#64).slt (s5.getReg .x15) then 0x2630#64 else 0x2754#64) = _
    rw [r5_8, r5_15, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hslt7 : BitVec.slt (BitVec.ofNat 64 (t + 1)) 7#64 = decide (t + 1 < 7) :=
    slt_small (t + 1) (by omega) 7 (by decide)
  refine ⟨u, _, _, by simp [symHdr.res, symNextTr.res]; omega, by simp [symHdr.res, symNextTr.res]; omega,
    ((((st1.trans st2).trans st3).trans stH).trans stR).trans stN, ?_, r5_2, ?_, ?_, r5_15, r5_16, r5_17, r5_27, r5_12, ?_, ?_⟩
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
    ∀ n t (s : MachineState), t + n = 6 → s.pc = 0x2630#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + treeOff t) →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) →
      s.getReg .x8 = BitVec.ofNat 64 t →
      s.getReg .x15 = 7#64 → s.getReg .x16 = 0x10000#64 → s.getReg .x17 = 1#64 → s.getReg .x27 = 0xffe7f0#64 →
      LebAt s →
      (∀ k < 80 * t, s.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWordRaw k) →
      (∀ a : Word, 0xffe7f0 + 640 * t ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) →
      ∃ u k cyc, k ≤ 660 * (n + 1) ∧ cyc ≤ 710 * (n + 1) ∧ SafeSteps coldSignImage s k cyc u ∧
        u.pc = 0x2754#64 ∧
        u.getReg .x2 = 0xfffddc#64 ∧
        u.getReg .x6 = 0xfff970#64 ∧ u.getReg .x17 = 1#64 ∧
        u.getReg .x27 = 0xffe7f0#64 ∧
        u.getReg .x12 = (rowWords 6 (treeH 6)).getD 4 0 ∧
        (∀ k < 560, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWordRaw k) ∧
        (∀ a : Word, a.toNat < 0xffe7f0 + 640 * t ∨ 0xfff970 ≤ a.toNat → u.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro t s htn hpc hsp ht1 hs0 ha5 ha6 ha7 hs11 hdata hprev hzero
    obtain rfl : t = 6 := by omega
    obtain ⟨u, k, cyc, hk, hc, hst, upc, u2, u6, _, _, _, u17, u27, u12, uw, um⟩ :=
      tree_step 6 (by decide) s hpc hsp ht1 hs0 ha5 ha6 ha7 hs11 hdata (fun a h1 h2 => hzero a h1 (by omega))
    refine ⟨u, k, cyc, by omega, by omega, hst, by rw [upc]; rfl,
      by rw [u2, treeOff_7], u6, u17, u27, u12, fun i hi => ?_, fun a ha => um a (by omega)⟩
    by_cases h480 : i < 480
    · rw [um _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hprev i h480
    · have := uw (i - 480) (by omega)
      rwa [show 0xffe7f0 + 640 * 6 + 8 * (i - 480) = 0xffe7f0 + 8 * i by omega,
        show 80 * 6 + (i - 480) = i by omega] at this
  | succ n ih =>
    intro t s htn hpc hsp ht1 hs0 ha5 ha6 ha7 hs11 hdata hprev hzero
    obtain ⟨s1, k1, c1, hk1, hc1, st1, p1, r1_2, r1_6, r1_8, r1_15, r1_16, r1_17, r1_27, _, w1, m1⟩ :=
      tree_step t (by omega) s hpc hsp ht1 hs0 ha5 ha6 ha7 hs11 hdata (fun a h1 h2 => hzero a h1 (by omega))
    have hprev1 : ∀ k < 80 * (t + 1), s1.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWordRaw k := by
      intro k hk
      by_cases hlt : k < 80 * t
      · rw [m1 _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]; exact hprev k hlt
      · have := w1 (k - 80 * t) (by omega)
        rwa [show 0xffe7f0 + 640 * t + 8 * (k - 80 * t) = 0xffe7f0 + 8 * k by omega,
          show 80 * t + (k - 80 * t) = k by omega] at this
    obtain ⟨u, k2, c2, hk2, hc2, st2, upc, u2, u6, u17, u27, u12, uw, um⟩ :=
      ih (t + 1) s1 (by omega) (by rw [p1, if_pos (by omega)]) r1_2 r1_6 r1_8 r1_15 r1_16 r1_17 r1_27
        (hdata.of_getMem_eq fun a ha => m1 a (.inr (by omega))) hprev1
        (fun a h1 h2 => (m1 a (.inr h1)).trans (hzero a (by omega) h2))
    refine ⟨u, k1 + k2, c1 + c2, by omega, by omega, st1.trans st2, upc, u2, u6, u17, u27, u12, uw, fun a ha => ?_⟩
    rw [um a (by omega), m1 a (by omega)]


shrincs_block symPatch := symRun { noAlias := true } ((CODE_SG_mt_boot.drop 79).take 7) 0x2754#64 8

/-- From the start of the table generator to the attached startup decoder. -/
theorem generate (s : MachineState) (hpc : s.pc = SG_PC_sg_gen_a)
    (hsp : s.getReg .x2 = 0xfffd60#64) (hs0 : s.getReg .x8 = 0#64) (hleb : LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ u k cyc, k ≤ 4650 ∧ cyc ≤ 5000 ∧ SafeSteps coldSignImage s k cyc u ∧
      u.pc = 0x2770#64 ∧ u.getReg .x2 = 0xfffddc#64 ∧ u.getReg .x6 = 0xfff970#64 ∧ u.getReg .x17 = 1#64 ∧
      u.getReg .x27 = 0xffe7f0#64 ∧
      (∀ k < 560, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8*k)) = msWords.getD k 0) ∧
      (∀ a : Word, a.toNat < 0xffe7f0 ∨ 0xfff970 ≤ a.toNat → u.getMem a = s.getMem a) := by
  have st := symRun_safe_sound symInit (codeAt_sa 0 6 (by decide)) s hpc trivial
  set s1 := symInit.res.toState s
  obtain ⟨u0, k, c, hk, hc, hrun, hp, rs, rd, r17, r27, r12', table, mem⟩ :=
    tree_loop 6 0 s1 rfl rfl (by change s.getReg .x2 = _; rw [hsp]; rfl) rfl
      (by change s.getReg .x8 = _; rw [hs0]) rfl rfl rfl rfl
      (hleb.of_getMem_eq fun _ _ => rfl) (fun k hk => absurd hk (Nat.not_lt_zero k)) hzero
  have hobP : symPatch.res.obligsSafe u0 := by
    simp only [Result.obligsSafe, symPatch.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, r27, rd]; decide
  have stP := symRun_safe_sound symPatch (CodeAt.sub (codeAt_cold codeAt_SG_sg_mt_boot) 79 7 (by decide)) u0 hp hobP
  set u := symPatch.res.toState u0 with hu_def
  refine ⟨u, _, _, by simp [symInit.res, symPatch.res]; omega, by simp [symInit.res, symPatch.res]; omega,
    (st.trans hrun).trans stP, rfl,
    (SymState.regsPreserved (clob := [.x5]) rfl u0 _ .x2 (by decide)).trans rs,
    (SymState.regsPreserved (clob := [.x5]) rfl u0 _ .x6 (by decide)).trans rd,
    (SymState.regsPreserved (clob := [.x5]) rfl u0 _ .x17 (by decide)).trans r17,
    (SymState.regsPreserved (clob := [.x5]) rfl u0 _ .x27 (by decide)).trans r27, ?_, ?_⟩
  · intro i hi
    rw [hu_def, Result.toState, SymState.toState_getMem]
    simp only [symPatch.res, memEval, Addr.eval, Addr.toE, E.eval, BinOp.eval, r27, rd]
    have ha159 : (0xffe7f0#64 + 1272#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 159) := by decide
    have ha311 : (0xfff970#64 + 18446744073709549624#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 311) := by decide
    have ha522 : (0xfff970#64 + 18446744073709551312#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 522) := by decide
    rw [ha159, ha311, ha522]
    by_cases h522 : i = 522
    · subst h522; rw [if_pos rfl]; decide +kernel
    rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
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
        simp [msWordRaw, h159, h311, h522]
  · intro a ha
    rw [hu_def, Result.toState, SymState.toState_getMem]
    simp only [symPatch.res, memEval, Addr.eval, E.eval, r27, rd]
    have hne1 : a ≠ (0xfff970#64 + 18446744073709549624#64 : Word) := fun h => by subst h; revert ha; decide
    have hne2 : a ≠ (0xffe7f0#64 + 1272#64 : Word) := fun h => by subst h; revert ha; decide
    have hne3 : a ≠ (0xfff970#64 + 18446744073709551312#64 : Word) := fun h => by subst h; revert ha; decide
    rw [if_neg hne3, if_neg hne1, if_neg hne2]
    exact (mem a ha).trans rfl

end ShrincsGolfCandidate.S2769.Machine.SgGen
