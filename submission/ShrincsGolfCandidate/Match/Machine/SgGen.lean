import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.DataBoot
import ShrincsGolfCandidate.Match.Machine.Dig

set_option Elab.async false

/-!
# Relocatable Sign Search-Table Generator & Full Table Boot (`SgGen.lean`)

100% PC-relocatable (`{img : Image} {P : Word → Prop} {R : Word}`), shared verbatim between
Wave 1 native Sign (`P = fun _ => True`) and Wave 2 Hybrid VM Sign (`P = ColdPC`).
Reconstructs all 6,928 B of Sign's runtime tables (`r0/r1/r14`, 560-dword `msWords`, `mt`, `roWords`)
from 657 B `sgData` at `0xfffd60` in `≤ 18,500` steps (`≤ 19,000` cycles).
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

/-! ### Data facts & pure `msWords` generator -/

theorem data_length : sgData.length = 657 := by decide +kernel

/-- All 657 bytes of `sgData` sit at `SG_DB = 0xfffd60`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 657, s.getByte (BitVec.ofNat 64 (0xfffd60 + i)) = sgData.getD i 0#8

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
/-- Byte offset in `msParams` where tree `t`'s 4-byte header starts (`treeOff 7 = 138`). -/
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

def treeR (t : Nat) : Word :=
  (msParams.getD (treeOff t + 3) 0#8).zeroExtend 64 + ((BitVec.ofNat 64 t >>> 2) <<< 8)

/-- Pure RV64IM-exact computation of row `r` (`1 ≤ r ≤ H`) of tree `t` from `msParams` at `off`. -/
def genRow (t H r : Nat) (cur0 cur7 : Word) (off : Nat) : List Word × Word × Word :=
  let c5 := rowC5 off (r = 1)
  let c2 := rowC2 off (r = 1)
  let isFts : Word := BitVec.ofNat 64 t >>> 2
  let Rw : Word := treeR t
  let rw : Word := BitVec.ofNat 64 r
  let hw : Word := BitVec.ofNat 64 H
  let c1 : Word :=
    if isFts ≠ 0#64 ∧ 4 ≤ r then Rw * 24#64
    else if r = H then (c2 * 48#64) >>> 1 else c2 * 48#64
  let sh : Word :=
    if isFts ≠ 0#64 ∧ 4 ≤ r then c1 <<< 4 else c1 <<< (rw.toNat % 64)
  let c0 : Word := cur0 - sh
  let cur0' : Word := if isFts ≠ 0#64 ∧ 4 ≤ r then cur0 else cur0 + sh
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
  let isFts : Word := BitVec.ofNat 64 t >>> 2
  let hasOff : Word := if (0#64 : Word).ult (BitVec.ofNat 64 t ^^^ 3#64) then 1#64 else 0#64
  [tip0, treeR t, (isFts <<< 7) - isFts, hasOff]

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

theorem ult_4 : ∀ r < 16,
    BitVec.ult (BitVec.ofNat 64 r) 4#64 = decide (r < 4) := by decide

theorem hdrWords_eq : ∀ t < 7, ∀ j < 4,
    (hdrWords t).getD j 0 = msWordRaw (80 * t + j) := by decide +kernel

theorem hdrZero_eq : ∀ t < 7, ∀ j < 4,
    msWordRaw (80 * t + 4 + j) = 0#64 := by decide +kernel

private theorem check_rowWords_eq_0 : ∀ r < 9, ∀ j < 8,
    (if r < treeH 0 then (rowWords 0 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (80 * 0 + 8 * (r + 1) + j) := by decide +kernel
private theorem check_rowWords_eq_1 : ∀ r < 9, ∀ j < 8,
    (if r < treeH 1 then (rowWords 1 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (80 * 1 + 8 * (r + 1) + j) := by decide +kernel
private theorem check_rowWords_eq_2 : ∀ r < 9, ∀ j < 8,
    (if r < treeH 2 then (rowWords 2 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (80 * 2 + 8 * (r + 1) + j) := by decide +kernel
private theorem check_rowWords_eq_3 : ∀ r < 9, ∀ j < 8,
    (if r < treeH 3 then (rowWords 3 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (80 * 3 + 8 * (r + 1) + j) := by decide +kernel
private theorem check_rowWords_eq_4 : ∀ r < 9, ∀ j < 8,
    (if r < treeH 4 then (rowWords 4 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (80 * 4 + 8 * (r + 1) + j) := by decide +kernel
private theorem check_rowWords_eq_5 : ∀ r < 9, ∀ j < 8,
    (if r < treeH 5 then (rowWords 5 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (80 * 5 + 8 * (r + 1) + j) := by decide +kernel
private theorem check_rowWords_eq_6 : ∀ r < 9, ∀ j < 8,
    (if r < treeH 6 then (rowWords 6 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (80 * 6 + 8 * (r + 1) + j) := by decide +kernel

theorem rowWords_eq : ∀ t < 7, ∀ r < 9, ∀ j < 8,
    (if r < treeH t then (rowWords t (r + 1)).getD j 0 else 0#64) =
      msWordRaw (80 * t + 8 * (r + 1) + j) := by
  intro t h
  interval_cases t
  · exact check_rowWords_eq_0
  · exact check_rowWords_eq_1
  · exact check_rowWords_eq_2
  · exact check_rowWords_eq_3
  · exact check_rowWords_eq_4
  · exact check_rowWords_eq_5
  · exact check_rowWords_eq_6

private theorem bytes_get (a b : List (BitVec 8)) (off count : Nat)
    (he : (a.drop off).take count = b.take count) (i : Nat) (hi : i < count) :
    a.getD (off + i) 0#8 = b.getD i 0#8 := by
  have h := congrArg (fun z => z[i]?) he
  simp only [List.getElem?_take, if_pos hi, List.getElem?_drop] at h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h]

private theorem sgData_ms_all : ∀ i < 138, sgData.getD i 0#8 = msParams.getD i 0#8 := by
  simpa only [Nat.zero_add] using bytes_get sgData msParams 0 138 (by decide +kernel)
private theorem sgData_ms {i : Nat} (hi : i < 138) : sgData.getD i 0#8 = msParams.getD i 0#8 := sgData_ms_all i hi

private theorem sgData_mt_all : ∀ i < 142, sgData.getD (138 + i) 0#8 = mtPacked.getD i 0#8 := bytes_get sgData mtPacked 138 142 (by decide +kernel)
private theorem sgData_vf_all : ∀ i < 375, sgData.getD (280 + i) 0#8 = vfData.getD i 0#8 := bytes_get sgData vfData 280 375 (by decide +kernel)

/-! ### Relocatable code definitions (`96w` `sgGenCore`, `3w` `sgMtPrep`, `156w` `sgBootBody`) -/

def sgGenCore : List (BitVec 32) := [
  0x00ffe337#32, 0x7f030313#32, 0x00030d93#32, 0x00100893#32, 0x01089813#32,
  0x00214a03#32, 0x00015903#32, 0x00314983#32, 0x00344b13#32, 0x01603b33#32,
  0x00245a93#32, 0x008a9f93#32, 0x01f989b3#32, 0x00410113#32, 0x01233023#32,
  0x01333423#32, 0x007a9f93#32, 0x415f8fb3#32, 0x01f33823#32, 0x01633c23#32,
  0x00190bb7#32, 0x005b8c37#32, 0x00100c93#32, 0x04030393#32, 0x011c9a63#32,
  0x00015f03#32, 0x00214d03#32, 0x00410113#32, 0x0140006f#32, 0x00015f03#32,
  0x00ff7d13#32, 0x004f5f13#32, 0x00210113#32, 0x020a8063#32, 0x004cbf93#32,
  0x000f9c63#32, 0x01800293#32, 0x025982b3#32, 0x00429f93#32, 0x41fb8533#32,
  0x0200006f#32, 0x03000293#32, 0x025f02b3#32, 0x014c9463#32, 0x0012d293#32,
  0x01929fb3#32, 0x41fb8533#32, 0x01fb8bb3#32, 0xffdd0f93#32, 0x01f895b3#32,
  0xfff58593#32, 0x019d0633#32, 0x00c89fb3#32, 0x41fc0633#32, 0x000c0693#32,
  0x011c9663#32, 0x00060693#32, 0x0080006f#32, 0x001f9f93#32, 0x01fc0c33#32,
  0x419a0733#32, 0x000a8863#32, 0x00071663#32, 0x50000713#32, 0x02c0006f#32,
  0x41570733#32, 0x01c71713#32, 0x00aa9f93#32, 0x01f70733#32, 0x20070713#32,
  0x000a9663#32, 0x00c41f93#32, 0x01f70733#32, 0x01981fb3#32, 0x41f70733#32,
  0x00a3b023#32, 0x0053b423#32, 0x01e3b823#32, 0x00b3bc23#32, 0x02c3b023#32,
  0x03a3b423#32, 0x02e3b823#32, 0x02d3bc23#32, 0x04038393#32, 0x001c8c93#32,
  0xf19a56e3#32, 0x28030313#32, 0x00140413#32, 0x00700f93#32, 0xebf448e3#32,
  0x4f8db283#32, 0xf0028293#32, 0x4e5dbc23#32, 0x83833283#32, 0xce028293#32,
  0x82533c23#32
]

def sgMtPrep : List (BitVec 32) := [0x01000237#32, 0xd00d8313#32, 0x00400f93#32]

def sgBootBody : List (BitVec 32) :=
  sgGenCore ++ sgMtPrep ++ MtExpand.bodyWords ++ Rodec.rodecCode ++ NibbleTail.vfWords

/-! ### `lbu` / `lhu` helpers & relocatable symbolic blocks -/

private theorem lbu_step {img : Image} {P : Word → Prop} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12} {A : Nat}
    (hrd : rd ≠ .x0) (hP : P s.pc) (hlo : VM_HI ≤ A)
    (hf : fetch img s = some (.base (.LBU rd rs1 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A)
    (hlt : A + 1 ≤ 0x1000000) :
    ∃ t, PSteps img P s 1 1 t ∧ t.pc = s.pc + 4#64 ∧
      t.getReg rd = (s.getByte (BitVec.ofNat 64 A)).zeroExtend 64 ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true := by
    rw [hA]; apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hst := NibbleTail.PSteps.of_lbu (P := P) hP hf hv (by rw [hA]; exact NibbleTail.safeRange_hi_1 hlo (by omega))
  refine ⟨_, hst, rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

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

private theorem lhu_step {img : Image} {P : Word → Prop} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12} {A : Nat}
    (hrd : rd ≠ .x0) (hP : P s.pc) (hlo : VM_HI ≤ A)
    (hf : fetch img s = some (.base (.LHU rd rs1 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A)
    (ha : A % 2 = 0) (hlt : A + 2 ≤ 0x1000000) :
    ∃ t, PSteps img P s 1 1 t ∧ t.pc = s.pc + 4#64 ∧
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
  refine ⟨_, PSteps.step hf hs (by change SafeWord (s.getReg rs1 + signExtend12 off); rw [hA]; exact NibbleTail.safeRange_hi_1 hlo (by omega)) hP (PSteps.refl _), rfl, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hA, getHalfword_eq_bytes s A ha (by omega)]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  · rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private def sgBlk (i n : Nat) : List (BitVec 32) := (sgGenCore.drop i).take n

shrincs_block symInit      := symRun {} (sgBlk 0 5)   0x1000#64 6
shrincs_block symHdr       := symRun {} (sgBlk 8 16)  0x1000#64 18
shrincs_block symRowBranch := symRun {} (sgBlk 24 1)  0x1000#64 2
shrincs_block symRowFirst  := symRun {} (sgBlk 27 2)  0x1000#64 3
shrincs_block symRowSmall  := symRun {} (sgBlk 30 3)  0x1000#64 4
shrincs_block symFtsC1a    := symRun {} (sgBlk 33 1)  0x1000#64 2
shrincs_block symFtsC1b    := symRun {} (sgBlk 34 2)  0x1000#64 3
shrincs_block symFtsC1c    := symRun {} (sgBlk 36 5)  0x1000#64 6
shrincs_block symR1        := symRun {} (sgBlk 41 3)  0x1000#64 4
shrincs_block symLast      := symRun {} (sgBlk 44 1)  0x1000#64 2
shrincs_block symC0Norm    := symRun {} (sgBlk 45 3)  0x1000#64 4
shrincs_block symR2        := symRun {} (sgBlk 48 8)  0x1000#64 10
shrincs_block symReq1      := symRun {} (sgBlk 56 2)  0x1000#64 3
shrincs_block symRgt1      := symRun {} (sgBlk 58 1)  0x1000#64 2
shrincs_block symR3        := symRun {} (sgBlk 59 3)  0x1000#64 4
shrincs_block symFtsChk    := symRun {} (sgBlk 62 1)  0x1000#64 2
shrincs_block symFtsLast   := symRun {} (sgBlk 63 2)  0x1000#64 3
shrincs_block symC6Com     := symRun {} (sgBlk 65 6)  0x1000#64 7
shrincs_block symC6T       := symRun {} (sgBlk 71 2)  0x1000#64 3
shrincs_block symC6Sub     := symRun {} (sgBlk 73 2)  0x1000#64 3
shrincs_block symStore     := symRun {} (sgBlk 75 11) 0x1000#64 12
shrincs_block symNextTr    := symRun {} (sgBlk 86 4)  0x1000#64 5
shrincs_block symPatch     := symRun { noAlias := true } (sgBlk 90 6) 0x1000#64 8
shrincs_block symMtPrep    := symRun {} sgMtPrep 0x1000#64 4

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

private theorem row_load {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 96, P (R + BitVec.ofNat 64 (4 * i)))
    (t r : Nat) (ht : t < 7) (hr : 1 ≤ r) (hrH : r ≤ treeH t)
    (s : MachineState) (hpc : s.pc = R + 96#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t r))
    (ha7 : s.getReg .x17 = 1#64) (hs9 : s.getReg .x25 = BitVec.ofNat 64 r) (hdata : LebAt s) :
    ∃ u k, k ≤ 6 ∧ PSteps img P s k k u ∧ u.pc = R + 132#64 ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) ∧
      u.getReg .x26 = rowC5 (rowOff t r) (r = 1) ∧ u.getReg .x30 = rowC2 (rowOff t r) (r = 1) ∧
      (∀ reg, reg ∉ [Reg.x2, .x26, .x30] → u.getReg reg = s.getReg reg) ∧
      (∀ a, u.getMem a = s.getMem a) := by
  have htp := treeParam_ok t ht
  have hal := treeOff_even t ht
  set off := rowOff t r with hoff
  have hal' : (0xfffd60 + off) % 2 = 0 := by unfold rowOff at hoff; split at hoff <;> omega
  have hb := symRun_psteps_reloc symRowBranch (by decide) (CodeAt.sub hcode 24 1 (by decide))
    (NibbleTail.hP_sub (k := 24) (m := 1) hP (by decide)) s hpc trivial
  let v := symRowBranch.res.st.toState s (symRowBranch.res.pc.eval s + (R + 96#64 - 0x1000#64))
  have vp : v.pc = if r = 1 then R + 100#64 else R + 116#64 := by
    have raw : v.pc = (if s.getReg .x25 != s.getReg .x17 then 4116#64 else 4100#64) + (R + 96#64 - 0x1000#64) := rfl
    rw [raw, hs9, ha7]
    by_cases he : r = 1
    · subst r; simp [NibbleTail.pc_reloc R 4100#64 96#64 100#64 (by decide)]
    · have hn : (BitVec.ofNat 64 r : Word) ≠ 1#64 := ofNat_ne he (by omega) (by decide)
      rw [bne_iff_ne.mpr hn]; simp [he, NibbleTail.pc_reloc R 4116#64 96#64 116#64 (by decide)]
  have hmem : ∀ a, v.getMem a = s.getMem a := fun _ => rfl
  have hv : ∀ reg, v.getReg reg = s.getReg reg := fun reg =>
    (SymState.regsPreserved (clob := []) (by decide : regFilePreserved [] symRowBranch.res.st.regs = true) s _) reg (by simp)
  have hbound : off + (if r = 1 then 4 else 2) ≤ 138 := by
    subst off; unfold rowOff; split <;> omega
  by_cases he : r = 1
  · rw [if_pos he] at hbound
    have vp1 : v.pc = R + 100#64 := by rw [vp, if_pos he]
    obtain ⟨x, hx, px, rx, rxne, mx⟩ := lhu_step (img := img) (P := P) (rd := .x30) (rs1 := .x2) (off := 0#12) (A := 0xfffd60 + off)
      (by decide) (by rw [vp1]; exact hP 25 (by decide)) (by unfold VM_HI; omega)
      (by rw [CodeAt.fetch_at hcode 25 0x00015f03#32 rfl v vp1]; rfl)
      (by rw [hv .x2, hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero])
      hal' (by omega)
    have px1 : x.pc = R + 104#64 := px.trans (by rw [vp1]; exact NibbleTail.pc_add_const R 100#64 4#64 104#64 (by decide))
    have hxs : x.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + off) := (rxne .x2 (by decide)).trans ((hv .x2).trans hsp)
    obtain ⟨y, hy, py, ry, ryne, my⟩ := lbu_step (img := img) (P := P) (rd := .x26) (rs1 := .x2) (off := 2#12) (A := 0xfffd60 + (off + 2))
      (by decide) (by rw [px1]; exact hP 26 (by decide)) (by unfold VM_HI; omega)
      (by rw [CodeAt.fetch_at hcode 26 0x00214d03#32 rfl x px1]; rfl)
      (by rw [hxs, show signExtend12 2#12 = 2#64 from rfl, bv_ofNat_add]; congr 1)
      (by omega)
    have py1 : y.pc = R + 108#64 := py.trans (by rw [px1]; exact NibbleTail.pc_add_const R 104#64 4#64 108#64 (by decide))
    have hz := symRun_psteps_reloc symRowFirst (by decide) (CodeAt.sub hcode 27 2 (by decide))
      (NibbleTail.hP_sub (k := 27) (m := 2) hP (by decide)) y py1 trivial
    let u := symRowFirst.res.st.toState y (symRowFirst.res.pc.eval y + (R + 108#64 - 0x1000#64))
    have hmemx : ∀ a, x.getMem a = s.getMem a := fun a => (mx a).trans (hmem a)
    refine ⟨u, 5, by decide, (((hb.trans hx).trans hy).trans hz),
      by change 4120#64 + (R + 108#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4120#64 108#64 132#64 (by decide),
      ?_, ?_, ?_, ?_, ?_⟩
    · change y.getReg .x2 + 4#64 = _
      rw [ryne .x2 (by decide), hxs, bv_ofNat_add, hoff]
      congr 1; unfold rowOff; rw [if_pos he, if_neg (by omega)]; omega
    · change y.getReg .x26 = _
      rw [ry, getByte_of_memEq hmemx, hdata (off + 2) (by omega), sgData_ms (by omega), rowC5, if_pos he]
    · change y.getReg .x30 = _
      rw [ryne .x30 (by decide), rx, getByte_of_memEq hmem, getByte_of_memEq hmem,
        show 0xfffd60 + off + 1 = 0xfffd60 + (off + 1) by omega,
        hdata off (by omega), hdata (off + 1) (by omega), sgData_ms (by omega), sgData_ms (by omega),
        rowC2, if_pos he, rowPair]
    · intro reg h
      have h2 : reg ≠ .x2 := fun e => h (by simp [e])
      have h26 : reg ≠ .x26 := fun e => h (by simp [e])
      have h30 : reg ≠ .x30 := fun e => h (by simp [e])
      have hr := SymState.regsPreserved (clob := [.x2])
        (by decide : regFilePreserved [.x2] symRowFirst.res.st.regs = true) y (symRowFirst.res.pc.eval y + (R + 108#64 - 0x1000#64))
      exact (hr reg (by simpa using h2)).trans ((ryne reg h26).trans ((rxne reg h30).trans (hv reg)))
    · intro a; exact (my a).trans (hmemx a)
  · rw [if_neg he] at hbound
    have vp1 : v.pc = R + 116#64 := by rw [vp, if_neg he]
    obtain ⟨x, hx, px, rx, rxne, mx⟩ := lhu_step (img := img) (P := P) (rd := .x30) (rs1 := .x2) (off := 0#12) (A := 0xfffd60 + off)
      (by decide) (by rw [vp1]; exact hP 29 (by decide)) (by unfold VM_HI; omega)
      (by rw [CodeAt.fetch_at hcode 29 0x00015f03#32 rfl v vp1]; rfl)
      (by rw [hv .x2, hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero])
      hal' (by omega)
    have px1 : x.pc = R + 120#64 := px.trans (by rw [vp1]; exact NibbleTail.pc_add_const R 116#64 4#64 120#64 (by decide))
    have hz := symRun_psteps_reloc symRowSmall (by decide) (CodeAt.sub hcode 30 3 (by decide))
      (NibbleTail.hP_sub (k := 30) (m := 3) hP (by decide)) x px1 trivial
    let u := symRowSmall.res.st.toState x (symRowSmall.res.pc.eval x + (R + 120#64 - 0x1000#64))
    have hxs : x.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + off) := (rxne .x2 (by decide)).trans ((hv .x2).trans hsp)
    have r30 : x.getReg .x30 = rowPair off := by
      rw [rx, getByte_of_memEq hmem, getByte_of_memEq hmem,
        show 0xfffd60 + off + 1 = 0xfffd60 + (off + 1) by omega,
        hdata off (by omega), hdata (off + 1) (by omega), sgData_ms (by omega), sgData_ms (by omega), rowPair]
    refine ⟨u, 5, by decide, ((hb.trans hx).trans hz),
      by change 4108#64 + (R + 120#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4108#64 120#64 132#64 (by decide),
      ?_, ?_, ?_, ?_, ?_⟩
    · change x.getReg .x2 + 2#64 = _
      rw [hxs, bv_ofNat_add, hoff]
      congr 1; unfold rowOff; rw [if_neg he, if_neg (by omega)]; omega
    · change x.getReg .x30 &&& 15#64 = _; rw [r30, rowC5, if_neg he]
    · change x.getReg .x30 >>> 4 = _; rw [r30, rowC2, if_neg he]
    · intro reg h
      have h30 : reg ≠ .x30 := fun e => h (by simp [e])
      have hr := SymState.regsPreserved (clob := [.x2, .x26, .x30])
        (by decide : regFilePreserved [.x2, .x26, .x30] symRowSmall.res.st.regs = true) x (symRowSmall.res.pc.eval x + (R + 120#64 - 0x1000#64))
      exact (hr reg h).trans ((rxne reg h30).trans (hv reg))
    · intro a; exact (mx a).trans (hmem a)

set_option maxHeartbeats 1600000 in
private theorem row_step {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 96, P (R + BitVec.ofNat 64 (4 * i)))
    (t r : Nat) (ht : t < 7) (hr1 : 1 ≤ r) (hrH : r ≤ treeH t)
    (s : MachineState) (hpc : s.pc = R + 96#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t r))
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t))
    (ht2 : s.getReg .x7 = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * r))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 t)
    (ha6 : s.getReg .x16 = 0x10000#64)
    (ha7 : s.getReg .x17 = 1#64)
    (hs3 : s.getReg .x19 = treeR t)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 (treeH t))
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 t >>> 2)
    (hs7 : s.getReg .x23 = (rowState t (r - 1)).1)
    (hs8 : s.getReg .x24 = (rowState t (r - 1)).2)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 r)
    (hs11 : s.getReg .x27 = 0xffe7f0#64)
    (hdata : LebAt s) :
    ∃ u k cyc, k ≤ 75 ∧ cyc ≤ 80 ∧ PSteps img P s k cyc u ∧
      u.pc = (if r < treeH t then R + 96#64 else R + 344#64) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
      u.getReg .x7 = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * (r + 1)) ∧
      u.getReg .x8 = BitVec.ofNat 64 t ∧
      u.getReg .x16 = 0x10000#64 ∧
      u.getReg .x17 = 1#64 ∧
      u.getReg .x19 = treeR t ∧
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
  set isFts : Word := BitVec.ofNat 64 t >>> 2
  set c1w : Word := if isFts ≠ 0#64 ∧ 4 ≤ r then treeR t * 24#64
    else if r = treeH t then (c2w * 48#64) >>> 1 else c2w * 48#64
  set sh : Word := if isFts ≠ 0#64 ∧ 4 ≤ r then c1w <<< 4 else c1w <<< ((BitVec.ofNat 64 r).toNat % 64)
  set c0w : Word := cur0 - sh
  set cur0' : Word := if isFts ≠ 0#64 ∧ 4 ≤ r then cur0 else cur0 + sh
  obtain ⟨s3, kL, hkL, stL, p3', s3_2, s3_26, s3_30, s3_reg, s3_mem⟩ :=
    row_load hcode hP t r ht hr1 hrH s hpc hsp ha7 hs9 hdata
  -- Step 1: c1, c0, cur0' (`[33..47]`, `R + 132 -> R + 192`)
  have h5_ex : ∃ s5 k5 cyc5, k5 ≤ 16 ∧ cyc5 ≤ 19 ∧ PSteps img P s k5 cyc5 s5 ∧
      s5.pc = R + 192#64 ∧
      s5.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) ∧
      s5.getReg .x5 = c1w ∧
      s5.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
      s5.getReg .x7 = BitVec.ofNat 64 rowA ∧
      s5.getReg .x8 = BitVec.ofNat 64 t ∧
      s5.getReg .x10 = c0w ∧
      s5.getReg .x16 = 0x10000#64 ∧
      s5.getReg .x17 = 1#64 ∧
      s5.getReg .x19 = treeR t ∧
      s5.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧
      s5.getReg .x21 = isFts ∧
      s5.getReg .x23 = cur0' ∧
      s5.getReg .x24 = cur7 ∧
      s5.getReg .x25 = BitVec.ofNat 64 r ∧
      s5.getReg .x26 = c5w ∧
      s5.getReg .x27 = 0xffe7f0#64 ∧
      s5.getReg .x30 = c2w ∧
      (∀ a, s5.getMem a = s.getMem a) := by
    have do_norm : ∀ (u0 : MachineState) (ku cu : Nat),
        ku ≤ 9 → cu ≤ 9 → PSteps img P s ku cu u0 → u0.pc = R + 164#64 →
        ¬ (isFts ≠ 0#64 ∧ 4 ≤ r) →
        u0.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) →
        u0.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) →
        u0.getReg .x7 = BitVec.ofNat 64 rowA → u0.getReg .x8 = BitVec.ofNat 64 t →
        u0.getReg .x16 = 0x10000#64 → u0.getReg .x17 = 1#64 → u0.getReg .x19 = treeR t →
        u0.getReg .x20 = BitVec.ofNat 64 (treeH t) → u0.getReg .x21 = isFts →
        u0.getReg .x23 = cur0 → u0.getReg .x24 = cur7 → u0.getReg .x25 = BitVec.ofNat 64 r →
        u0.getReg .x26 = c5w → u0.getReg .x27 = 0xffe7f0#64 → u0.getReg .x30 = c2w →
        (∀ a, u0.getMem a = s.getMem a) →
        ∃ s5 k5 cyc5, k5 ≤ 16 ∧ cyc5 ≤ 19 ∧ PSteps img P s k5 cyc5 s5 ∧
          s5.pc = R + 192#64 ∧
          s5.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) ∧
          s5.getReg .x5 = c1w ∧ s5.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
          s5.getReg .x7 = BitVec.ofNat 64 rowA ∧ s5.getReg .x8 = BitVec.ofNat 64 t ∧
          s5.getReg .x10 = c0w ∧ s5.getReg .x16 = 0x10000#64 ∧ s5.getReg .x17 = 1#64 ∧
          s5.getReg .x19 = treeR t ∧ s5.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧
          s5.getReg .x21 = isFts ∧ s5.getReg .x23 = cur0' ∧ s5.getReg .x24 = cur7 ∧
          s5.getReg .x25 = BitVec.ofNat 64 r ∧ s5.getReg .x26 = c5w ∧
          s5.getReg .x27 = 0xffe7f0#64 ∧ s5.getReg .x30 = c2w ∧ (∀ a, s5.getMem a = s.getMem a) := by
      intro u0 ku cu hku hcu stu0 pu0 hnot hu2 u6 u7 u8 u16 u17 u19 u20 u21 u23 u24 u25 u26 u27 u30 um
      have stR1 := symRun_psteps_reloc symR1 (by decide) (CodeAt.sub hcode 41 3 (by decide))
        (NibbleTail.hP_sub (k := 41) (m := 3) hP (by decide)) u0 pu0 trivial
      set u1 := symR1.res.st.toState u0 (symR1.res.pc.eval u0 + (R + 164#64 - 0x1000#64)) with hu1
      have u1_5 : u1.getReg .x5 = c2w * 48#64 := by
        rw [hu1, SymState.toState_getReg]; simp only [symR1.res, RegFile.get, E.eval, BinOp.eval, u30]
      have u1_pc : u1.pc = if r ≠ treeH t then R + 180#64 else R + 176#64 := by
        have raw : u1.pc = (if u0.getReg .x25 != u0.getReg .x20 then 4112#64 else 4108#64) + (R + 164#64 - 0x1000#64) := rfl
        rw [raw, u25, u20]
        by_cases hlast : r = treeH t
        · subst hlast; simp [NibbleTail.pc_reloc R 4108#64 164#64 176#64 (by decide)]
        · rw [bne_iff_ne.mpr (ofNat_ne hlast (by omega) (by omega))]
          simp [hlast, NibbleTail.pc_reloc R 4112#64 164#64 180#64 (by decide)]
      have hmid : ∃ u2 k2 cyc2, k2 ≤ 13 ∧ cyc2 ≤ 16 ∧ PSteps img P s k2 cyc2 u2 ∧
          u2.pc = R + 180#64 ∧ u2.getReg .x5 = c1w ∧
          (∀ reg, reg ≠ .x5 → u2.getReg reg = u0.getReg reg) ∧ (∀ a, u2.getMem a = s.getMem a) := by
        have r1p : ∀ reg, reg ≠ .x5 → u1.getReg reg = u0.getReg reg := fun reg hne =>
          SymState.regsPreserved (clob := [.x5]) (by decide : regFilePreserved [.x5] symR1.res.st.regs = true) u0 _ reg (by simpa using hne)
        by_cases hlast : r = treeH t
        · have p1' : u1.pc = R + 176#64 := by rw [u1_pc, if_neg (by simp [hlast])]
          have stL' := symRun_psteps_reloc symLast (by decide) (CodeAt.sub hcode 44 1 (by decide))
            (NibbleTail.hP_sub (k := 44) (m := 1) hP (by decide)) u1 p1' trivial
          set u2 := symLast.res.st.toState u1 (symLast.res.pc.eval u1 + (R + 176#64 - 0x1000#64)) with hu2
          refine ⟨u2, _, _, by simp [symR1.res, symLast.res]; omega, by simp [symR1.res, symLast.res]; omega,
            (stu0.trans stR1).trans stL',
            by change 4100#64 + (R + 176#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4100#64 176#64 180#64 (by decide),
            ?_, fun reg hne => (SymState.regsPreserved (clob := [.x5]) (by decide : regFilePreserved [.x5] symLast.res.st.regs = true) u1 _ reg (by simpa using hne)).trans (r1p reg hne), um⟩
          rw [hu2, SymState.toState_getReg]
          simp only [symLast.res, RegFile.get, E.eval, BinOp.eval, u1_5, c1w, if_neg hnot, if_pos hlast]; rfl
        · have p1' : u1.pc = R + 180#64 := by rw [u1_pc, if_pos hlast]
          refine ⟨u1, _, _, by simp [symR1.res]; omega, by simp [symR1.res]; omega,
            stu0.trans stR1, p1', by rw [u1_5]; simp [c1w, hnot, hlast], r1p, um⟩
      obtain ⟨u2, k2, cyc2, hk2, hc2, st2, p2, u2_5, u2_ne, u2_mem⟩ := hmid
      have stC0 := symRun_psteps_reloc symC0Norm (by decide) (CodeAt.sub hcode 45 3 (by decide))
        (NibbleTail.hP_sub (k := 45) (m := 3) hP (by decide)) u2 p2 trivial
      set s5 := symC0Norm.res.st.toState u2 (symC0Norm.res.pc.eval u2 + (R + 180#64 - 0x1000#64)) with hs5
      have s5p : ∀ reg, reg ∉ [Reg.x10, .x23, .x31] → s5.getReg reg = u2.getReg reg :=
        SymState.regsPreserved (clob := [.x10, .x23, .x31]) (by decide) u2 _
      refine ⟨s5, _, _, by simp [symC0Norm.res]; omega, by simp [symC0Norm.res]; omega, st2.trans stC0,
        by change 4108#64 + (R + 180#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4108#64 180#64 192#64 (by decide),
        (s5p .x2 (by decide)).trans ((u2_ne .x2 (by decide)).trans hu2),
        (s5p .x5 (by decide)).trans u2_5,
        (s5p .x6 (by decide)).trans ((u2_ne .x6 (by decide)).trans u6),
        (s5p .x7 (by decide)).trans ((u2_ne .x7 (by decide)).trans u7),
        (s5p .x8 (by decide)).trans ((u2_ne .x8 (by decide)).trans u8),
        ?_,
        (s5p .x16 (by decide)).trans ((u2_ne .x16 (by decide)).trans u16),
        (s5p .x17 (by decide)).trans ((u2_ne .x17 (by decide)).trans u17),
        (s5p .x19 (by decide)).trans ((u2_ne .x19 (by decide)).trans u19),
        (s5p .x20 (by decide)).trans ((u2_ne .x20 (by decide)).trans u20),
        (s5p .x21 (by decide)).trans ((u2_ne .x21 (by decide)).trans u21),
        ?_,
        (s5p .x24 (by decide)).trans ((u2_ne .x24 (by decide)).trans u24),
        (s5p .x25 (by decide)).trans ((u2_ne .x25 (by decide)).trans u25),
        (s5p .x26 (by decide)).trans ((u2_ne .x26 (by decide)).trans u26),
        (s5p .x27 (by decide)).trans ((u2_ne .x27 (by decide)).trans u27),
        (s5p .x30 (by decide)).trans ((u2_ne .x30 (by decide)).trans u30), u2_mem⟩
      · rw [hs5, SymState.toState_getReg]
        simp only [symC0Norm.res, RegFile.get, E.eval, BinOp.eval, u2_ne .x23 (by decide), u23, u2_5, u2_ne .x25 (by decide), u25, c0w, sh, if_neg hnot]
      · rw [hs5, SymState.toState_getReg]
        simp only [symC0Norm.res, RegFile.get, E.eval, BinOp.eval, u2_ne .x23 (by decide), u23, u2_5, u2_ne .x25 (by decide), u25, cur0', sh, if_neg hnot]
    have stFa := symRun_psteps_reloc symFtsC1a (by decide) (CodeAt.sub hcode 33 1 (by decide))
      (NibbleTail.hP_sub (k := 33) (m := 1) hP (by decide)) s3 p3' trivial
    set v1 := symFtsC1a.res.st.toState s3 (symFtsC1a.res.pc.eval s3 + (R + 132#64 - 0x1000#64)) with hv1
    have v1r : ∀ reg, v1.getReg reg = s3.getReg reg := fun reg =>
      SymState.regsPreserved (clob := []) (by decide) s3 _ reg (by simp)
    have v1_pc : v1.pc = if isFts = 0#64 then R + 164#64 else R + 136#64 := by
      have raw : v1.pc = (if s3.getReg .x21 == 0#64 then 4128#64 else 4100#64) + (R + 132#64 - 0x1000#64) := rfl
      rw [raw, s3_reg .x21 (by decide), hs5]
      by_cases h0 : isFts = 0#64
      · simp [h0, NibbleTail.pc_reloc R 4128#64 132#64 164#64 (by decide)]
      · rw [beq_false_of_ne h0]; simp [h0, NibbleTail.pc_reloc R 4100#64 132#64 136#64 (by decide)]
    by_cases hfts0 : isFts = 0#64
    · exact do_norm v1 _ _ (by simp [symFtsC1a.res]; omega) (by simp [symFtsC1a.res]; omega) (stL.trans stFa)
        (by rw [v1_pc, if_pos hfts0]) (by simp [hfts0])
        ((v1r .x2).trans s3_2) ((v1r .x6).trans ((s3_reg .x6 (by decide)).trans ht1))
        ((v1r .x7).trans ((s3_reg .x7 (by decide)).trans ht2)) ((v1r .x8).trans ((s3_reg .x8 (by decide)).trans hs0))
        ((v1r .x16).trans ((s3_reg .x16 (by decide)).trans ha6)) ((v1r .x17).trans ((s3_reg .x17 (by decide)).trans ha7))
        ((v1r .x19).trans ((s3_reg .x19 (by decide)).trans hs3)) ((v1r .x20).trans ((s3_reg .x20 (by decide)).trans hs4))
        ((v1r .x21).trans ((s3_reg .x21 (by decide)).trans hs5)) ((v1r .x23).trans ((s3_reg .x23 (by decide)).trans hs7))
        ((v1r .x24).trans ((s3_reg .x24 (by decide)).trans hs8)) ((v1r .x25).trans ((s3_reg .x25 (by decide)).trans hs9))
        ((v1r .x26).trans s3_26) ((v1r .x27).trans ((s3_reg .x27 (by decide)).trans hs11))
        ((v1r .x30).trans s3_30) s3_mem
    · have pv1 : v1.pc = R + 136#64 := by rw [v1_pc, if_neg hfts0]
      have stFb := symRun_psteps_reloc symFtsC1b (by decide) (CodeAt.sub hcode 34 2 (by decide))
        (NibbleTail.hP_sub (k := 34) (m := 2) hP (by decide)) v1 pv1 trivial
      set v2 := symFtsC1b.res.st.toState v1 (symFtsC1b.res.pc.eval v1 + (R + 136#64 - 0x1000#64)) with hv2
      have v2r : ∀ reg, reg ≠ .x31 → v2.getReg reg = s3.getReg reg := fun reg hne =>
        (SymState.regsPreserved (clob := [.x31]) (by decide) v1 _ reg (by simpa using hne)).trans (v1r reg)
      have v2_pc : v2.pc = if r < 4 then R + 164#64 else R + 144#64 := by
        have raw : v2.pc = (if ((if (v1.getReg .x25).ult 4#64 = true then (1 : Word) else 0#64) != 0#64) = true then 4124#64 else 4104#64) + (R + 136#64 - 0x1000#64) := rfl
        rw [raw, v1r .x25, s3_reg .x25 (by decide), hs9, ult_4 r (by omega)]
        by_cases h4 : r < 4
        · simp [h4, NibbleTail.pc_reloc R 4124#64 136#64 164#64 (by decide)]
        · simp [h4, NibbleTail.pc_reloc R 4104#64 136#64 144#64 (by decide)]
      by_cases h4 : r < 4
      · exact do_norm v2 _ _ (by simp [symFtsC1a.res, symFtsC1b.res]; omega) (by simp [symFtsC1a.res, symFtsC1b.res]; omega)
          ((stL.trans stFa).trans stFb) (by rw [v2_pc, if_pos h4]) (by omega)
          ((v2r .x2 (by decide)).trans s3_2) ((v2r .x6 (by decide)).trans ((s3_reg .x6 (by decide)).trans ht1))
          ((v2r .x7 (by decide)).trans ((s3_reg .x7 (by decide)).trans ht2)) ((v2r .x8 (by decide)).trans ((s3_reg .x8 (by decide)).trans hs0))
          ((v2r .x16 (by decide)).trans ((s3_reg .x16 (by decide)).trans ha6)) ((v2r .x17 (by decide)).trans ((s3_reg .x17 (by decide)).trans ha7))
          ((v2r .x19 (by decide)).trans ((s3_reg .x19 (by decide)).trans hs3)) ((v2r .x20 (by decide)).trans ((s3_reg .x20 (by decide)).trans hs4))
          ((v2r .x21 (by decide)).trans ((s3_reg .x21 (by decide)).trans hs5)) ((v2r .x23 (by decide)).trans ((s3_reg .x23 (by decide)).trans hs7))
          ((v2r .x24 (by decide)).trans ((s3_reg .x24 (by decide)).trans hs8)) ((v2r .x25 (by decide)).trans ((s3_reg .x25 (by decide)).trans hs9))
          ((v2r .x26 (by decide)).trans s3_26) ((v2r .x27 (by decide)).trans ((s3_reg .x27 (by decide)).trans hs11))
          ((v2r .x30 (by decide)).trans s3_30) s3_mem
      · have hge4 : isFts ≠ 0#64 ∧ 4 ≤ r := ⟨hfts0, by omega⟩
        have pv2 : v2.pc = R + 144#64 := by rw [v2_pc, if_neg h4]
        have stFc := symRun_psteps_reloc symFtsC1c (by decide) (CodeAt.sub hcode 36 5 (by decide))
          (NibbleTail.hP_sub (k := 36) (m := 5) hP (by decide)) v2 pv2 trivial
        set s5 := symFtsC1c.res.st.toState v2 (symFtsC1c.res.pc.eval v2 + (R + 144#64 - 0x1000#64)) with hs5_eq
        have s5p : ∀ reg, reg ∉ [Reg.x5, .x10, .x31] → s5.getReg reg = v2.getReg reg :=
          SymState.regsPreserved (clob := [.x5, .x10, .x31]) (by decide) v2 _
        refine ⟨s5, _, _, by simp [symFtsC1a.res, symFtsC1b.res, symFtsC1c.res]; omega,
          by simp [symFtsC1a.res, symFtsC1b.res, symFtsC1c.res]; omega, (((stL.trans stFa).trans stFb).trans stFc),
          by change 4144#64 + (R + 144#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4144#64 144#64 192#64 (by decide),
          (s5p .x2 (by decide)).trans ((v2r .x2 (by decide)).trans s3_2),
          ?_,
          (s5p .x6 (by decide)).trans ((v2r .x6 (by decide)).trans ((s3_reg .x6 (by decide)).trans ht1)),
          (s5p .x7 (by decide)).trans ((v2r .x7 (by decide)).trans ((s3_reg .x7 (by decide)).trans ht2)),
          (s5p .x8 (by decide)).trans ((v2r .x8 (by decide)).trans ((s3_reg .x8 (by decide)).trans hs0)),
          ?_,
          (s5p .x16 (by decide)).trans ((v2r .x16 (by decide)).trans ((s3_reg .x16 (by decide)).trans ha6)),
          (s5p .x17 (by decide)).trans ((v2r .x17 (by decide)).trans ((s3_reg .x17 (by decide)).trans ha7)),
          (s5p .x19 (by decide)).trans ((v2r .x19 (by decide)).trans ((s3_reg .x19 (by decide)).trans hs3)),
          (s5p .x20 (by decide)).trans ((v2r .x20 (by decide)).trans ((s3_reg .x20 (by decide)).trans hs4)),
          (s5p .x21 (by decide)).trans ((v2r .x21 (by decide)).trans ((s3_reg .x21 (by decide)).trans hs5)),
          by rw [s5p .x23 (by decide), v2r .x23 (by decide), s3_reg .x23 (by decide), hs7, show cur0' = cur0 by simp [cur0', hge4]],
          (s5p .x24 (by decide)).trans ((v2r .x24 (by decide)).trans ((s3_reg .x24 (by decide)).trans hs8)),
          (s5p .x25 (by decide)).trans ((v2r .x25 (by decide)).trans ((s3_reg .x25 (by decide)).trans hs9)),
          (s5p .x26 (by decide)).trans ((v2r .x26 (by decide)).trans s3_26),
          (s5p .x27 (by decide)).trans ((v2r .x27 (by decide)).trans ((s3_reg .x27 (by decide)).trans hs11)),
          (s5p .x30 (by decide)).trans ((v2r .x30 (by decide)).trans s3_30), s3_mem⟩
        · rw [hs5_eq, SymState.toState_getReg]
          simp only [symFtsC1c.res, RegFile.get, E.eval, BinOp.eval, v2r .x19 (by decide), s3_reg .x19 (by decide), hs3, c1w, if_pos hge4]
        · rw [hs5_eq, SymState.toState_getReg]
          simp only [symFtsC1c.res, RegFile.get, E.eval, BinOp.eval, v2r .x23 (by decide), s3_reg .x23 (by decide), hs7,
            v2r .x19 (by decide), s3_reg .x19 (by decide), hs3, c0w, sh, c1w, if_pos hge4]; rfl
  obtain ⟨s5, k5, cyc5, hk5, hc5, st5, p5, r5_2, r5_5, r5_6, r5_7, r5_8, r5_10, r5_16, r5_17, r5_19, r5_20, r5_21, r5_23, r5_24, r5_25, r5_26, r5_27, r5_30, m5⟩ := h5_ex
  -- Step 2: R2 (`[48..55]`) + `r == 1` branch (`[56..58]`) -> `s6` at `R + 236`
  have stR2 := symRun_psteps_reloc symR2 (by decide) (CodeAt.sub hcode 48 8 (by decide))
    (NibbleTail.hP_sub (k := 48) (m := 8) hP (by decide)) s5 p5 trivial
  set s5b := symR2.res.st.toState s5 (symR2.res.pc.eval s5 + (R + 192#64 - 0x1000#64)) with hs5b
  set c3w : Word := (1#64 <<< ((c5w + 0xfffffffffffffffd#64).toNat % 64)) + 0xffffffffffffffff#64
  set dw : Word := 1#64 <<< ((c5w + BitVec.ofNat 64 r).toNat % 64)
  set c4w : Word := cur7 - dw
  set c7w : Word := if r = 1 then c4w else cur7
  set d_upd : Word := if r = 1 then dw else dw <<< 1
  have h6_ex : ∃ s6 k6 cyc6, k6 ≤ 28 ∧ cyc6 ≤ 31 ∧ PSteps img P s k6 cyc6 s6 ∧
      s6.pc = R + 236#64 ∧
      s6.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) ∧
      s6.getReg .x5 = c1w ∧ s6.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
      s6.getReg .x7 = BitVec.ofNat 64 rowA ∧ s6.getReg .x8 = BitVec.ofNat 64 t ∧
      s6.getReg .x10 = c0w ∧ s6.getReg .x11 = c3w ∧ s6.getReg .x12 = c4w ∧ s6.getReg .x13 = c7w ∧
      s6.getReg .x16 = 0x10000#64 ∧ s6.getReg .x17 = 1#64 ∧ s6.getReg .x19 = treeR t ∧
      s6.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧ s6.getReg .x21 = isFts ∧
      s6.getReg .x23 = cur0' ∧ s6.getReg .x24 = cur7 ∧ s6.getReg .x25 = BitVec.ofNat 64 r ∧
      s6.getReg .x26 = c5w ∧ s6.getReg .x27 = 0xffe7f0#64 ∧ s6.getReg .x30 = c2w ∧
      s6.getReg .x31 = d_upd ∧ (∀ a, s6.getMem a = s.getMem a) := by
    have s5bp : ∀ reg, reg ∉ [Reg.x11, .x12, .x13, .x31] → s5b.getReg reg = s5.getReg reg :=
      SymState.regsPreserved (clob := [.x11, .x12, .x13, .x31]) (by decide) s5 _
    have s5b_11 : s5b.getReg .x11 = c3w := by
      rw [hs5b, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_17, r5_26]; rfl
    have s5b_31 : s5b.getReg .x31 = dw := by
      rw [hs5b, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_17, r5_26, r5_25]; rfl
    have s5b_12 : s5b.getReg .x12 = c4w := by
      rw [hs5b, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_24, r5_17, r5_26, r5_25]; rfl
    have s5b_13 : s5b.getReg .x13 = cur7 := by
      rw [hs5b, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_24]
    have s5b_pc : s5b.pc = if r = 1 then R + 224#64 else R + 232#64 := by
      have raw : s5b.pc = (if s5.getReg .x25 != s5.getReg .x17 then 4136#64 else 4128#64) + (R + 192#64 - 0x1000#64) := rfl
      rw [raw, r5_25, r5_17]
      by_cases hr1' : r = 1
      · subst hr1'; simp [NibbleTail.pc_reloc R 4128#64 192#64 224#64 (by decide)]
      · rw [bne_iff_ne.mpr (ofNat_ne hr1' (by omega) (by decide))]
        simp [hr1', NibbleTail.pc_reloc R 4136#64 192#64 232#64 (by decide)]
    by_cases hr1' : r = 1
    · have p5b : s5b.pc = R + 224#64 := by rw [s5b_pc, if_pos hr1']
      have stEq := symRun_psteps_reloc symReq1 (by decide) (CodeAt.sub hcode 56 2 (by decide))
        (NibbleTail.hP_sub (k := 56) (m := 2) hP (by decide)) s5b p5b trivial
      set s6 := symReq1.res.st.toState s5b (symReq1.res.pc.eval s5b + (R + 224#64 - 0x1000#64)) with hs6
      have s6p : ∀ reg, reg ≠ .x13 → s6.getReg reg = s5b.getReg reg := fun reg hne =>
        SymState.regsPreserved (clob := [.x13]) (by decide) s5b _ reg (by simpa using hne)
      refine ⟨s6, _, _, by simp [symR2.res, symReq1.res]; omega, by simp [symR2.res, symReq1.res]; omega,
        (st5.trans stR2).trans stEq,
        by change 4108#64 + (R + 224#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4108#64 224#64 236#64 (by decide),
        (s6p .x2 (by decide)).trans ((s5bp .x2 (by decide)).trans r5_2),
        (s6p .x5 (by decide)).trans ((s5bp .x5 (by decide)).trans r5_5),
        (s6p .x6 (by decide)).trans ((s5bp .x6 (by decide)).trans r5_6),
        (s6p .x7 (by decide)).trans ((s5bp .x7 (by decide)).trans r5_7),
        (s6p .x8 (by decide)).trans ((s5bp .x8 (by decide)).trans r5_8),
        (s6p .x10 (by decide)).trans ((s5bp .x10 (by decide)).trans r5_10),
        (s6p .x11 (by decide)).trans s5b_11, (s6p .x12 (by decide)).trans s5b_12, ?_,
        (s6p .x16 (by decide)).trans ((s5bp .x16 (by decide)).trans r5_16),
        (s6p .x17 (by decide)).trans ((s5bp .x17 (by decide)).trans r5_17),
        (s6p .x19 (by decide)).trans ((s5bp .x19 (by decide)).trans r5_19),
        (s6p .x20 (by decide)).trans ((s5bp .x20 (by decide)).trans r5_20),
        (s6p .x21 (by decide)).trans ((s5bp .x21 (by decide)).trans r5_21),
        (s6p .x23 (by decide)).trans ((s5bp .x23 (by decide)).trans r5_23),
        (s6p .x24 (by decide)).trans ((s5bp .x24 (by decide)).trans r5_24),
        (s6p .x25 (by decide)).trans ((s5bp .x25 (by decide)).trans r5_25),
        (s6p .x26 (by decide)).trans ((s5bp .x26 (by decide)).trans r5_26),
        (s6p .x27 (by decide)).trans ((s5bp .x27 (by decide)).trans r5_27),
        (s6p .x30 (by decide)).trans ((s5bp .x30 (by decide)).trans r5_30),
        by rw [s6p .x31 (by decide), s5b_31]; simp [d_upd, hr1'], m5⟩
      rw [hs6, SymState.toState_getReg]; simp only [symReq1.res, RegFile.get, E.eval, BinOp.eval, s5b_12, c7w, hr1', ↓reduceIte]
    · have p5b : s5b.pc = R + 232#64 := by rw [s5b_pc, if_neg hr1']
      have stGt := symRun_psteps_reloc symRgt1 (by decide) (CodeAt.sub hcode 58 1 (by decide))
        (NibbleTail.hP_sub (k := 58) (m := 1) hP (by decide)) s5b p5b trivial
      set s6 := symRgt1.res.st.toState s5b (symRgt1.res.pc.eval s5b + (R + 232#64 - 0x1000#64)) with hs6
      have s6p : ∀ reg, reg ≠ .x31 → s6.getReg reg = s5b.getReg reg := fun reg hne =>
        SymState.regsPreserved (clob := [.x31]) (by decide) s5b _ reg (by simpa using hne)
      refine ⟨s6, _, _, by simp [symR2.res, symRgt1.res]; omega, by simp [symR2.res, symRgt1.res]; omega,
        (st5.trans stR2).trans stGt,
        by change 4100#64 + (R + 232#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4100#64 232#64 236#64 (by decide),
        (s6p .x2 (by decide)).trans ((s5bp .x2 (by decide)).trans r5_2),
        (s6p .x5 (by decide)).trans ((s5bp .x5 (by decide)).trans r5_5),
        (s6p .x6 (by decide)).trans ((s5bp .x6 (by decide)).trans r5_6),
        (s6p .x7 (by decide)).trans ((s5bp .x7 (by decide)).trans r5_7),
        (s6p .x8 (by decide)).trans ((s5bp .x8 (by decide)).trans r5_8),
        (s6p .x10 (by decide)).trans ((s5bp .x10 (by decide)).trans r5_10),
        (s6p .x11 (by decide)).trans s5b_11, (s6p .x12 (by decide)).trans s5b_12,
        by rw [s6p .x13 (by decide), s5b_13]; simp [c7w, hr1'],
        (s6p .x16 (by decide)).trans ((s5bp .x16 (by decide)).trans r5_16),
        (s6p .x17 (by decide)).trans ((s5bp .x17 (by decide)).trans r5_17),
        (s6p .x19 (by decide)).trans ((s5bp .x19 (by decide)).trans r5_19),
        (s6p .x20 (by decide)).trans ((s5bp .x20 (by decide)).trans r5_20),
        (s6p .x21 (by decide)).trans ((s5bp .x21 (by decide)).trans r5_21),
        (s6p .x23 (by decide)).trans ((s5bp .x23 (by decide)).trans r5_23),
        (s6p .x24 (by decide)).trans ((s5bp .x24 (by decide)).trans r5_24),
        (s6p .x25 (by decide)).trans ((s5bp .x25 (by decide)).trans r5_25),
        (s6p .x26 (by decide)).trans ((s5bp .x26 (by decide)).trans r5_26),
        (s6p .x27 (by decide)).trans ((s5bp .x27 (by decide)).trans r5_27),
        (s6p .x30 (by decide)).trans ((s5bp .x30 (by decide)).trans r5_30), ?_, m5⟩
      rw [hs6, SymState.toState_getReg]; simp only [symRgt1.res, RegFile.get, E.eval, BinOp.eval, s5b_31, d_upd, hr1', ↓reduceIte]; rfl
  obtain ⟨s6, k6, cyc6, hk6, hc6, st6, p6, r6_2, r6_5, r6_6, r6_7, r6_8, r6_10, r6_11, r6_12, r6_13,
    r6_16, r6_17, r6_19, r6_20, r6_21, r6_23, r6_24, r6_25, r6_26, r6_27, r6_30, r6_31, m6⟩ := h6_ex
  -- Step 3: R3 (`[59..61]`) + c6 (`[62..74]`) -> `s7` at `R + 300`
  have stR3 := symRun_psteps_reloc symR3 (by decide) (CodeAt.sub hcode 59 3 (by decide))
    (NibbleTail.hP_sub (k := 59) (m := 3) hP (by decide)) s6 p6 trivial
  set s6b := symR3.res.st.toState s6 (symR3.res.pc.eval s6 + (R + 236#64 - 0x1000#64)) with hs6b
  set cur7' : Word := cur7 + d_upd
  set c6w : Word :=
    if isFts ≠ 0#64 ∧ r = treeH t then 0x500#64
    else
      let base := ((((BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r) - isFts) <<< 28) + (isFts <<< 10)) + 0x200#64
      let withT := if isFts = 0#64 then base + (BitVec.ofNat 64 t <<< 12) else base
      withT - (0x10000#64 <<< ((BitVec.ofNat 64 r).toNat % 64))
  have h7_ex : ∃ s7 k7 cyc7, k7 ≤ 60 ∧ cyc7 ≤ 65 ∧ PSteps img P s k7 cyc7 s7 ∧
      s7.pc = R + 300#64 ∧
      s7.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) ∧
      s7.getReg .x5 = c1w ∧ s7.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
      s7.getReg .x7 = BitVec.ofNat 64 rowA ∧ s7.getReg .x8 = BitVec.ofNat 64 t ∧
      s7.getReg .x10 = c0w ∧ s7.getReg .x11 = c3w ∧ s7.getReg .x12 = c4w ∧
      s7.getReg .x13 = c7w ∧ s7.getReg .x14 = c6w ∧
      s7.getReg .x16 = 0x10000#64 ∧ s7.getReg .x17 = 1#64 ∧ s7.getReg .x19 = treeR t ∧
      s7.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧ s7.getReg .x21 = isFts ∧
      s7.getReg .x23 = cur0' ∧ s7.getReg .x24 = cur7' ∧ s7.getReg .x25 = BitVec.ofNat 64 r ∧
      s7.getReg .x26 = c5w ∧ s7.getReg .x27 = 0xffe7f0#64 ∧ s7.getReg .x30 = c2w ∧
      (∀ a, s7.getMem a = s.getMem a) := by
    have s6bp : ∀ reg, reg ∉ [Reg.x14, .x24] → s6b.getReg reg = s6.getReg reg :=
      SymState.regsPreserved (clob := [.x14, .x24]) (by decide) s6 _
    have s6b_24 : s6b.getReg .x24 = cur7' := by
      rw [hs6b, SymState.toState_getReg]; simp only [symR3.res, RegFile.get, E.eval, BinOp.eval, r6_24, r6_31]; rfl
    have s6b_14 : s6b.getReg .x14 = BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r := by
      rw [hs6b, SymState.toState_getReg]; simp only [symR3.res, RegFile.get, E.eval, BinOp.eval, r6_20, r6_25]
    have s6b_pc : s6b.pc = if isFts = 0#64 then R + 260#64 else R + 248#64 := by
      have raw : s6b.pc = (if s6.getReg .x21 == 0#64 then 4120#64 else 4108#64) + (R + 236#64 - 0x1000#64) := rfl
      rw [raw, r6_21]
      by_cases h0 : isFts = 0#64
      · simp [h0, NibbleTail.pc_reloc R 4120#64 236#64 260#64 (by decide)]
      · rw [beq_false_of_ne h0]; simp [h0, NibbleTail.pc_reloc R 4108#64 236#64 248#64 (by decide)]
    have from_com : ∀ (u0 : MachineState) (ku cu : Nat),
        ku ≤ 40 → cu ≤ 45 → PSteps img P s ku cu u0 → u0.pc = R + 260#64 →
        ¬ (isFts ≠ 0#64 ∧ r = treeH t) →
        u0.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) →
        u0.getReg .x5 = c1w → u0.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) →
        u0.getReg .x7 = BitVec.ofNat 64 rowA → u0.getReg .x8 = BitVec.ofNat 64 t →
        u0.getReg .x10 = c0w → u0.getReg .x11 = c3w → u0.getReg .x12 = c4w →
        u0.getReg .x13 = c7w → u0.getReg .x14 = BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r →
        u0.getReg .x16 = 0x10000#64 → u0.getReg .x17 = 1#64 → u0.getReg .x19 = treeR t →
        u0.getReg .x20 = BitVec.ofNat 64 (treeH t) → u0.getReg .x21 = isFts →
        u0.getReg .x23 = cur0' → u0.getReg .x24 = cur7' → u0.getReg .x25 = BitVec.ofNat 64 r →
        u0.getReg .x26 = c5w → u0.getReg .x27 = 0xffe7f0#64 → u0.getReg .x30 = c2w →
        (∀ a, u0.getMem a = s.getMem a) →
        ∃ s7 k7 cyc7, k7 ≤ 60 ∧ cyc7 ≤ 65 ∧ PSteps img P s k7 cyc7 s7 ∧
          s7.pc = R + 300#64 ∧
          s7.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) ∧
          s7.getReg .x5 = c1w ∧ s7.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
          s7.getReg .x7 = BitVec.ofNat 64 rowA ∧ s7.getReg .x8 = BitVec.ofNat 64 t ∧
          s7.getReg .x10 = c0w ∧ s7.getReg .x11 = c3w ∧ s7.getReg .x12 = c4w ∧
          s7.getReg .x13 = c7w ∧ s7.getReg .x14 = c6w ∧
          s7.getReg .x16 = 0x10000#64 ∧ s7.getReg .x17 = 1#64 ∧ s7.getReg .x19 = treeR t ∧
          s7.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧ s7.getReg .x21 = isFts ∧
          s7.getReg .x23 = cur0' ∧ s7.getReg .x24 = cur7' ∧ s7.getReg .x25 = BitVec.ofNat 64 r ∧
          s7.getReg .x26 = c5w ∧ s7.getReg .x27 = 0xffe7f0#64 ∧ s7.getReg .x30 = c2w ∧
          (∀ a, s7.getMem a = s.getMem a) := by
      intro u0 ku cu hku hcu stu0 pu0 hnot u2 u5 u6 u7 u8 u10 u11 u12 u13 u14 u16 u17 u19 u20 u21 u23 u24 u25 u26 u27 u30 um
      have stCom := symRun_psteps_reloc symC6Com (by decide) (CodeAt.sub hcode 65 6 (by decide))
        (NibbleTail.hP_sub (k := 65) (m := 6) hP (by decide)) u0 pu0 trivial
      set u1 := symC6Com.res.st.toState u0 (symC6Com.res.pc.eval u0 + (R + 260#64 - 0x1000#64)) with hu1
      have u1p : ∀ reg, reg ∉ [Reg.x14, .x31] → u1.getReg reg = u0.getReg reg :=
        SymState.regsPreserved (clob := [.x14, .x31]) (by decide) u0 _
      set baseW : Word := ((((BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r) - isFts) <<< 28) + (isFts <<< 10)) + 0x200#64
      have u1_14 : u1.getReg .x14 = baseW := by
        rw [hu1, SymState.toState_getReg]; simp only [symC6Com.res, RegFile.get, E.eval, BinOp.eval, u14, u21]; rfl
      have u1_pc : u1.pc = if isFts = 0#64 then R + 284#64 else R + 292#64 := by
        have raw : u1.pc = (if u0.getReg .x21 != 0#64 then 4128#64 else 4120#64) + (R + 260#64 - 0x1000#64) := rfl
        rw [raw, u21]
        by_cases h0 : isFts = 0#64
        · simp [h0, NibbleTail.pc_reloc R 4120#64 260#64 284#64 (by decide)]
        · rw [bne_iff_ne.mpr h0]; simp [h0, NibbleTail.pc_reloc R 4128#64 260#64 292#64 (by decide)]
      have finish_sub : ∀ (u2' : MachineState) (ku2 cu2 : Nat),
          ku2 ≤ 50 → cu2 ≤ 55 → PSteps img P s ku2 cu2 u2' → u2'.pc = R + 292#64 →
          u2'.getReg .x14 = (if isFts = 0#64 then baseW + (BitVec.ofNat 64 t <<< 12) else baseW) →
          (∀ reg, reg ∉ [Reg.x14, .x31] → u2'.getReg reg = u0.getReg reg) →
          (∀ a, u2'.getMem a = s.getMem a) →
          ∃ s7 k7 cyc7, k7 ≤ 60 ∧ cyc7 ≤ 65 ∧ PSteps img P s k7 cyc7 s7 ∧
            s7.pc = R + 300#64 ∧
            s7.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) ∧
            s7.getReg .x5 = c1w ∧ s7.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
            s7.getReg .x7 = BitVec.ofNat 64 rowA ∧ s7.getReg .x8 = BitVec.ofNat 64 t ∧
            s7.getReg .x10 = c0w ∧ s7.getReg .x11 = c3w ∧ s7.getReg .x12 = c4w ∧
            s7.getReg .x13 = c7w ∧ s7.getReg .x14 = c6w ∧
            s7.getReg .x16 = 0x10000#64 ∧ s7.getReg .x17 = 1#64 ∧ s7.getReg .x19 = treeR t ∧
            s7.getReg .x20 = BitVec.ofNat 64 (treeH t) ∧ s7.getReg .x21 = isFts ∧
            s7.getReg .x23 = cur0' ∧ s7.getReg .x24 = cur7' ∧ s7.getReg .x25 = BitVec.ofNat 64 r ∧
            s7.getReg .x26 = c5w ∧ s7.getReg .x27 = 0xffe7f0#64 ∧ s7.getReg .x30 = c2w ∧
            (∀ a, s7.getMem a = s.getMem a) := by
        intro u2' ku2 cu2 hku2 hcu2 stu2 pu2 w14 wreg wm
        have stSub := symRun_psteps_reloc symC6Sub (by decide) (CodeAt.sub hcode 73 2 (by decide))
          (NibbleTail.hP_sub (k := 73) (m := 2) hP (by decide)) u2' pu2 trivial
        set s7 := symC6Sub.res.st.toState u2' (symC6Sub.res.pc.eval u2' + (R + 292#64 - 0x1000#64)) with hs7'
        have s7p : ∀ reg, reg ∉ [Reg.x14, .x31] → s7.getReg reg = u0.getReg reg := fun reg hr =>
          (SymState.regsPreserved (clob := [.x14, .x31]) (by decide) u2' _ reg hr).trans (wreg reg hr)
        refine ⟨s7, _, _, by simp [symC6Sub.res]; omega, by simp [symC6Sub.res]; omega, stu2.trans stSub,
          by change 4104#64 + (R + 292#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4104#64 292#64 300#64 (by decide),
          (s7p .x2 (by decide)).trans u2, (s7p .x5 (by decide)).trans u5, (s7p .x6 (by decide)).trans u6,
          (s7p .x7 (by decide)).trans u7, (s7p .x8 (by decide)).trans u8, (s7p .x10 (by decide)).trans u10,
          (s7p .x11 (by decide)).trans u11, (s7p .x12 (by decide)).trans u12, (s7p .x13 (by decide)).trans u13, ?_,
          (s7p .x16 (by decide)).trans u16, (s7p .x17 (by decide)).trans u17, (s7p .x19 (by decide)).trans u19,
          (s7p .x20 (by decide)).trans u20, (s7p .x21 (by decide)).trans u21, (s7p .x23 (by decide)).trans u23,
          (s7p .x24 (by decide)).trans u24, (s7p .x25 (by decide)).trans u25, (s7p .x26 (by decide)).trans u26,
          (s7p .x27 (by decide)).trans u27, (s7p .x30 (by decide)).trans u30, wm⟩
        rw [hs7', SymState.toState_getReg]
        simp only [symC6Sub.res, RegFile.get, E.eval, BinOp.eval, w14, wreg .x16 (by decide), u16, wreg .x25 (by decide), u25, c6w, if_neg hnot]; rfl
      by_cases hfts0 : isFts = 0#64
      · have pu1 : u1.pc = R + 284#64 := by rw [u1_pc, if_pos hfts0]
        have stT := symRun_psteps_reloc symC6T (by decide) (CodeAt.sub hcode 71 2 (by decide))
          (NibbleTail.hP_sub (k := 71) (m := 2) hP (by decide)) u1 pu1 trivial
        set u2' := symC6T.res.st.toState u1 (symC6T.res.pc.eval u1 + (R + 284#64 - 0x1000#64)) with hu2'
        refine finish_sub u2' _ _ (by simp [symC6Com.res, symC6T.res]; omega) (by simp [symC6Com.res, symC6T.res]; omega)
          ((stu0.trans stCom).trans stT)
          (by change 4104#64 + (R + 284#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4104#64 284#64 292#64 (by decide))
          ?_ (fun reg hr => (SymState.regsPreserved (clob := [.x14, .x31]) (by decide) u1 _ reg hr).trans (u1p reg hr)) um
        rw [hu2', SymState.toState_getReg]
        simp only [symC6T.res, RegFile.get, E.eval, BinOp.eval, u1_14, u1p .x8 (by decide), u8, if_pos hfts0]; rfl
      · exact finish_sub u1 _ _ (by simp [symC6Com.res]; omega) (by simp [symC6Com.res]; omega)
          (stu0.trans stCom) (by rw [u1_pc, if_neg hfts0]) (by rw [u1_14, if_neg hfts0]) u1p um
    by_cases hfts0 : isFts = 0#64
    · exact from_com s6b _ _ (by simp [symR3.res]; omega) (by simp [symR3.res]; omega) (st6.trans stR3)
        (by rw [s6b_pc, if_pos hfts0]) (by simp [hfts0])
        ((s6bp .x2 (by decide)).trans r6_2) ((s6bp .x5 (by decide)).trans r6_5) ((s6bp .x6 (by decide)).trans r6_6)
        ((s6bp .x7 (by decide)).trans r6_7) ((s6bp .x8 (by decide)).trans r6_8) ((s6bp .x10 (by decide)).trans r6_10)
        ((s6bp .x11 (by decide)).trans r6_11) ((s6bp .x12 (by decide)).trans r6_12) ((s6bp .x13 (by decide)).trans r6_13)
        s6b_14 ((s6bp .x16 (by decide)).trans r6_16) ((s6bp .x17 (by decide)).trans r6_17) ((s6bp .x19 (by decide)).trans r6_19)
        ((s6bp .x20 (by decide)).trans r6_20) ((s6bp .x21 (by decide)).trans r6_21) ((s6bp .x23 (by decide)).trans r6_23)
        s6b_24 ((s6bp .x25 (by decide)).trans r6_25) ((s6bp .x26 (by decide)).trans r6_26)
        ((s6bp .x27 (by decide)).trans r6_27) ((s6bp .x30 (by decide)).trans r6_30) m6
    · have p6b : s6b.pc = R + 248#64 := by rw [s6b_pc, if_neg hfts0]
      have stFC := symRun_psteps_reloc symFtsChk (by decide) (CodeAt.sub hcode 62 1 (by decide))
        (NibbleTail.hP_sub (k := 62) (m := 1) hP (by decide)) s6b p6b trivial
      set s6c := symFtsChk.res.st.toState s6b (symFtsChk.res.pc.eval s6b + (R + 248#64 - 0x1000#64)) with hs6c
      have s6cp : ∀ reg, s6c.getReg reg = s6b.getReg reg := fun reg =>
        SymState.regsPreserved (clob := []) (by decide) s6b _ reg (by simp)
      have s6c_pc : s6c.pc = if r = treeH t then R + 252#64 else R + 260#64 := by
        have raw : s6c.pc = (if s6b.getReg .x14 != 0#64 then 4108#64 else 4100#64) + (R + 248#64 - 0x1000#64) := rfl
        rw [raw, s6b_14]
        by_cases hlast : r = treeH t
        · subst hlast; rw [BitVec.sub_self]; simp [NibbleTail.pc_reloc R 4100#64 248#64 252#64 (by decide)]
        · have hsub_ne : BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r ≠ 0#64 := fun he =>
            hlast (by
              have h2 := congrArg BitVec.toNat he
              rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h2
              simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.reducePow] at h2; omega)
          rw [bne_iff_ne.mpr hsub_ne]; simp [hlast, NibbleTail.pc_reloc R 4108#64 248#64 260#64 (by decide)]
      by_cases hlast : r = treeH t
      · have p6c : s6c.pc = R + 252#64 := by rw [s6c_pc, if_pos hlast]
        have stFL := symRun_psteps_reloc symFtsLast (by decide) (CodeAt.sub hcode 63 2 (by decide))
          (NibbleTail.hP_sub (k := 63) (m := 2) hP (by decide)) s6c p6c trivial
        set s7 := symFtsLast.res.st.toState s6c (symFtsLast.res.pc.eval s6c + (R + 252#64 - 0x1000#64)) with hs7'
        have s7p : ∀ reg, reg ≠ .x14 → s7.getReg reg = s6b.getReg reg := fun reg hne =>
          (SymState.regsPreserved (clob := [.x14]) (by decide) s6c _ reg (by simpa using hne)).trans (s6cp reg)
        refine ⟨s7, _, _, by simp [symR3.res, symFtsChk.res, symFtsLast.res]; omega,
          by simp [symR3.res, symFtsChk.res, symFtsLast.res]; omega, ((st6.trans stR3).trans stFC).trans stFL,
          by change 4144#64 + (R + 252#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4144#64 252#64 300#64 (by decide),
          (s7p .x2 (by decide)).trans ((s6bp .x2 (by decide)).trans r6_2),
          (s7p .x5 (by decide)).trans ((s6bp .x5 (by decide)).trans r6_5),
          (s7p .x6 (by decide)).trans ((s6bp .x6 (by decide)).trans r6_6),
          (s7p .x7 (by decide)).trans ((s6bp .x7 (by decide)).trans r6_7),
          (s7p .x8 (by decide)).trans ((s6bp .x8 (by decide)).trans r6_8),
          (s7p .x10 (by decide)).trans ((s6bp .x10 (by decide)).trans r6_10),
          (s7p .x11 (by decide)).trans ((s6bp .x11 (by decide)).trans r6_11),
          (s7p .x12 (by decide)).trans ((s6bp .x12 (by decide)).trans r6_12),
          (s7p .x13 (by decide)).trans ((s6bp .x13 (by decide)).trans r6_13),
          by change 0x500#64 = c6w; simp [c6w, hfts0, hlast],
          (s7p .x16 (by decide)).trans ((s6bp .x16 (by decide)).trans r6_16),
          (s7p .x17 (by decide)).trans ((s6bp .x17 (by decide)).trans r6_17),
          (s7p .x19 (by decide)).trans ((s6bp .x19 (by decide)).trans r6_19),
          (s7p .x20 (by decide)).trans ((s6bp .x20 (by decide)).trans r6_20),
          (s7p .x21 (by decide)).trans ((s6bp .x21 (by decide)).trans r6_21),
          (s7p .x23 (by decide)).trans ((s6bp .x23 (by decide)).trans r6_23),
          (s7p .x24 (by decide)).trans s6b_24,
          (s7p .x25 (by decide)).trans ((s6bp .x25 (by decide)).trans r6_25),
          (s7p .x26 (by decide)).trans ((s6bp .x26 (by decide)).trans r6_26),
          (s7p .x27 (by decide)).trans ((s6bp .x27 (by decide)).trans r6_27),
          (s7p .x30 (by decide)).trans ((s6bp .x30 (by decide)).trans r6_30), m6⟩
      · exact from_com s6c _ _ (by simp [symR3.res, symFtsChk.res]; omega) (by simp [symR3.res, symFtsChk.res]; omega)
          ((st6.trans stR3).trans stFC) (by rw [s6c_pc, if_neg hlast]) (by simp [hlast])
          ((s6cp .x2).trans ((s6bp .x2 (by decide)).trans r6_2)) ((s6cp .x5).trans ((s6bp .x5 (by decide)).trans r6_5))
          ((s6cp .x6).trans ((s6bp .x6 (by decide)).trans r6_6)) ((s6cp .x7).trans ((s6bp .x7 (by decide)).trans r6_7))
          ((s6cp .x8).trans ((s6bp .x8 (by decide)).trans r6_8)) ((s6cp .x10).trans ((s6bp .x10 (by decide)).trans r6_10))
          ((s6cp .x11).trans ((s6bp .x11 (by decide)).trans r6_11)) ((s6cp .x12).trans ((s6bp .x12 (by decide)).trans r6_12))
          ((s6cp .x13).trans ((s6bp .x13 (by decide)).trans r6_13)) ((s6cp .x14).trans s6b_14)
          ((s6cp .x16).trans ((s6bp .x16 (by decide)).trans r6_16)) ((s6cp .x17).trans ((s6bp .x17 (by decide)).trans r6_17))
          ((s6cp .x19).trans ((s6bp .x19 (by decide)).trans r6_19)) ((s6cp .x20).trans ((s6bp .x20 (by decide)).trans r6_20))
          ((s6cp .x21).trans ((s6bp .x21 (by decide)).trans r6_21)) ((s6cp .x23).trans ((s6bp .x23 (by decide)).trans r6_23))
          ((s6cp .x24).trans s6b_24) ((s6cp .x25).trans ((s6bp .x25 (by decide)).trans r6_25))
          ((s6cp .x26).trans ((s6bp .x26 (by decide)).trans r6_26)) ((s6cp .x27).trans ((s6bp .x27 (by decide)).trans r6_27))
          ((s6cp .x30).trans ((s6bp .x30 (by decide)).trans r6_30)) m6
  obtain ⟨s7, k7, cyc7, hk7, hc7, st7, p7, r7_2, r7_5, r7_6, r7_7, r7_8, r7_10, r7_11, r7_12, r7_13, r7_14,
    r7_16, r7_17, r7_19, r7_20, r7_21, r7_23, r7_24, r7_25, r7_26, r7_27, r7_30, m7⟩ := h7_ex
  -- Step 4: Store row & loop branch (`[75..85]`)
  have hobS : symStore.res.obligsSafe s7 := by
    simp only [Result.obligsSafe, symStore.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, r7_7, BitVec.add_zero, bv_ofNat_add]
    repeat' constructor
    all_goals first | exact safeAccessValid_of_accessValid (addr_accessValid _ (by omega) (by omega)) (NibbleTail.safeRange_hi_1 (by unfold VM_HI; omega) (by omega)) | trivial
  have stS := symRun_psteps_reloc symStore (by decide) (CodeAt.sub hcode 75 11 (by decide))
    (NibbleTail.hP_sub (k := 75) (m := 11) hP (by decide)) s7 p7 hobS
  set u := symStore.res.st.toState s7 (symStore.res.pc.eval s7 + (R + 300#64 - 0x1000#64)) with hu
  have up : ∀ reg, reg ∉ [Reg.x7, .x25] → u.getReg reg = s7.getReg reg :=
    SymState.regsPreserved (clob := [.x7, .x25]) (by decide) s7 _
  have hcur : (rowState t r).1 = cur0' ∧ (rowState t r).2 = cur7' := by
    cases r with
    | zero => omega
    | succ r' => exact ⟨rfl, rfl⟩
  refine ⟨u, _, _, by simp [symStore.res]; omega, by simp [symStore.res]; omega, st7.trans stS, ?_,
    (up .x2 (by decide)).trans r7_2, (up .x6 (by decide)).trans r7_6, ?_,
    (up .x8 (by decide)).trans r7_8, (up .x16 (by decide)).trans r7_16, (up .x17 (by decide)).trans r7_17,
    (up .x19 (by decide)).trans r7_19, (up .x20 (by decide)).trans r7_20, (up .x21 (by decide)).trans r7_21,
    by rw [up .x23 (by decide), r7_23, hcur.1], by rw [up .x24 (by decide), r7_24, hcur.2], ?_,
    (up .x27 (by decide)).trans r7_27, ?_, ?_⟩
  · have raw : u.pc = (if !BitVec.slt (s7.getReg .x20) (s7.getReg .x25 + 1#64) then 3892#64 else 4140#64) + (R + 300#64 - 0x1000#64) := rfl
    rw [raw, r7_20, r7_25, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, slt_small (treeH t) (by omega) (r + 1) (by omega)]
    by_cases hlt : r < treeH t
    · simp [hlt, show ¬treeH t < r + 1 by omega, NibbleTail.pc_reloc R 3892#64 300#64 96#64 (by decide)]
    · simp [hlt, show treeH t < r + 1 by omega, NibbleTail.pc_reloc R 4140#64 300#64 344#64 (by decide)]
  · change s7.getReg .x7 + 64#64 = _; rw [r7_7, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  · change s7.getReg .x25 + 1#64 = _; rw [r7_25, bv_ofNat_add]
  · intro j hj
    rw [hu, SymState.toState_getMem]
    have h56 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 56)) ↔ 8 * j = 56 := eq_ofNat_add_iff (by omega) (by omega)
    have h48 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 48)) ↔ 8 * j = 48 := eq_ofNat_add_iff (by omega) (by omega)
    have h40 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 40)) ↔ 8 * j = 40 := eq_ofNat_add_iff (by omega) (by omega)
    have h32 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 32)) ↔ 8 * j = 32 := eq_ofNat_add_iff (by omega) (by omega)
    have h24 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 24)) ↔ 8 * j = 24 := eq_ofNat_add_iff (by omega) (by omega)
    have h16 : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 16)) ↔ 8 * j = 16 := eq_ofNat_add_iff (by omega) (by omega)
    have h8  : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 (rowA + 8))  ↔ 8 * j = 8  := eq_ofNat_add_iff (by omega) (by omega)
    have h0  : (BitVec.ofNat 64 (rowA + 8 * j) = BitVec.ofNat 64 rowA)        ↔ 8 * j = 0  := eq_ofNat_add_zero_iff (by omega)
    simp only [symStore.res, memEval, Addr.eval, E.eval, r7_7, BitVec.add_zero, bv_ofNat_add, h56, h48, h40, h32, h24, h16, h8, h0]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [rowWords, genRow, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
        r7_10, r7_5, r7_30, r7_11, r7_12, r7_26, r7_14, r7_13]; rfl
  · intro a ha
    rw [hu, SymState.toState_getMem]
    simp only [symStore.res, memEval, Addr.eval, E.eval, r7_7, BitVec.add_zero, bv_ofNat_add]
    have hne : ∀ d < 64, a ≠ BitVec.ofNat 64 (rowA + d) := fun d hd heq => by
      rw [heq, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [if_neg (hne 56 (by decide)), if_neg (hne 48 (by decide)), if_neg (hne 40 (by decide)), if_neg (hne 32 (by decide)),
      if_neg (hne 24 (by decide)), if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
    exact m7 a

private theorem row_loop {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 96, P (R + BitVec.ofNat 64 (4 * i)))
    (t : Nat) (ht : t < 7) :
    ∀ n r (s : MachineState), r + n = treeH t → 1 ≤ r → s.pc = R + 96#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t r) →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) →
      s.getReg .x7 = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * r) →
      s.getReg .x8 = BitVec.ofNat 64 t →
      s.getReg .x16 = 0x10000#64 → s.getReg .x17 = 1#64 → s.getReg .x19 = treeR t →
      s.getReg .x20 = BitVec.ofNat 64 (treeH t) → s.getReg .x21 = BitVec.ofNat 64 t >>> 2 →
      s.getReg .x23 = (rowState t (r - 1)).1 → s.getReg .x24 = (rowState t (r - 1)).2 →
      s.getReg .x25 = BitVec.ofNat 64 r → s.getReg .x27 = 0xffe7f0#64 →
      LebAt s →
      (∀ r' < r - 1, ∀ j < 8,
        s.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0) →
      ∃ u k cyc, k ≤ 75 * (n + 1) ∧ cyc ≤ 80 * (n + 1) ∧ PSteps img P s k cyc u ∧
        u.pc = R + 344#64 ∧
        u.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + treeOff (t + 1)) ∧
        u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) ∧
        u.getReg .x8 = BitVec.ofNat 64 t ∧
        u.getReg .x16 = 0x10000#64 ∧ u.getReg .x17 = 1#64 ∧ u.getReg .x27 = 0xffe7f0#64 ∧
        (∀ r' < treeH t, ∀ j < 8,
          u.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0) ∧
        (∀ a : Word, a.toNat < 0xffe7f0 + 640 * t + 64 * r ∨ 0xffe7f0 + 640 * t + 64 * (treeH t + 1) ≤ a.toNat →
          u.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro r s hrn hr1 hpc hsp ht1 ht2 hs0 ha6 ha7 hs3 hs4 hs5 hs7 hs8 hs9 hs11 hdata hprev
    have hrH : r = treeH t := by omega
    have htp := treeParam_ok t ht
    obtain ⟨u, k, cyc, hk, hcyc, hst, upc, u2, u6, _, u8, u16, u17, _, _, _, _, _, _, u27, uw, um⟩ :=
      row_step hcode hP t r ht hr1 (by omega) s hpc hsp ht1 ht2 hs0 ha6 ha7 hs3 hs4 hs5 hs7 hs8 hs9 hs11 hdata
    refine ⟨u, k, cyc, by omega, by omega, hst, by rw [upc, if_neg (by omega)],
      by rw [u2]; unfold rowOff; rw [if_neg (by omega)]; congr 1; omega,
      u6, u8, u16, u17, u27, fun r' hr' j hj => ?_, fun a ha => um a (by omega)⟩
    by_cases heq : r' + 1 = r
    · rw [heq]; exact uw j hj
    · rw [um _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hprev r' (by omega) j hj
  | succ n ih =>
    intro r s hrn hr1 hpc hsp ht1 ht2 hs0 ha6 ha7 hs3 hs4 hs5 hs7 hs8 hs9 hs11 hdata hprev
    have htp := treeParam_ok t ht
    obtain ⟨s1, k1, c1, hk1, hc1, st1, p1, r1_2, r1_6, r1_7, r1_8, r1_16, r1_17, r1_19, r1_20, r1_21, r1_23, r1_24, r1_25, r1_27, w1, m1⟩ :=
      row_step hcode hP t r ht hr1 (by omega) s hpc hsp ht1 ht2 hs0 ha6 ha7 hs3 hs4 hs5 hs7 hs8 hs9 hs11 hdata
    have hdata1 : LebAt s1 := hdata.of_getMem_eq fun a ha => m1 a (.inr (by omega))
    have hprev1 : ∀ r' < r, ∀ j < 8,
        s1.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0 := by
      intro r' hr' j hj
      by_cases heq : r' + 1 = r
      · rw [heq]; exact w1 j hj
      · rw [m1 _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
        exact hprev r' (by omega) j hj
    obtain ⟨u, k2, c2, hk2, hc2, st2, upc, u2, u6, u8, u16, u17, u27, uw, um⟩ :=
      ih (r + 1) s1 (by omega) (by omega) (by rw [p1, if_pos (by omega)]) r1_2 r1_6 r1_7 r1_8 r1_16 r1_17 r1_19
        r1_20 r1_21 r1_23 r1_24 r1_25 r1_27 hdata1 hprev1
    refine ⟨u, k1 + k2, c1 + c2, by omega, by omega, st1.trans st2, upc, u2, u6, u8, u16, u17, u27, uw, fun a ha => ?_⟩
    rw [um a (by omega), m1 a (by omega)]

private theorem tree_step {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 96, P (R + BitVec.ofNat 64 (4 * i)))
    (t : Nat) (ht : t < 7) (s : MachineState) (hpc : s.pc = R + 20#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + treeOff t))
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 t)
    (ha6 : s.getReg .x16 = 0x10000#64) (ha7 : s.getReg .x17 = 1#64) (hs11 : s.getReg .x27 = 0xffe7f0#64)
    (hdata : LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 + 640 * t ≤ a.toNat → a.toNat < 0xffe7f0 + 640 * (t + 1) → s.getMem a = 0#64) :
    ∃ u k cyc, k ≤ 710 ∧ cyc ≤ 760 ∧ PSteps img P s k cyc u ∧
      u.pc = (if t + 1 < 7 then R + 20#64 else R + 360#64) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + treeOff (t + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * (t + 1)) ∧
      u.getReg .x8 = BitVec.ofNat 64 (t + 1) ∧
      u.getReg .x16 = 0x10000#64 ∧ u.getReg .x17 = 1#64 ∧ u.getReg .x27 = 0xffe7f0#64 ∧
      (∀ i < 80, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * i)) = msWordRaw (80 * t + i)) ∧
      (∀ a : Word, a.toNat < 0xffe7f0 + 640 * t ∨ 0xffe7f0 + 640 * (t + 1) ≤ a.toNat → u.getMem a = s.getMem a) := by
  have htp := treeParam_ok t ht
  have hoff_le : treeOff t + 4 ≤ 138 := by omega
  set off := treeOff t
  have hal : (0xfffd60 + off) % 2 = 0 := by have := treeOff_even t ht; omega
  obtain ⟨s1, st1, p1, r1_20, r1_ne, m1⟩ := lbu_step (img := img) (P := P) (rd := .x20) (rs1 := .x2) (off := 2#12) (A := 0xfffd60 + (off + 2))
    (by decide) (by rw [hpc]; exact hP 5 (by decide)) (by unfold VM_HI; omega)
    (by rw [CodeAt.fetch_at hcode 5 0x00214a03#32 rfl s hpc]; rfl)
    (by rw [hsp, show signExtend12 2#12 = 2#64 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)) (by omega)
  have p1' : s1.pc = R + 24#64 := p1.trans (by rw [hpc]; exact NibbleTail.pc_add_const R 20#64 4#64 24#64 (by decide))
  have r1_20' : s1.getReg .x20 = BitVec.ofNat 64 (treeH t) := by
    rw [r1_20, hdata (off + 2) (by omega), sgData_ms (by omega), htp.2.2.2.2]
  obtain ⟨s2, st2, p2, r2_18, r2_ne, m2⟩ := lhu_step (img := img) (P := P) (rd := .x18) (rs1 := .x2) (off := 0#12) (A := 0xfffd60 + off)
    (by decide) (by rw [p1']; exact hP 6 (by decide)) (by unfold VM_HI; omega)
    (by rw [CodeAt.fetch_at hcode 6 0x00015903#32 rfl s1 p1']; rfl)
    (by rw [r1_ne .x2 (by decide), hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero])
    hal (by omega)
  have p2' : s2.pc = R + 28#64 := p2.trans (by rw [p1']; exact NibbleTail.pc_add_const R 24#64 4#64 28#64 (by decide))
  have r2_18' : s2.getReg .x18 = rowPair off := by
    rw [r2_18, getByte_of_memEq m1, getByte_of_memEq m1,
      show 0xfffd60 + off + 1 = 0xfffd60 + (off + 1) by omega,
      hdata off (by omega), hdata (off + 1) (by omega), sgData_ms (by omega), sgData_ms (by omega), rowPair]
  obtain ⟨sh, st3, p3, r3_19, r3_ne, m3⟩ := lbu_step (img := img) (P := P) (rd := .x19) (rs1 := .x2) (off := 3#12) (A := 0xfffd60 + (off + 3))
    (by decide) (by rw [p2']; exact hP 7 (by decide)) (by unfold VM_HI; omega)
    (by rw [CodeAt.fetch_at hcode 7 0x00314983#32 rfl s2 p2']; rfl)
    (by rw [r2_ne .x2 (by decide), r1_ne .x2 (by decide), hsp, show signExtend12 3#12 = 3#64 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)) (by omega)
  have ph' : sh.pc = R + 32#64 := p3.trans (by rw [p2']; exact NibbleTail.pc_add_const R 28#64 4#64 32#64 (by decide))
  have sh_19 : sh.getReg .x19 = (msParams.getD (off + 3) 0#8).zeroExtend 64 := by
    rw [r3_19, getByte_of_memEq m2, getByte_of_memEq m1, hdata (off + 3) (by omega), sgData_ms (by omega)]
  have sh_mem : ∀ a, sh.getMem a = s.getMem a := fun a => by rw [m3, m2, m1]
  have sh_reg : ∀ reg, reg ∉ [Reg.x18, .x19, .x20] → sh.getReg reg = s.getReg reg := fun reg hr => by
    rw [r3_ne reg (fun h => hr (by rw [h]; simp)), r2_ne reg (fun h => hr (by rw [h]; simp)), r1_ne reg (fun h => hr (by rw [h]; simp))]
  have sh_18 : sh.getReg .x18 = rowPair off := by rw [r3_ne .x18 (by decide), r2_18']
  have sh_20 : sh.getReg .x20 = BitVec.ofNat 64 (treeH t) := by rw [r3_ne .x20 (by decide), r2_ne .x20 (by decide), r1_20']
  have hobH : symHdr.res.obligsSafe sh := by
    simp only [Result.obligsSafe, symHdr.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      sh_reg .x6 (by decide), ht1, BitVec.add_zero, bv_ofNat_add]
    repeat' constructor
    all_goals first | exact safeAccessValid_of_accessValid (addr_accessValid _ (by omega) (by omega)) (NibbleTail.safeRange_hi_1 (by unfold VM_HI; omega) (by omega)) | trivial
  have stH := symRun_psteps_reloc symHdr (by decide) (CodeAt.sub hcode 8 16 (by decide))
    (NibbleTail.hP_sub (k := 8) (m := 16) hP (by decide)) sh ph' hobH
  set s4 := symHdr.res.st.toState sh (symHdr.res.pc.eval sh + (R + 32#64 - 0x1000#64)) with hs4_def
  have s4p : ∀ reg, reg ∉ [Reg.x2, .x7, .x19, .x21, .x22, .x23, .x24, .x25, .x31] → s4.getReg reg = sh.getReg reg :=
    SymState.regsPreserved (clob := [.x2, .x7, .x19, .x21, .x22, .x23, .x24, .x25, .x31]) (by decide) sh _
  have s4_pc : s4.pc = R + 96#64 := by
    change 4160#64 + (R + 32#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4160#64 32#64 96#64 (by decide)
  have s4_19 : s4.getReg .x19 = treeR t := by
    rw [hs4_def, SymState.toState_getReg]
    simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_19, sh_reg .x8 (by decide), hs0, treeR, off]; rfl
  have s4_hdr : ∀ j < 4, s4.getMem (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * j)) = (hdrWords t).getD j 0 := by
    intro j hj
    rw [hs4_def, SymState.toState_getMem]
    have h24 : (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * j) = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 24)) ↔ 8 * j = 24 := eq_ofNat_add_iff (by omega) (by omega)
    have h16 : (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * j) = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 16)) ↔ 8 * j = 16 := eq_ofNat_add_iff (by omega) (by omega)
    have h8  : (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * j) = BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8))  ↔ 8 * j = 8  := eq_ofNat_add_iff (by omega) (by omega)
    have h0  : (BitVec.ofNat 64 (0xffe7f0 + 640 * t + 8 * j) = BitVec.ofNat 64 (0xffe7f0 + 640 * t))      ↔ 8 * j = 0  := eq_ofNat_add_zero_iff (by omega)
    simp only [symHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
      sh_reg .x6 (by decide), ht1, BitVec.add_zero, bv_ofNat_add, h24, h16, h8, h0]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    · simp only [hdrWords, treeR, off, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
        sh_18, sh_19, sh_reg .x8 (by decide), hs0]; try rfl
  have s4_out : ∀ a : Word, a.toNat < 0xffe7f0 + 640 * t ∨ 0xffe7f0 + 640 * t + 32 ≤ a.toNat →
      s4.getMem a = s.getMem a := by
    intro a ha
    rw [hs4_def, SymState.toState_getMem]
    simp only [symHdr.res, memEval, Addr.eval, E.eval, sh_reg .x6 (by decide), ht1, BitVec.add_zero, bv_ofNat_add]
    have hne : ∀ d < 32, a ≠ BitVec.ofNat 64 (0xffe7f0 + 640 * t + d) := fun d hd heq => by
      rw [heq, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [if_neg (hne 24 (by decide)), if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)),
      if_neg (by simpa using hne 0 (by decide))]
    exact sh_mem a
  obtain ⟨s5, kR, cR, hkR, hcR, stR, p5, r5_2, r5_6, r5_8, r5_16, r5_17, r5_27, wR, mR⟩ :=
    row_loop hcode hP t ht (treeH t - 1) 1 s4 (by omega) le_rfl s4_pc
      (by rw [hs4_def, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_reg .x2 (by decide), hsp, bv_ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by simp [rowOff] <;> omega))
      ((s4p .x6 (by decide)).trans ((sh_reg .x6 (by decide)).trans ht1))
      (by rw [hs4_def, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_reg .x6 (by decide), ht1, bv_ofNat_add])
      ((s4p .x8 (by decide)).trans ((sh_reg .x8 (by decide)).trans hs0))
      ((s4p .x16 (by decide)).trans ((sh_reg .x16 (by decide)).trans ha6))
      ((s4p .x17 (by decide)).trans ((sh_reg .x17 (by decide)).trans ha7))
      s4_19 ((s4p .x20 (by decide)).trans sh_20)
      (by rw [hs4_def, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_reg .x8 (by decide), hs0]; rfl)
      rfl rfl rfl ((s4p .x27 (by decide)).trans ((sh_reg .x27 (by decide)).trans hs11))
      (hdata.of_getMem_eq fun a ha => s4_out a (.inr (by omega)))
      (fun r' hr' => absurd hr' (Nat.not_lt_zero r'))
  have stN := symRun_psteps_reloc symNextTr (by decide) (CodeAt.sub hcode 86 4 (by decide))
    (NibbleTail.hP_sub (k := 86) (m := 4) hP (by decide)) s5 p5 trivial
  set u := symNextTr.res.st.toState s5 (symNextTr.res.pc.eval s5 + (R + 344#64 - 0x1000#64)) with hu
  have up : ∀ reg, reg ∉ [Reg.x6, .x8, .x31] → u.getReg reg = s5.getReg reg :=
    SymState.regsPreserved (clob := [.x6, .x8, .x31]) (by decide) s5 _
  refine ⟨u, _, _, by simp [symHdr.res, symNextTr.res]; omega, by simp [symHdr.res, symNextTr.res]; omega,
    ((((st1.trans st2).trans st3).trans stH).trans stR).trans stN, ?_,
    (up .x2 (by decide)).trans r5_2, ?_, ?_,
    (up .x16 (by decide)).trans r5_16, (up .x17 (by decide)).trans r5_17, (up .x27 (by decide)).trans r5_27, ?_, ?_⟩
  · have raw : u.pc = (if (s5.getReg .x8 + 1#64).slt 7#64 then 3772#64 else 4112#64) + (R + 344#64 - 0x1000#64) := rfl
    rw [raw, r5_8, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, slt_small (t + 1) (by omega) 7 (by decide)]
    by_cases hc : t + 1 < 7
    · simp [hc, NibbleTail.pc_reloc R 3772#64 344#64 20#64 (by decide)]
    · simp [hc, NibbleTail.pc_reloc R 4112#64 344#64 360#64 (by decide)]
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
  · intro a ha; change s5.getMem a = s.getMem a; rw [mR a (by omega), s4_out a (by omega)]

private theorem tree_loop {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 96, P (R + BitVec.ofNat 64 (4 * i))) :
    ∀ n t (s : MachineState), t + n = 6 → s.pc = R + 20#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + treeOff t) →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 640 * t) →
      s.getReg .x8 = BitVec.ofNat 64 t →
      s.getReg .x16 = 0x10000#64 → s.getReg .x17 = 1#64 → s.getReg .x27 = 0xffe7f0#64 →
      LebAt s →
      (∀ k < 80 * t, s.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWordRaw k) →
      (∀ a : Word, 0xffe7f0 + 640 * t ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) →
      ∃ u k cyc, k ≤ 710 * (n + 1) ∧ cyc ≤ 760 * (n + 1) ∧ PSteps img P s k cyc u ∧
        u.pc = R + 360#64 ∧
        u.getReg .x2 = 0xfffdea#64 ∧
        u.getReg .x6 = 0xfff970#64 ∧
        u.getReg .x17 = 1#64 ∧
        u.getReg .x27 = 0xffe7f0#64 ∧
        (∀ k < 560, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWordRaw k) ∧
        (∀ a : Word, a.toNat < 0xffe7f0 + 640 * t ∨ 0xfff970 ≤ a.toNat → u.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro t s htn hpc hsp ht1 hs0 ha6 ha7 hs11 hdata hprev hzero
    obtain rfl : t = 6 := by omega
    obtain ⟨u, k, cyc, hk, hc, hst, upc, u2, u6, _, _, u17, u27, uw, um⟩ :=
      tree_step hcode hP 6 (by decide) s hpc hsp ht1 hs0 ha6 ha7 hs11 hdata (fun a h1 h2 => hzero a h1 (by omega))
    refine ⟨u, k, cyc, by omega, by omega, hst, by rw [upc]; rfl,
      by rw [u2, treeOff_7], u6, u17, u27, fun i hi => ?_, fun a ha => um a (by omega)⟩
    by_cases h480 : i < 480
    · rw [um _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hprev i h480
    · have := uw (i - 480) (by omega)
      rwa [show 0xffe7f0 + 640 * 6 + 8 * (i - 480) = 0xffe7f0 + 8 * i by omega,
        show 80 * 6 + (i - 480) = i by omega] at this
  | succ n ih =>
    intro t s htn hpc hsp ht1 hs0 ha6 ha7 hs11 hdata hprev hzero
    obtain ⟨s1, k1, c1, hk1, hc1, st1, p1, r1_2, r1_6, r1_8, r1_16, r1_17, r1_27, w1, m1⟩ :=
      tree_step hcode hP t (by omega) s hpc hsp ht1 hs0 ha6 ha7 hs11 hdata (fun a h1 h2 => hzero a h1 (by omega))
    have hprev1 : ∀ k < 80 * (t + 1), s1.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWordRaw k := by
      intro k hk
      by_cases hlt : k < 80 * t
      · rw [m1 _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]; exact hprev k hlt
      · have := w1 (k - 80 * t) (by omega)
        rwa [show 0xffe7f0 + 640 * t + 8 * (k - 80 * t) = 0xffe7f0 + 8 * k by omega,
          show 80 * t + (k - 80 * t) = k by omega] at this
    obtain ⟨u, k2, c2, hk2, hc2, st2, upc, u2, u6, u17, u27, uw, um⟩ :=
      ih (t + 1) s1 (by omega) (by rw [p1, if_pos (by omega)]) r1_2 r1_6 r1_8 r1_16 r1_17 r1_27
        (hdata.of_getMem_eq fun a ha => m1 a (.inr (by omega))) hprev1
        (fun a h1 h2 => (m1 a (.inr h1)).trans (hzero a (by omega) h2))
    refine ⟨u, k1 + k2, c1 + c2, by omega, by omega, st1.trans st2, upc, u2, u6, u17, u27, uw, fun a ha => ?_⟩
    rw [um a (by omega), m1 a (by omega)]

/-- Relocatable `msWords` generator (`96` words, `≤ 5,000` steps / `≤ 5,400` cycles). -/
theorem generate_psteps {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 96, P (R + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = R)
    (hsp : s.getReg .x2 = 0xfffd60#64) (hs0 : s.getReg .x8 = 0#64) (hleb : LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ u k cyc, k ≤ 5000 ∧ cyc ≤ 5400 ∧ PSteps img P s k cyc u ∧
      u.pc = R + 384#64 ∧ u.getReg .x2 = 0xfffdea#64 ∧ u.getReg .x6 = 0xfff970#64 ∧ u.getReg .x17 = 1#64 ∧
      u.getReg .x27 = 0xffe7f0#64 ∧
      (∀ k < 560, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      (∀ a : Word, a.toNat < 0xffe7f0 ∨ 0xfff970 ≤ a.toNat → u.getMem a = s.getMem a) := by
  have st := symRun_psteps_reloc symInit (by decide) (CodeAt.sub hcode 0 5 (by decide))
    (NibbleTail.hP_sub (k := 0) (m := 5) hP (by decide)) s (by rw [hpc]; exact (BitVec.add_zero R).symm) trivial
  set s1 := symInit.res.st.toState s (symInit.res.pc.eval s + (R + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
  have s1_pc : s1.pc = R + 20#64 := by
    change 4116#64 + (R + 0#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4116#64 0#64 20#64 (by decide)
  obtain ⟨u0, k, c, hk, hc, hrun, hp, rs, rd, r17, r27, table, mem⟩ :=
    tree_loop hcode hP 6 0 s1 rfl s1_pc (by change s.getReg .x2 = _; rw [hsp]; rfl) rfl
      (by change s.getReg .x8 = _; rw [hs0]) rfl rfl rfl
      (hleb.of_getMem_eq fun _ _ => rfl) (fun k hk => absurd hk (Nat.not_lt_zero k)) hzero
  have hobP : symPatch.res.obligsSafe u0 := by
    simp only [Result.obligsSafe, symPatch.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, r27, rd]; decide
  have stP := symRun_psteps_reloc symPatch (by decide) (CodeAt.sub hcode 90 6 (by decide))
    (NibbleTail.hP_sub (k := 90) (m := 6) hP (by decide)) u0 hp hobP
  set u := symPatch.res.st.toState u0 (symPatch.res.pc.eval u0 + (R + 360#64 - 0x1000#64)) with hu_def
  refine ⟨u, _, _, by simp [symInit.res, symPatch.res]; omega, by simp [symInit.res, symPatch.res]; omega,
    (st.trans hrun).trans stP,
    by change 4120#64 + (R + 360#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4120#64 360#64 384#64 (by decide),
    (SymState.regsPreserved (clob := [.x5]) (by decide) u0 _ .x2 (by decide)).trans rs,
    (SymState.regsPreserved (clob := [.x5]) (by decide) u0 _ .x6 (by decide)).trans rd,
    (SymState.regsPreserved (clob := [.x5]) (by decide) u0 _ .x17 (by decide)).trans r17,
    (SymState.regsPreserved (clob := [.x5]) (by decide) u0 _ .x27 (by decide)).trans r27, ?_, ?_⟩
  · intro i hi
    rw [hu_def, SymState.toState_getMem]
    simp only [symPatch.res, memEval, Addr.eval, E.eval, BinOp.eval, r27, rd]
    have ha159 : (0xffe7f0#64 + 1272#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 159) := by decide
    have ha311 : (0xfff970#64 + 18446744073709549624#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 311) := by decide
    rw [ha159, ha311]
    by_cases h311 : i = 311
    · subst h311; rw [if_pos rfl, table 311 (by decide)]; decide +kernel
    · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
      by_cases h159 : i = 159
      · subst h159; rw [if_pos rfl, table 159 (by decide)]; decide +kernel
      · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), table i hi]
        simp [msWordRaw, h159, h311]
  · intro a ha
    rw [hu_def, SymState.toState_getMem]
    simp only [symPatch.res, memEval, Addr.eval, E.eval, BinOp.eval, r27, rd]
    have hne1 : a ≠ (0xfff970#64 + 18446744073709549624#64 : Word) := fun h => by subst h; revert ha; decide
    have hne2 : a ≠ (0xffe7f0#64 + 1272#64 : Word) := fun h => by subst h; revert ha; decide
    rw [if_neg hne1, if_neg hne2]
    exact mem a ha

/-- Full relocatable 156-word Sign table boot (`sgGenCore ++ sgMtPrep ++ MtExpand.bodyWords ++ Rodec.rodecCode ++ NibbleTail.vfWords`).
    Reconstructs `RodataAt`, all 560 `msWords`, and `CodeW.Dig.M.MidTabAt` from `sgData` (657 B at `0xfffd60`). -/
theorem run_boot_body_psteps {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgBootBody) (hP : ∀ i < 156, P (R + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = R)
    (hsp : s.getReg .x2 = 0xfffd60#64) (hs0 : s.getReg .x8 = 0#64) (hleb : LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 18500 ∧ cyc ≤ 19000 ∧ PSteps img P s k cyc t ∧
      t.pc = R + 624#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧
      t.getReg .x27 = 0xffe7f0#64 ∧
      RodataAt t ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      CodeW.Dig.M.MidTabAt t ∧
      (∀ a : Word, a.toNat < 0xffe4f0 → t.getMem a = s.getMem a) := by
  have hgenC : CodeAt img R sgGenCore := by
    have h := CodeAt.sub hcode 0 96 (by decide)
    have he : (sgBootBody.drop 0).take 96 = sgGenCore := by decide +kernel
    rw [he] at h; simpa using h
  have hprepC : CodeAt img (R + 384#64) sgMtPrep := by
    have h := CodeAt.sub hcode 96 3 (by decide)
    have he : (sgBootBody.drop 96).take 3 = sgMtPrep := by decide +kernel
    rw [he] at h; exact h
  have hmtC : CodeAt img (R + 396#64) MtExpand.bodyWords := by
    have h := CodeAt.sub hcode 99 24 (by decide)
    have he : (sgBootBody.drop 99).take 24 = MtExpand.bodyWords := by decide +kernel
    rw [he] at h; exact h
  have hrdC : CodeAt img (R + 492#64) Rodec.rodecCode := by
    have h := CodeAt.sub hcode 123 19 (by decide)
    have he : (sgBootBody.drop 123).take 19 = Rodec.rodecCode := by decide +kernel
    rw [he] at h; exact h
  have hntC : CodeAt img (R + 568#64) NibbleTail.vfWords := by
    have h := CodeAt.sub hcode 142 14 (by decide)
    have he : (sgBootBody.drop 142).take 14 = NibbleTail.vfWords := by decide +kernel
    rw [he] at h; exact h
  obtain ⟨u1, k1, c1, hk1, hc1, st1, p1, u1_2, _, u1_17, u1_27, hms, hm1⟩ :=
    generate_psteps hgenC (fun i hi => hP i (by omega)) s hpc hsp hs0 hleb hzero
  have stP := symRun_psteps_reloc symMtPrep (by decide) hprepC
    (NibbleTail.hP_sub (k := 96) (m := 3) hP (by decide)) u1 p1 trivial
  set u2 := symMtPrep.res.st.toState u1 (symMtPrep.res.pc.eval u1 + (R + 384#64 - 0x1000#64)) with hu2
  have u2p : ∀ reg, reg ∉ [Reg.x4, .x6, .x31] → u2.getReg reg = u1.getReg reg :=
    SymState.regsPreserved (clob := [.x4, .x6, .x31]) (by decide) u1 _
  have p2 : u2.pc = R + 396#64 := by
    change 4108#64 + (R + 384#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4108#64 384#64 396#64 (by decide)
  have u2_6 : u2.getReg .x6 = 0xffe4f0#64 := by
    rw [hu2, SymState.toState_getReg]; simp only [symMtPrep.res, RegFile.get, E.eval, BinOp.eval, u1_27]; decide
  have u2_leb : LebAt u2 := hleb.of_getMem_eq fun a ha => hm1 a (.inr (by omega))
  obtain ⟨u3, st3, p3, u3_10, u3_6, u3_4, u3_29, hr0, hr1, hr14, hmt, hm3, hreg3⟩ :=
    MtExpand.run_body_psteps hmtC (NibbleTail.hP_sub (k := 99) (m := 24) hP (by decide))
      0xfffdea (by decide) (by decide) u2 p2
      ((u2p .x2 (by decide)).trans u1_2) u2_6 rfl ((u2p .x17 (by decide)).trans u1_17) rfl
      (fun i hi => by rw [show 0xfffdea + i = 0xfffd60 + (138 + i) by omega, u2_leb _ (by omega), sgData_mt_all i hi])
  have p3' : u3.pc = R + 492#64 := p3.trans (NibbleTail.pc_add_const R 396#64 96#64 492#64 (by decide))
  have u3_leb : ∀ i < 375, u3.getByte (BitVec.ofNat 64 (0xfffe78 + i)) = vfData.getD i 0#8 := fun i hi => by
    unfold MachineState.getByte
    rw [hm3 _ (.inr (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)))]
    have hb := u2_leb (280 + i) (by omega)
    rw [show 0xfffd60 + (280 + i) = 0xfffe78 + i by omega, sgData_vf_all i hi] at hb
    exact hb
  obtain ⟨u4, st4, p4, u4_10, u4_6, hdw, hm4, hreg4⟩ :=
    Rodec.rd_run_psteps hrdC (NibbleTail.hP_sub (k := 123) (m := 19) hP (by decide))
      0xfffe78 (by decide) (by decide) u3 p3' u3_10 u3_6 u3_4 u3_29 (fun i hi => u3_leb i (by omega))
  have p4' : u4.pc = R + 568#64 := p4.trans (NibbleTail.pc_add_const R 492#64 76#64 568#64 (by decide))
  have u4_4 : u4.getReg .x4 = 0x1000000#64 := (hreg4 .x4 (by decide)).trans u3_4
  have u4_src : ∀ j < 120, u4.getByte (BitVec.ofNat 64 (0xffff77 + j)) = NibbleTail.lzData j := fun j hj => by
    unfold MachineState.getByte
    rw [hm4 _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))]
    have hb := u3_leb (255 + j) (by omega)
    rw [show 0xfffe78 + (255 + j) = 0xffff77 + j by omega] at hb
    exact hb
  obtain ⟨t, st5, p5, hreg5, hro, hm5⟩ :=
    NibbleTail.run_vf_psteps hntC (NibbleTail.hP_sub (k := 142) (m := 14) hP (by decide))
      0xffff77 (by decide) (by decide) u4 p4' u4_10 u4_6 u4_4 u4_src (NibbleTail.roPreBytes_of_words hdw)
  have hkeep3 : ∀ a : Word, a.toNat < 0xfffa70 → t.getMem a = u3.getMem a := fun a ha =>
    (hm5 a (by omega)).trans (hm4 a (.inl ha))
  refine ⟨t, _, _, by simp [symMtPrep.res]; omega, by simp [symMtPrep.res]; omega,
    (((st1.trans stP).trans st3).trans st4).trans st5,
    p5.trans (NibbleTail.pc_add_const R 568#64 56#64 624#64 (by decide)),
    (hreg5 .x4 (by decide)).trans u4_4,
    (hreg5 .x27 (by decide)).trans ((hreg4 .x27 (by decide)).trans ((hreg3 .x27 (by decide)).trans ((u2p .x27 (by decide)).trans u1_27))),
    hro, ?_, ?_, ?_⟩
  · intro k hk
    rw [hkeep3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      hm3 _ (.inr (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))]
    exact hms k hk
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hkeep3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hr0 i hi]; exact r0_words i hi
    · rw [hkeep3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hr1 i hi]; exact r1_words i hi
    · rw [hkeep3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hr14 i hi]; exact r14_words i hi
    · rw [hkeep3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hmt i hi]; exact mt_words i hi
  · intro a ha
    rw [hkeep3 a (by omega), hm3 a (.inl ha)]
    exact hm1 a (.inl (by omega))

end ShrincsGolfCandidate.S2769.Machine.SgGen
