-- PiHiker. Incorporates @yukonautominer's 5,301-byte verifier and
-- the 661-byte signer data suffix from Layr-Labs/shrincs.golf #923
-- (df80167fec8f8269b748f4214737ff42aa03bbb7, Apache-2.0).
import Mathlib.Data.List.GetD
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

theorem data_length : sgData.length = 661 := by decide +kernel

/-- All 661 bytes of `sgData` sit at `SG_DB = 0xfffd60`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 661, s.getByte (BitVec.ofNat 64 (0xfffd60 + i)) = sgData.getD i 0#8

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

/-! PR 898's tables. Tree `t` has `4 + 2 H` bytes in `msParams` at `treeOff t`:
`+0..1` the pair `tip0 ||| c5(row 1) <<< 10`, `+2` the byte `H ||| R <<< 4`, `+3` the table's dword offset / 8,
then the rows: row `r` has its pair at `treeOff t + 2 + 2 r` (row 1: `c2`; row `r ≥ 2`: `c5 ||| c2 <<< 4`).
Table `t` is written at dword `tabOff t` (`msOffset t` of PR 898) and covers `tabCnt t` dwords (`msCount t`). -/

/-- Number of active rows `H` for each of the 7 trees. -/
def treeHs : List Nat := [9, 10, 9, 9, 6, 7, 8]
/-- Byte offset in `msParams` where tree `t` starts (`treeOff 7 = 144`). -/
def treeOffs : List Nat := [0, 22, 46, 68, 90, 106, 124, 144]
/-- Dword offset and dword count of table `t` in `msWords`. -/
def tabOffs : List Nat := [0, 80, 480, 240, 320, 400, 168]
def tabCnts : List Nat := [80, 88, 80, 80, 80, 80, 72]

def treeH (t : Nat) : Nat := treeHs.getD t 0
def treeOff (t : Nat) : Nat := treeOffs.getD t 0
def tabOff (t : Nat) : Nat := tabOffs.getD t 0
def tabCnt (t : Nat) : Nat := tabCnts.getD t 0
/-- Data offset held in `x2` while row `r` (`1 ≤ r`) is made: its pair is at `rowOff t r + 4`. -/
def rowOff (t r : Nat) : Nat := treeOff t + 2 * (r - 1)

def rowPair (off : Nat) : Word :=
  (msParams.getD off 0#8).zeroExtend 64 ||| ((msParams.getD (off + 1) 0#8).zeroExtend 64 <<< 8)

def rowC5 (off : Nat) (first : Prop) [Decidable first] : Word :=
  if first then (msParams.getD (off + 1) 0#8).zeroExtend 64 >>> 2 else rowPair (off + 4) &&& 15#64

def rowC2 (off : Nat) (first : Prop) [Decidable first] : Word :=
  if first then rowPair (off + 4) else rowPair (off + 4) >>> 4

def treeR (t : Nat) : Word :=
  (msParams.getD (treeOff t + 2) 0#8).zeroExtend 64 >>> 4

/-- Pure RV64IM-exact computation of row `r` (`1 ≤ r ≤ H`) of tree `t` from `msParams` at `off`. -/
def genRow (t H r : Nat) (cur0 cur7 : Word) (off : Nat) : List Word × Word × Word :=
  let c5 := rowC5 off (r = 1)
  let c2 := rowC2 off (r = 1)
  let isFts : Word := BitVec.ofNat 64 t >>> 2
  let rw : Word := BitVec.ofNat 64 r
  let hw : Word := BitVec.ofNat 64 H
  let c1 : Word := if r = H then (c2 * 48#64) >>> 1 else c2 * 48#64
  let sh : Word := c1 <<< (rw.toNat % 64)
  let c0 : Word := cur0 - sh
  let cur0' : Word := cur0 + sh
  let c3 : Word := (1#64 <<< ((c5 + 0xfffffffffffffffd#64).toNat % 64)) + 0xffffffffffffffff#64
  let d : Word := 1#64 <<< ((c5 + rw).toNat % 64)
  let c4 : Word := cur7 - d
  let c7 : Word := if r = 1 then c4 else cur7
  let cur7' : Word := cur7 + (if r = 1 then d else d <<< 1)
  let dd : Word := hw - rw + 0xffffffffffffffff#64 - isFts - isFts
  let e : Word := if dd.slt 0#64 then dd ^^^ 0xffffffffffffffff#64 else dd
  let c6 : Word :=
    if dd.slt 0#64 ∧ isFts ≠ 0#64 then (e <<< 28) + 0x500#64
    else
      let base := ((e <<< 28) + (isFts <<< 10)) + 0x200#64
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
  let tip0 : Word := rowPair off &&& 1023#64
  let isFts : Word := BitVec.ofNat 64 t >>> 2
  let hasOff : Word := if (0#64 : Word).ult (BitVec.ofNat 64 t ^^^ 3#64) then 1#64 else 0#64
  [tip0, treeR t, (isFts <<< 7) - isFts, hasOff]

/-- What the row model writes before the final patch: PR 898's words with six residuals added back. -/
def msWordRaw (k : Nat) : Word :=
  if k = 167 then msWords.getD 167 0 + 0x200#64
  else if k = 303 then msWords.getD 303 0 + 0x1770#64
  else if k = 308 ∨ k = 311 ∨ k = 316 then msWords.getD k 0 + 0x2ee0#64
  else if k = 319 then msWords.getD 319 0 + 0x3520#64
  else msWords.getD k 0

theorem treeParam_ok : ∀ t < 7,
    1 ≤ treeH t ∧ treeH t ≤ 10 ∧
    treeOff (t + 1) = treeOff t + 4 + 2 * treeH t ∧
    treeOff (t + 1) ≤ 144 ∧
    tabOff t + tabCnt t ≤ 560 ∧ 8 * (treeH t + 1) ≤ tabCnt t ∧ tabCnt t % 8 = 0 ∧
    (msParams.getD (treeOff t + 2) 0#8).zeroExtend 64 &&& 15#64 = BitVec.ofNat 64 (treeH t) ∧
    ((msParams.getD (treeOff t + 3) 0#8).zeroExtend 64 <<< 6) + 0xffe7f0#64 =
      BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t) := by decide +kernel

theorem treeOff_7 : treeOff 7 = 144 := by decide
private theorem treeOff_even : ∀ t < 7, treeOff t % 2 = 0 := by decide +kernel
theorem tab_disj : ∀ j < 7, ∀ k < 7, j ≠ k →
    tabOff j + tabCnt j ≤ tabOff k ∨ tabOff k + tabCnt k ≤ tabOff j := by decide +kernel
theorem tab_cover : ∀ i < 560, ∃ j < 7, tabOff j ≤ i ∧ i < tabOff j + tabCnt j := by decide +kernel
theorem tabOff_6 : tabOff 6 = 168 := by decide

theorem slt_small : ∀ a < 16, ∀ b < 16,
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by decide

theorem hdrWords_eq : ∀ t < 7, ∀ j < 4,
    (hdrWords t).getD j 0 = msWordRaw (tabOff t + j) := by decide +kernel

theorem hdrZero_eq : ∀ t < 7, ∀ j < 4,
    msWordRaw (tabOff t + 4 + j) = 0#64 := by decide +kernel

private theorem check_rowWords_eq_0 : ∀ r < 10, ∀ j < 8, 8 * (r + 2) ≤ tabCnt 0 →
    (if r < treeH 0 then (rowWords 0 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (tabOff 0 + 8 * (r + 1) + j) := by decide +kernel
private theorem check_rowWords_eq_1 : ∀ r < 10, ∀ j < 8, 8 * (r + 2) ≤ tabCnt 1 →
    (if r < treeH 1 then (rowWords 1 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (tabOff 1 + 8 * (r + 1) + j) := by decide +kernel
private theorem check_rowWords_eq_2 : ∀ r < 10, ∀ j < 8, 8 * (r + 2) ≤ tabCnt 2 →
    (if r < treeH 2 then (rowWords 2 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (tabOff 2 + 8 * (r + 1) + j) := by decide +kernel
private theorem check_rowWords_eq_3 : ∀ r < 10, ∀ j < 8, 8 * (r + 2) ≤ tabCnt 3 →
    (if r < treeH 3 then (rowWords 3 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (tabOff 3 + 8 * (r + 1) + j) := by decide +kernel
private theorem check_rowWords_eq_4 : ∀ r < 10, ∀ j < 8, 8 * (r + 2) ≤ tabCnt 4 →
    (if r < treeH 4 then (rowWords 4 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (tabOff 4 + 8 * (r + 1) + j) := by decide +kernel
private theorem check_rowWords_eq_5 : ∀ r < 10, ∀ j < 8, 8 * (r + 2) ≤ tabCnt 5 →
    (if r < treeH 5 then (rowWords 5 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (tabOff 5 + 8 * (r + 1) + j) := by decide +kernel
private theorem check_rowWords_eq_6 : ∀ r < 10, ∀ j < 8, 8 * (r + 2) ≤ tabCnt 6 →
    (if r < treeH 6 then (rowWords 6 (r + 1)).getD j 0 else 0#64) =
      msWordRaw (tabOff 6 + 8 * (r + 1) + j) := by decide +kernel

theorem rowWords_eq : ∀ t < 7, ∀ r < 10, ∀ j < 8, 8 * (r + 2) ≤ tabCnt t →
    (if r < treeH t then (rowWords t (r + 1)).getD j 0 else 0#64) =
      msWordRaw (tabOff t + 8 * (r + 1) + j) := by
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

private theorem sgData_ms_all : ∀ i < 144, sgData.getD i 0#8 = msParams.getD i 0#8 := by
  simpa only [Nat.zero_add] using bytes_get sgData msParams 0 144 (by decide +kernel)
private theorem sgData_ms {i : Nat} (hi : i < 144) : sgData.getD i 0#8 = msParams.getD i 0#8 := sgData_ms_all i hi

private theorem sgData_mt_all : ∀ i < 142, sgData.getD (144 + i) 0#8 = mtPacked.getD i 0#8 := bytes_get sgData mtPacked 144 142 (by decide +kernel)
private theorem sgData_vf_all : ∀ i < 375, sgData.getD (286 + i) 0#8 = vfData.getD i 0#8 := bytes_get sgData vfData 286 375 (by decide +kernel)

/-! ### Relocatable code definitions (`112w` `sgGenCore`, `3w` `sgMtPrep`, `172w` `sgBootBody`) -/

def sgGenCore : List (BitVec 32) := [
  0x00ffedb7#32, 0x7f0d8d93#32, 0x00100893#32, 0x01089813#32, 0x00214a03#32,
  0x00015903#32, 0x00314303#32, 0x00631313#32, 0x01b30333#32, 0x004a5993#32,
  0x00fa7a13#32, 0x3ff97913#32, 0x00344b13#32, 0x01603b33#32, 0x00245a93#32,
  0x01233023#32, 0x01333423#32, 0x007a9f93#32, 0x415f8fb3#32, 0x01f33823#32,
  0x01633c23#32, 0x00190bb7#32, 0x005b8c37#32, 0x00100c93#32, 0x04030393#32,
  0x011c9c63#32, 0x00410f13#32, 0x000f5f03#32, 0x00114d03#32, 0x002d5d13#32,
  0x0140006f#32, 0x00410f13#32, 0x000f5f03#32, 0x00ff7d13#32, 0x004f5f13#32,
  0x03000293#32, 0x025f02b3#32, 0x014c9463#32, 0x0012d293#32, 0x01929fb3#32,
  0x41fb8533#32, 0x01fb8bb3#32, 0xffdd0f93#32, 0x01f895b3#32, 0xfff58593#32,
  0x019d0633#32, 0x00c89fb3#32, 0x41fc0633#32, 0x000c0693#32, 0x011c9663#32,
  0x00060693#32, 0x0080006f#32, 0x001f9f93#32, 0x01fc0c33#32, 0x419a0733#32,
  0xfff70713#32, 0x41570733#32, 0x41570733#32, 0x00075c63#32, 0xfff74713#32,
  0x000a8863#32, 0x01c71713#32, 0x50070713#32, 0x0280006f#32, 0x01c71713#32,
  0x00aa9f93#32, 0x01f70733#32, 0x20070713#32, 0x000a9663#32, 0x00c41f93#32,
  0x01f70733#32, 0x01981fb3#32, 0x41f70733#32, 0x00a3b023#32, 0x0053b423#32,
  0x01e3b823#32, 0x00b3bc23#32, 0x02c3b023#32, 0x03a3b423#32, 0x02e3b823#32,
  0x02d3bc23#32, 0x04038393#32, 0x001c8c93#32, 0x00210113#32, 0xf19a5ae3#32,
  0x00410113#32, 0x00140413#32, 0x00700f93#32, 0xebf448e3#32, 0xff833283#32,
  0xe0028293#32, 0xfe533c23#32, 0xffffdfb7#32, 0x120f8f93#32, 0x46033283#32,
  0x01f282b3#32, 0x46533023#32, 0x47833283#32, 0x01f282b3#32, 0x46533c23#32,
  0x4a033283#32, 0x01f282b3#32, 0x4a533023#32, 0x41f00f33#32, 0x001f5f13#32,
  0x43833283#32, 0x41e282b3#32, 0x42533c23#32, 0x9c0f8f13#32, 0x4b833283#32,
  0x01e282b3#32, 0x4a533c23#32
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

shrincs_block symInit      := symRun {} (sgBlk 0 4)   0x1000#64 6
shrincs_block symHdrA      := symRun {} (sgBlk 7 2)   0x1000#64 4
shrincs_block symHdr       := symRun {} (sgBlk 9 16)  0x1000#64 18
shrincs_block symRowBranch := symRun {} (sgBlk 25 1)  0x1000#64 2
shrincs_block symAddiA     := symRun {} (sgBlk 26 1)  0x1000#64 2
shrincs_block symAddiB     := symRun {} (sgBlk 31 1)  0x1000#64 2
shrincs_block symRowFirst  := symRun {} (sgBlk 29 2)  0x1000#64 3
shrincs_block symRowSmall  := symRun {} (sgBlk 33 2)  0x1000#64 3
shrincs_block symR1        := symRun {} (sgBlk 35 3)  0x1000#64 4
shrincs_block symLast      := symRun {} (sgBlk 38 1)  0x1000#64 2
shrincs_block symC0Norm    := symRun {} (sgBlk 39 3)  0x1000#64 4
shrincs_block symR2        := symRun {} (sgBlk 42 8)  0x1000#64 10
shrincs_block symReq1      := symRun {} (sgBlk 50 2)  0x1000#64 3
shrincs_block symRgt1      := symRun {} (sgBlk 52 1)  0x1000#64 2
shrincs_block symR3        := symRun {} (sgBlk 53 5)  0x1000#64 6
shrincs_block symC6Br      := symRun {} (sgBlk 58 1)  0x1000#64 2
shrincs_block symC6Neg     := symRun {} (sgBlk 59 2)  0x1000#64 3
shrincs_block symC6F       := symRun {} (sgBlk 61 3)  0x1000#64 4
shrincs_block symC6Com     := symRun {} (sgBlk 64 5)  0x1000#64 6
shrincs_block symC6T       := symRun {} (sgBlk 69 2)  0x1000#64 3
shrincs_block symC6Sub     := symRun {} (sgBlk 71 2)  0x1000#64 3
shrincs_block symStore     := symRun {} (sgBlk 73 12) 0x1000#64 13
shrincs_block symNextTr    := symRun {} (sgBlk 85 4)  0x1000#64 5
shrincs_block symPatch     := symRun { noAlias := true } (sgBlk 89 23) 0x1000#64 25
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

private theorem nm {reg : Reg} {l l' : List Reg} (h : reg ∉ l) (hsub : ∀ x ∈ l', x ∈ l) : reg ∉ l' :=
  fun hm => h (hsub _ hm)

theorem tab_bound : ∀ j < 7, tabOff j + tabCnt j ≤ 560 ∧ tabCnt j ≤ 88 := by decide

/-- Rows of trees `t .. 6`. -/
def hTail (t : Nat) : Nat := (treeHs.drop t).sum
theorem hTail_succ : ∀ t < 7, hTail t = treeH t + hTail (t + 1) := by decide
theorem hTail_7 : hTail 7 = 0 := by decide
theorem hTail_0 : hTail 0 = 58 := by decide

private theorem row_load {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 112, P (R + BitVec.ofNat 64 (4 * i)))
    (t r : Nat) (ht : t < 7) (hr : 1 ≤ r) (hrH : r ≤ treeH t)
    (s : MachineState) (hpc : s.pc = R + 100#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t r))
    (ha7 : s.getReg .x17 = 1#64) (hs9 : s.getReg .x25 = BitVec.ofNat 64 r) (hdata : LebAt s) :
    ∃ u k, k ≤ 6 ∧ PSteps img P s k k u ∧ u.pc = R + 140#64 ∧
      u.getReg .x26 = rowC5 (rowOff t r) (r = 1) ∧ u.getReg .x30 = rowC2 (rowOff t r) (r = 1) ∧
      (∀ reg, reg ∉ [Reg.x26, .x30] → u.getReg reg = s.getReg reg) ∧
      (∀ a, u.getMem a = s.getMem a) := by
  have htp := treeParam_ok t ht
  have hal := treeOff_even t ht
  set off := rowOff t r with hoff
  have hal' : (0xfffd60 + (off + 4)) % 2 = 0 := by unfold rowOff at hoff; omega
  have hbound : off + 6 ≤ 144 := by unfold rowOff at hoff; omega
  have hb := symRun_psteps_reloc symRowBranch (by decide) (CodeAt.sub hcode 25 1 (by decide))
    (NibbleTail.hP_sub (k := 25) (m := 1) hP (by decide)) s hpc trivial
  let v := symRowBranch.res.st.toState s (symRowBranch.res.pc.eval s + (R + 100#64 - 0x1000#64))
  have vp : v.pc = if r = 1 then R + 104#64 else R + 124#64 := by
    have raw : v.pc = (if s.getReg .x25 != s.getReg .x17 then 4120#64 else 4100#64) + (R + 100#64 - 0x1000#64) := rfl
    rw [raw, hs9, ha7]
    by_cases he : r = 1
    · subst r; simp [NibbleTail.pc_reloc R 4100#64 100#64 104#64 (by decide)]
    · have hn : (BitVec.ofNat 64 r : Word) ≠ 1#64 := ofNat_ne he (by omega) (by decide)
      rw [bne_iff_ne.mpr hn]; simp [he, NibbleTail.pc_reloc R 4120#64 100#64 124#64 (by decide)]
  have hmem : ∀ a, v.getMem a = s.getMem a := fun _ => rfl
  have hv : ∀ reg, v.getReg reg = s.getReg reg := fun reg =>
    (SymState.regsPreserved (clob := []) (by decide : regFilePreserved [] symRowBranch.res.st.regs = true) s _) reg (by simp)
  have hA4 : v.getReg .x2 + signExtend12 4#12 = BitVec.ofNat 64 (0xfffd60 + (off + 4)) := by
    rw [hv .x2, hsp, show signExtend12 4#12 = 4#64 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  have r30 : ((v.getByte (BitVec.ofNat 64 (0xfffd60 + (off + 4)))).zeroExtend 64 |||
        ((v.getByte (BitVec.ofNat 64 (0xfffd60 + (off + 4) + 1))).zeroExtend 64 <<< 8)) = rowPair (off + 4) := by
    rw [getByte_of_memEq hmem, getByte_of_memEq hmem,
      show 0xfffd60 + (off + 4) + 1 = 0xfffd60 + (off + 4 + 1) by omega,
      hdata (off + 4) (by omega), hdata (off + 4 + 1) (by omega), sgData_ms (by omega), sgData_ms (by omega), rowPair]
  by_cases he : r = 1
  · have vp1 : v.pc = R + 104#64 := by rw [vp, if_pos he]
    -- D: lhu2 (`addi x30,x2,4; lhu x30,0(x30)` at words 26, 27)
    have ha := symRun_psteps_reloc symAddiA (by decide) (CodeAt.sub hcode 26 1 (by decide))
      (NibbleTail.hP_sub (k := 26) (m := 1) hP (by decide)) v vp1 trivial
    let x0 := symAddiA.res.st.toState v (symAddiA.res.pc.eval v + (R + 104#64 - 0x1000#64))
    have px0 : x0.pc = R + 108#64 := by
      change 4100#64 + (R + 104#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4100#64 104#64 108#64 (by decide)
    have hx0 : ∀ reg, reg ≠ .x30 → x0.getReg reg = v.getReg reg := fun reg h =>
      SymState.regsPreserved (clob := [.x30]) (by decide : regFilePreserved [.x30] symAddiA.res.st.regs = true) v _ reg (by simpa using h)
    have hA0 : x0.getReg .x30 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffd60 + (off + 4)) := by
      change v.getReg .x2 + signExtend12 4#12 + signExtend12 0#12 = _
      rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact hA4
    obtain ⟨x, hx, px, rx, rxne, mx⟩ := lhu_step (img := img) (P := P) (rd := .x30) (rs1 := .x30) (off := 0#12) (A := 0xfffd60 + (off + 4))
      (by decide) (by rw [px0]; exact hP 27 (by decide)) (by unfold VM_HI; omega)
      (by rw [CodeAt.fetch_at hcode 27 0x000f5f03#32 rfl x0 px0]; rfl) hA0 hal' (by omega)
    have px1 : x.pc = R + 112#64 := px.trans (by rw [px0]; exact NibbleTail.pc_add_const R 108#64 4#64 112#64 (by decide))
    have hxs : x.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + off) :=
      (rxne .x2 (by decide)).trans ((hx0 .x2 (by decide)).trans ((hv .x2).trans hsp))
    obtain ⟨y, hy, py, ry, ryne, my⟩ := lbu_step (img := img) (P := P) (rd := .x26) (rs1 := .x2) (off := 1#12) (A := 0xfffd60 + (off + 1))
      (by decide) (by rw [px1]; exact hP 28 (by decide)) (by unfold VM_HI; omega)
      (by rw [CodeAt.fetch_at hcode 28 0x00114d03#32 rfl x px1]; rfl)
      (by rw [hxs, show signExtend12 1#12 = 1#64 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega))
      (by omega)
    have py1 : y.pc = R + 116#64 := py.trans (by rw [px1]; exact NibbleTail.pc_add_const R 112#64 4#64 116#64 (by decide))
    have hz := symRun_psteps_reloc symRowFirst (by decide) (CodeAt.sub hcode 29 2 (by decide))
      (NibbleTail.hP_sub (k := 29) (m := 2) hP (by decide)) y py1 trivial
    let u := symRowFirst.res.st.toState y (symRowFirst.res.pc.eval y + (R + 116#64 - 0x1000#64))
    have hmemx : ∀ a, x.getMem a = s.getMem a := fun a => (mx a).trans ((show x0.getMem a = v.getMem a from rfl).trans (hmem a))
    refine ⟨u, 6, by decide, ((((hb.trans ha).trans hx).trans hy).trans hz),
      by change 4120#64 + (R + 116#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4120#64 116#64 140#64 (by decide),
      ?_, ?_, ?_, ?_⟩
    · change y.getReg .x26 >>> 2 = _
      rw [ry, getByte_of_memEq hmemx, hdata (off + 1) (by omega), sgData_ms (by omega), rowC5, if_pos he]
    · change y.getReg .x30 = _
      rw [ryne .x30 (by decide), rx]
      exact (show _ = rowPair (off + 4) from r30).trans (by rw [rowC2, if_pos he])
    · intro reg h
      have h26 : reg ≠ .x26 := fun e => h (by simp [e])
      have h30 : reg ≠ .x30 := fun e => h (by simp [e])
      have hr := SymState.regsPreserved (clob := [.x26])
        (by decide : regFilePreserved [.x26] symRowFirst.res.st.regs = true) y (symRowFirst.res.pc.eval y + (R + 116#64 - 0x1000#64))
      exact (hr reg (by simpa using h26)).trans ((ryne reg h26).trans ((rxne reg h30).trans ((hx0 reg h30).trans (hv reg))))
    · intro a; exact (my a).trans (hmemx a)
  · have vp1 : v.pc = R + 124#64 := by rw [vp, if_neg he]
    -- D: lhu2 (`addi x30,x2,4; lhu x30,0(x30)` at words 31, 32)
    have ha := symRun_psteps_reloc symAddiB (by decide) (CodeAt.sub hcode 31 1 (by decide))
      (NibbleTail.hP_sub (k := 31) (m := 1) hP (by decide)) v vp1 trivial
    let x0 := symAddiB.res.st.toState v (symAddiB.res.pc.eval v + (R + 124#64 - 0x1000#64))
    have px0 : x0.pc = R + 128#64 := by
      change 4100#64 + (R + 124#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4100#64 124#64 128#64 (by decide)
    have hx0 : ∀ reg, reg ≠ .x30 → x0.getReg reg = v.getReg reg := fun reg h =>
      SymState.regsPreserved (clob := [.x30]) (by decide : regFilePreserved [.x30] symAddiB.res.st.regs = true) v _ reg (by simpa using h)
    have hA0 : x0.getReg .x30 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffd60 + (off + 4)) := by
      change v.getReg .x2 + signExtend12 4#12 + signExtend12 0#12 = _
      rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact hA4
    obtain ⟨x, hx, px, rx, rxne, mx⟩ := lhu_step (img := img) (P := P) (rd := .x30) (rs1 := .x30) (off := 0#12) (A := 0xfffd60 + (off + 4))
      (by decide) (by rw [px0]; exact hP 32 (by decide)) (by unfold VM_HI; omega)
      (by rw [CodeAt.fetch_at hcode 32 0x000f5f03#32 rfl x0 px0]; rfl) hA0 hal' (by omega)
    have px1 : x.pc = R + 132#64 := px.trans (by rw [px0]; exact NibbleTail.pc_add_const R 128#64 4#64 132#64 (by decide))
    have hz := symRun_psteps_reloc symRowSmall (by decide) (CodeAt.sub hcode 33 2 (by decide))
      (NibbleTail.hP_sub (k := 33) (m := 2) hP (by decide)) x px1 trivial
    let u := symRowSmall.res.st.toState x (symRowSmall.res.pc.eval x + (R + 132#64 - 0x1000#64))
    have r30' : x.getReg .x30 = rowPair (off + 4) := by
      rw [rx]; exact r30
    refine ⟨u, 5, by decide, (((hb.trans ha).trans hx).trans hz),
      by change 4104#64 + (R + 132#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4104#64 132#64 140#64 (by decide),
      ?_, ?_, ?_, ?_⟩
    · change x.getReg .x30 &&& 15#64 = _; rw [r30', rowC5, if_neg he]
    · change x.getReg .x30 >>> 4 = _; rw [r30', rowC2, if_neg he]
    · intro reg h
      have h30 : reg ≠ .x30 := fun e => h (by simp [e])
      have hr := SymState.regsPreserved (clob := [.x26, .x30])
        (by decide : regFilePreserved [.x26, .x30] symRowSmall.res.st.regs = true) x (symRowSmall.res.pc.eval x + (R + 132#64 - 0x1000#64))
      exact (hr reg h).trans ((rxne reg h30).trans ((hx0 reg h30).trans (hv reg)))
    · intro a; exact (mx a).trans ((show x0.getMem a = v.getMem a from rfl).trans (hmem a))


set_option maxRecDepth 40000 in
set_option maxHeartbeats 1600000 in
private theorem row_step {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 112, P (R + BitVec.ofNat 64 (4 * i)))
    (t r : Nat) (ht : t < 7) (hr1 : 1 ≤ r) (hrH : r ≤ treeH t)
    (s : MachineState) (hpc : s.pc = R + 100#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t r))
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t))
    (ht2 : s.getReg .x7 = BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 64 * r))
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
    ∃ u k cyc, k ≤ 60 ∧ cyc ≤ 76 ∧ PSteps img P s k cyc u ∧
      u.pc = (if r < treeH t then R + 100#64 else R + 340#64) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t (r + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t) ∧
      u.getReg .x7 = BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 64 * (r + 1)) ∧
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
      (∀ j < 8, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 64 * r + 8 * j)) = (rowWords t r).getD j 0) ∧
      (∀ a : Word, a.toNat < 0xffe7f0 + 8 * tabOff t + 64 * r ∨ 0xffe7f0 + 8 * tabOff t + 64 * (r + 1) ≤ a.toNat →
        u.getMem a = s.getMem a) := by
  have htp := treeParam_ok t ht
  have hbd := tab_bound t ht
  have hH : treeH t ≤ 10 := htp.2.1
  have hr10 : r ≤ 10 := le_trans hrH hH
  set off := rowOff t r with hoff
  set rowA := 0xffe7f0 + 8 * tabOff t + 64 * r with hrowA
  set cur0 := (rowState t (r - 1)).1
  set cur7 := (rowState t (r - 1)).2
  set c5w := rowC5 off (r = 1)
  set c2w := rowC2 off (r = 1)
  set isFts : Word := BitVec.ofNat 64 t >>> 2
  set c1w : Word := if r = treeH t then (c2w * 48#64) >>> 1 else c2w * 48#64
  set sh : Word := c1w <<< ((BitVec.ofNat 64 r).toNat % 64)
  set c0w : Word := cur0 - sh
  set cur0' : Word := cur0 + sh
  obtain ⟨s3, kL, hkL, stL, p3', s3_26, s3_30, s3_reg, s3_mem⟩ :=
    row_load hcode hP t r ht hr1 hrH s hpc hsp ha7 hs9 hdata
  have s3_20 : s3.getReg .x20 = BitVec.ofNat 64 (treeH t) := (s3_reg .x20 (by decide)).trans hs4
  have s3_25 : s3.getReg .x25 = BitVec.ofNat 64 r := (s3_reg .x25 (by decide)).trans hs9
  -- Step 1: c1, c0, cur0' (`[33..39]`, `R + 132 -> R + 160`)
  have h5_ex : ∃ s5 k5 cyc5, k5 ≤ 16 ∧ cyc5 ≤ 24 ∧ PSteps img P s k5 cyc5 s5 ∧
      s5.pc = R + 168#64 ∧ s5.getReg .x5 = c1w ∧ s5.getReg .x10 = c0w ∧ s5.getReg .x23 = cur0' ∧
      s5.getReg .x26 = c5w ∧ s5.getReg .x30 = c2w ∧
      (∀ reg, reg ∉ [Reg.x5, .x10, .x23, .x26, .x30, .x31] → s5.getReg reg = s.getReg reg) ∧
      (∀ a, s5.getMem a = s.getMem a) := by
    have stR1 := symRun_psteps_reloc symR1 (by decide) (CodeAt.sub hcode 35 3 (by decide))
      (NibbleTail.hP_sub (k := 35) (m := 3) hP (by decide)) s3 p3' trivial
    set u1 := symR1.res.st.toState s3 (symR1.res.pc.eval s3 + (R + 140#64 - 0x1000#64)) with hu1
    have u1_5 : u1.getReg .x5 = c2w * 48#64 := by
      rw [hu1, SymState.toState_getReg]; simp only [symR1.res, RegFile.get, E.eval, BinOp.eval, s3_30] <;> rfl
    have r1p : ∀ reg, reg ≠ .x5 → u1.getReg reg = s3.getReg reg := fun reg hne =>
      SymState.regsPreserved (clob := [.x5]) (by decide : regFilePreserved [.x5] symR1.res.st.regs = true) s3 _ reg (by simpa using hne)
    have u1_pc : u1.pc = if r ≠ treeH t then R + 156#64 else R + 152#64 := by
      have raw : u1.pc = (if s3.getReg .x25 != s3.getReg .x20 then 4112#64 else 4108#64) + (R + 140#64 - 0x1000#64) := rfl
      rw [raw, s3_25, s3_20]
      by_cases hlast : r = treeH t
      · rw [hlast]; simp [NibbleTail.pc_reloc R 4108#64 140#64 152#64 (by decide)]
      · rw [bne_iff_ne.mpr (ofNat_ne hlast (by omega) (by omega))]
        simp [hlast, NibbleTail.pc_reloc R 4112#64 140#64 156#64 (by decide)]
    have hmid : ∃ u2 k2 cyc2, k2 ≤ 10 ∧ cyc2 ≤ 18 ∧ PSteps img P s k2 cyc2 u2 ∧
        u2.pc = R + 156#64 ∧ u2.getReg .x5 = c1w ∧
        (∀ reg, reg ≠ .x5 → u2.getReg reg = s3.getReg reg) ∧ (∀ a, u2.getMem a = s.getMem a) := by
      by_cases hlast : r = treeH t
      · have p1' : u1.pc = R + 152#64 := by rw [u1_pc, if_neg (by simp [hlast])]
        have stL' := symRun_psteps_reloc symLast (by decide) (CodeAt.sub hcode 38 1 (by decide))
          (NibbleTail.hP_sub (k := 38) (m := 1) hP (by decide)) u1 p1' trivial
        set u2 := symLast.res.st.toState u1 (symLast.res.pc.eval u1 + (R + 152#64 - 0x1000#64)) with hu2
        refine ⟨u2, _, _, by simp [symR1.res, symLast.res]; omega, by simp [symR1.res, symLast.res]; omega,
          (stL.trans stR1).trans stL',
          by change 4100#64 + (R + 152#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4100#64 152#64 156#64 (by decide),
          ?_, fun reg hne => (SymState.regsPreserved (clob := [.x5]) (by decide : regFilePreserved [.x5] symLast.res.st.regs = true) u1 _ reg (by simpa using hne)).trans (r1p reg hne), s3_mem⟩
        rw [hu2, SymState.toState_getReg]
        simp only [symLast.res, RegFile.get, E.eval, BinOp.eval, u1_5, c1w, if_pos hlast] <;> rfl
      · have p1' : u1.pc = R + 156#64 := by rw [u1_pc, if_pos hlast]
        refine ⟨u1, _, _, by simp [symR1.res]; omega, by simp [symR1.res]; omega,
          stL.trans stR1, p1', by rw [u1_5]; simp [c1w, hlast], r1p, s3_mem⟩
    obtain ⟨u2, k2, cyc2, hk2, hc2, st2, p2, u2_5, u2_ne, u2_mem⟩ := hmid
    have stC0 := symRun_psteps_reloc symC0Norm (by decide) (CodeAt.sub hcode 39 3 (by decide))
      (NibbleTail.hP_sub (k := 39) (m := 3) hP (by decide)) u2 p2 trivial
    set s5 := symC0Norm.res.st.toState u2 (symC0Norm.res.pc.eval u2 + (R + 156#64 - 0x1000#64)) with hs5
    have s5p : ∀ reg, reg ∉ [Reg.x10, .x23, .x31] → s5.getReg reg = u2.getReg reg :=
      SymState.regsPreserved (clob := [.x10, .x23, .x31]) (by decide) u2 _
    have u2_23 : u2.getReg .x23 = cur0 := (u2_ne .x23 (by decide)).trans ((s3_reg .x23 (by decide)).trans hs7)
    have u2_25 : u2.getReg .x25 = BitVec.ofNat 64 r := (u2_ne .x25 (by decide)).trans s3_25
    refine ⟨s5, _, _, by simp [symC0Norm.res]; omega, by simp [symC0Norm.res]; omega, st2.trans stC0,
      by change 4108#64 + (R + 156#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4108#64 156#64 168#64 (by decide),
      (s5p .x5 (by decide)).trans u2_5, ?_, ?_,
      (s5p .x26 (by decide)).trans ((u2_ne .x26 (by decide)).trans s3_26),
      (s5p .x30 (by decide)).trans ((u2_ne .x30 (by decide)).trans s3_30),
      fun reg hr => ?_, u2_mem⟩
    · rw [hs5, SymState.toState_getReg]
      simp only [symC0Norm.res, RegFile.get, E.eval, BinOp.eval, u2_23, u2_5, u2_25, c0w, sh]
    · rw [hs5, SymState.toState_getReg]
      simp only [symC0Norm.res, RegFile.get, E.eval, BinOp.eval, u2_23, u2_5, u2_25, cur0', sh]
    · have h5 : reg ≠ .x5 := fun e => hr (by simp [e])
      rw [s5p reg (nm hr (by decide)), u2_ne reg h5, s3_reg reg (nm hr (by decide))]
  obtain ⟨s5, k5, cyc5, hk5, hc5, st5, p5, r5_5, r5_10, r5_23, r5_26, r5_30, r5_reg, m5⟩ := h5_ex
  have r5_17 : s5.getReg .x17 = 1#64 := (r5_reg .x17 (by decide)).trans ha7
  have r5_24 : s5.getReg .x24 = cur7 := (r5_reg .x24 (by decide)).trans hs8
  have r5_25 : s5.getReg .x25 = BitVec.ofNat 64 r := (r5_reg .x25 (by decide)).trans hs9
  -- Step 2: R2 (`[40..47]`) + `r == 1` branch (`[48..50]`) -> `s6` at `R + 204`
  have stR2 := symRun_psteps_reloc symR2 (by decide) (CodeAt.sub hcode 42 8 (by decide))
    (NibbleTail.hP_sub (k := 42) (m := 8) hP (by decide)) s5 p5 trivial
  set s5b := symR2.res.st.toState s5 (symR2.res.pc.eval s5 + (R + 168#64 - 0x1000#64)) with hs5b
  set c3w : Word := (1#64 <<< ((c5w + 0xfffffffffffffffd#64).toNat % 64)) + 0xffffffffffffffff#64
  set dw : Word := 1#64 <<< ((c5w + BitVec.ofNat 64 r).toNat % 64)
  set c4w : Word := cur7 - dw
  set c7w : Word := if r = 1 then c4w else cur7
  set d_upd : Word := if r = 1 then dw else dw <<< 1
  have h6_ex : ∃ s6 k6 cyc6, k6 ≤ 26 ∧ cyc6 ≤ 36 ∧ PSteps img P s k6 cyc6 s6 ∧
      s6.pc = R + 212#64 ∧ s6.getReg .x11 = c3w ∧ s6.getReg .x12 = c4w ∧ s6.getReg .x13 = c7w ∧
      s6.getReg .x31 = d_upd ∧
      (∀ reg, reg ∉ [Reg.x11, .x12, .x13, .x31] → s6.getReg reg = s5.getReg reg) ∧
      (∀ a, s6.getMem a = s.getMem a) := by
    have s5bp : ∀ reg, reg ∉ [Reg.x11, .x12, .x13, .x31] → s5b.getReg reg = s5.getReg reg :=
      SymState.regsPreserved (clob := [.x11, .x12, .x13, .x31]) (by decide) s5 _
    have s5b_11 : s5b.getReg .x11 = c3w := by
      rw [hs5b, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_17, r5_26] <;> rfl
    have s5b_31 : s5b.getReg .x31 = dw := by
      rw [hs5b, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_17, r5_26, r5_25] <;> rfl
    have s5b_12 : s5b.getReg .x12 = c4w := by
      rw [hs5b, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_24, r5_17, r5_26, r5_25] <;> rfl
    have s5b_13 : s5b.getReg .x13 = cur7 := by
      rw [hs5b, SymState.toState_getReg]; simp only [symR2.res, RegFile.get, E.eval, BinOp.eval, r5_24]
    have s5b_pc : s5b.pc = if r = 1 then R + 200#64 else R + 208#64 := by
      have raw : s5b.pc = (if s5.getReg .x25 != s5.getReg .x17 then 4136#64 else 4128#64) + (R + 168#64 - 0x1000#64) := rfl
      rw [raw, r5_25, r5_17]
      by_cases hr1' : r = 1
      · rw [hr1']; simp [NibbleTail.pc_reloc R 4128#64 168#64 200#64 (by decide)]
      · rw [bne_iff_ne.mpr (ofNat_ne hr1' (by omega) (by decide))]
        simp [hr1', NibbleTail.pc_reloc R 4136#64 168#64 208#64 (by decide)]
    by_cases hr1' : r = 1
    · have p5b : s5b.pc = R + 200#64 := by rw [s5b_pc, if_pos hr1']
      have stEq := symRun_psteps_reloc symReq1 (by decide) (CodeAt.sub hcode 50 2 (by decide))
        (NibbleTail.hP_sub (k := 50) (m := 2) hP (by decide)) s5b p5b trivial
      set s6 := symReq1.res.st.toState s5b (symReq1.res.pc.eval s5b + (R + 200#64 - 0x1000#64)) with hs6
      have s6p : ∀ reg, reg ≠ .x13 → s6.getReg reg = s5b.getReg reg := fun reg hne =>
        SymState.regsPreserved (clob := [.x13]) (by decide) s5b _ reg (by simpa using hne)
      refine ⟨s6, _, _, by simp [symR2.res, symReq1.res]; omega, by simp [symR2.res, symReq1.res]; omega,
        (st5.trans stR2).trans stEq,
        by change 4108#64 + (R + 200#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4108#64 200#64 212#64 (by decide),
        (s6p .x11 (by decide)).trans s5b_11, (s6p .x12 (by decide)).trans s5b_12, ?_,
        by rw [s6p .x31 (by decide), s5b_31]; simp [d_upd, hr1'],
        fun reg hr => (s6p reg (fun e => hr (by simp [e]))).trans (s5bp reg hr), m5⟩
      rw [hs6, SymState.toState_getReg]; simp only [symReq1.res, RegFile.get, E.eval, BinOp.eval, s5b_12, c7w, hr1', ↓reduceIte]
    · have p5b : s5b.pc = R + 208#64 := by rw [s5b_pc, if_neg hr1']
      have stGt := symRun_psteps_reloc symRgt1 (by decide) (CodeAt.sub hcode 52 1 (by decide))
        (NibbleTail.hP_sub (k := 52) (m := 1) hP (by decide)) s5b p5b trivial
      set s6 := symRgt1.res.st.toState s5b (symRgt1.res.pc.eval s5b + (R + 208#64 - 0x1000#64)) with hs6
      have s6p : ∀ reg, reg ≠ .x31 → s6.getReg reg = s5b.getReg reg := fun reg hne =>
        SymState.regsPreserved (clob := [.x31]) (by decide) s5b _ reg (by simpa using hne)
      refine ⟨s6, _, _, by simp [symR2.res, symRgt1.res]; omega, by simp [symR2.res, symRgt1.res]; omega,
        (st5.trans stR2).trans stGt,
        by change 4100#64 + (R + 208#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4100#64 208#64 212#64 (by decide),
        (s6p .x11 (by decide)).trans s5b_11, (s6p .x12 (by decide)).trans s5b_12,
        by rw [s6p .x13 (by decide), s5b_13]; simp [c7w, hr1'], ?_,
        fun reg hr => (s6p reg (fun e => hr (by simp [e]))).trans (s5bp reg hr), m5⟩
      rw [hs6, SymState.toState_getReg]; simp only [symRgt1.res, RegFile.get, E.eval, BinOp.eval, s5b_31, d_upd, hr1', ↓reduceIte] <;> rfl
  obtain ⟨s6, k6, cyc6, hk6, hc6, st6, p6, r6_11, r6_12, r6_13, r6_31, r6_reg, m6⟩ := h6_ex
  have r6s : ∀ reg, reg ∉ [Reg.x5, .x10, .x11, .x12, .x13, .x23, .x26, .x30, .x31] → s6.getReg reg = s.getReg reg :=
    fun reg hr => (r6_reg reg (nm hr (by decide))).trans (r5_reg reg (nm hr (by decide)))
  have r6_20 : s6.getReg .x20 = BitVec.ofNat 64 (treeH t) := (r6s .x20 (by decide)).trans hs4
  have r6_21 : s6.getReg .x21 = isFts := (r6s .x21 (by decide)).trans hs5
  have r6_24 : s6.getReg .x24 = cur7 := (r6s .x24 (by decide)).trans hs8
  have r6_25 : s6.getReg .x25 = BitVec.ofNat 64 r := (r6s .x25 (by decide)).trans hs9
  have r6_8 : s6.getReg .x8 = BitVec.ofNat 64 t := (r6s .x8 (by decide)).trans hs0
  have r6_16 : s6.getReg .x16 = 0x10000#64 := (r6s .x16 (by decide)).trans ha6
  -- Step 3: R3 (`[51..55]`) + c6 (`[56..70]`) -> `s7` at `R + 284`
  have stR3 := symRun_psteps_reloc symR3 (by decide) (CodeAt.sub hcode 53 5 (by decide))
    (NibbleTail.hP_sub (k := 53) (m := 5) hP (by decide)) s6 p6 trivial
  set s6b := symR3.res.st.toState s6 (symR3.res.pc.eval s6 + (R + 212#64 - 0x1000#64)) with hs6b
  set cur7' : Word := cur7 + d_upd
  set ddw : Word := BitVec.ofNat 64 (treeH t) - BitVec.ofNat 64 r + 0xffffffffffffffff#64 - isFts - isFts
  set ew : Word := if ddw.slt 0#64 then ddw ^^^ 0xffffffffffffffff#64 else ddw
  set c6w : Word :=
    if ddw.slt 0#64 ∧ isFts ≠ 0#64 then (ew <<< 28) + 0x500#64
    else
      let base := ((ew <<< 28) + (isFts <<< 10)) + 0x200#64
      let withT := if isFts = 0#64 then base + (BitVec.ofNat 64 t <<< 12) else base
      withT - (0x10000#64 <<< ((BitVec.ofNat 64 r).toNat % 64))
  have s6bp : ∀ reg, reg ∉ [Reg.x14, .x24] → s6b.getReg reg = s6.getReg reg :=
    SymState.regsPreserved (clob := [.x14, .x24]) (by decide) s6 _
  have s6b_24 : s6b.getReg .x24 = cur7' := by
    rw [hs6b, SymState.toState_getReg]; simp only [symR3.res, RegFile.get, E.eval, BinOp.eval, r6_24, r6_31] <;> rfl
  have s6b_14 : s6b.getReg .x14 = ddw := by
    rw [hs6b, SymState.toState_getReg]; simp only [symR3.res, RegFile.get, E.eval, BinOp.eval, r6_20, r6_25, r6_21] <;> rfl
  have s6b_pc : s6b.pc = R + 232#64 := by
    change 4116#64 + (R + 212#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4116#64 212#64 232#64 (by decide)
  have stBr := symRun_psteps_reloc symC6Br (by decide) (CodeAt.sub hcode 58 1 (by decide))
    (NibbleTail.hP_sub (k := 58) (m := 1) hP (by decide)) s6b s6b_pc trivial
  set s6c := symC6Br.res.st.toState s6b (symC6Br.res.pc.eval s6b + (R + 232#64 - 0x1000#64)) with hs6c
  have s6cp : ∀ reg, s6c.getReg reg = s6b.getReg reg := fun reg =>
    SymState.regsPreserved (clob := []) (by decide) s6b _ reg (by simp)
  have s6c_pc : s6c.pc = if ddw.slt 0#64 then R + 236#64 else R + 256#64 := by
    have raw : s6c.pc = (if !BitVec.slt (s6b.getReg .x14) 0#64 then 4120#64 else 4100#64) + (R + 232#64 - 0x1000#64) := rfl
    rw [raw, s6b_14]
    by_cases hneg : ddw.slt 0#64 = true
    · simp [hneg, NibbleTail.pc_reloc R 4100#64 232#64 236#64 (by decide)]
    · simp [hneg, NibbleTail.pc_reloc R 4120#64 232#64 256#64 (by decide)]
  have h7_ex : ∃ s7 k7 cyc7, k7 ≤ 44 ∧ cyc7 ≤ 60 ∧ PSteps img P s k7 cyc7 s7 ∧
      s7.pc = R + 292#64 ∧ s7.getReg .x14 = c6w ∧ s7.getReg .x24 = cur7' ∧
      (∀ reg, reg ∉ [Reg.x14, .x24, .x31] → s7.getReg reg = s6.getReg reg) ∧
      (∀ a, s7.getMem a = s.getMem a) := by
    have finish_norm : ∀ (u0 : MachineState) (ku cu : Nat), ku ≤ 34 → cu ≤ 46 → PSteps img P s ku cu u0 →
        u0.pc = R + 256#64 → ¬ (ddw.slt 0#64 = true ∧ isFts ≠ 0#64) → u0.getReg .x14 = ew →
        (∀ reg, reg ≠ .x14 → u0.getReg reg = s6b.getReg reg) → (∀ a, u0.getMem a = s.getMem a) →
        ∃ s7 k7 cyc7, k7 ≤ 44 ∧ cyc7 ≤ 60 ∧ PSteps img P s k7 cyc7 s7 ∧ s7.pc = R + 292#64 ∧
          s7.getReg .x14 = c6w ∧ (∀ reg, reg ∉ [Reg.x14, .x31] → s7.getReg reg = s6b.getReg reg) ∧
          (∀ a, s7.getMem a = s.getMem a) := by
      intro u0 ku cu hku hcu stu0 pu0 hnot u14 ureg um
      have u21 : u0.getReg .x21 = isFts := (ureg .x21 (by decide)).trans ((s6bp .x21 (by decide)).trans r6_21)
      have u8 : u0.getReg .x8 = BitVec.ofNat 64 t := (ureg .x8 (by decide)).trans ((s6bp .x8 (by decide)).trans r6_8)
      have u16 : u0.getReg .x16 = 0x10000#64 := (ureg .x16 (by decide)).trans ((s6bp .x16 (by decide)).trans r6_16)
      have u25 : u0.getReg .x25 = BitVec.ofNat 64 r := (ureg .x25 (by decide)).trans ((s6bp .x25 (by decide)).trans r6_25)
      have stCom := symRun_psteps_reloc symC6Com (by decide) (CodeAt.sub hcode 64 5 (by decide))
        (NibbleTail.hP_sub (k := 64) (m := 5) hP (by decide)) u0 pu0 trivial
      set u1 := symC6Com.res.st.toState u0 (symC6Com.res.pc.eval u0 + (R + 256#64 - 0x1000#64)) with hu1
      have u1p : ∀ reg, reg ∉ [Reg.x14, .x31] → u1.getReg reg = u0.getReg reg :=
        SymState.regsPreserved (clob := [.x14, .x31]) (by decide) u0 _
      set baseW : Word := ((ew <<< 28) + (isFts <<< 10)) + 0x200#64
      have u1_14 : u1.getReg .x14 = baseW := by
        rw [hu1, SymState.toState_getReg]; simp only [symC6Com.res, RegFile.get, E.eval, BinOp.eval, u14, u21] <;> rfl
      have u1_pc : u1.pc = if isFts = 0#64 then R + 276#64 else R + 284#64 := by
        have raw : u1.pc = (if u0.getReg .x21 != 0#64 then 4124#64 else 4116#64) + (R + 256#64 - 0x1000#64) := rfl
        rw [raw, u21]
        by_cases h0 : isFts = 0#64
        · simp [h0, NibbleTail.pc_reloc R 4116#64 256#64 276#64 (by decide)]
        · rw [bne_iff_ne.mpr h0]; simp [h0, NibbleTail.pc_reloc R 4124#64 256#64 284#64 (by decide)]
      have finish_sub : ∀ (u2' : MachineState) (ku2 cu2 : Nat), ku2 ≤ 41 → cu2 ≤ 55 → PSteps img P s ku2 cu2 u2' →
          u2'.pc = R + 284#64 →
          u2'.getReg .x14 = (if isFts = 0#64 then baseW + (BitVec.ofNat 64 t <<< 12) else baseW) →
          (∀ reg, reg ∉ [Reg.x14, .x31] → u2'.getReg reg = u0.getReg reg) →
          (∀ a, u2'.getMem a = s.getMem a) →
          ∃ s7 k7 cyc7, k7 ≤ 44 ∧ cyc7 ≤ 60 ∧ PSteps img P s k7 cyc7 s7 ∧ s7.pc = R + 292#64 ∧
            s7.getReg .x14 = c6w ∧ (∀ reg, reg ∉ [Reg.x14, .x31] → s7.getReg reg = s6b.getReg reg) ∧
            (∀ a, s7.getMem a = s.getMem a) := by
        intro u2' ku2 cu2 hku2 hcu2 stu2 pu2 w14 wreg wm
        have stSub := symRun_psteps_reloc symC6Sub (by decide) (CodeAt.sub hcode 71 2 (by decide))
          (NibbleTail.hP_sub (k := 71) (m := 2) hP (by decide)) u2' pu2 trivial
        set s7 := symC6Sub.res.st.toState u2' (symC6Sub.res.pc.eval u2' + (R + 284#64 - 0x1000#64)) with hs7'
        have s7p : ∀ reg, reg ∉ [Reg.x14, .x31] → s7.getReg reg = u2'.getReg reg :=
          SymState.regsPreserved (clob := [.x14, .x31]) (by decide) u2' _
        refine ⟨s7, _, _, by simp [symC6Sub.res]; omega, by simp [symC6Sub.res]; omega, stu2.trans stSub,
          by change 4104#64 + (R + 284#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4104#64 284#64 292#64 (by decide),
          ?_, fun reg hr => ((s7p reg hr).trans (wreg reg hr)).trans (ureg reg (fun e => hr (by simp [e]))), wm⟩
        rw [hs7', SymState.toState_getReg]
        simp only [symC6Sub.res, RegFile.get, E.eval, BinOp.eval, w14, wreg .x16 (by decide), u16, wreg .x25 (by decide), u25,
          c6w, if_neg hnot] <;> rfl
      by_cases hfts0 : isFts = 0#64
      · have pu1 : u1.pc = R + 276#64 := by rw [u1_pc, if_pos hfts0]
        have stT := symRun_psteps_reloc symC6T (by decide) (CodeAt.sub hcode 69 2 (by decide))
          (NibbleTail.hP_sub (k := 69) (m := 2) hP (by decide)) u1 pu1 trivial
        set u2' := symC6T.res.st.toState u1 (symC6T.res.pc.eval u1 + (R + 276#64 - 0x1000#64)) with hu2'
        refine finish_sub u2' _ _ (by simp [symC6Com.res, symC6T.res]; omega) (by simp [symC6Com.res, symC6T.res]; omega)
          ((stu0.trans stCom).trans stT)
          (by change 4104#64 + (R + 276#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4104#64 276#64 284#64 (by decide))
          ?_ (fun reg hr => (SymState.regsPreserved (clob := [.x14, .x31]) (by decide) u1 _ reg hr).trans (u1p reg hr)) um
        rw [hu2', SymState.toState_getReg]
        simp only [symC6T.res, RegFile.get, E.eval, BinOp.eval, u1_14, u1p .x8 (by decide), u8, if_pos hfts0] <;> rfl
      · exact finish_sub u1 _ _ (by simp [symC6Com.res]; omega) (by simp [symC6Com.res]; omega)
          (stu0.trans stCom) (by rw [u1_pc, if_neg hfts0]) (by rw [u1_14, if_neg hfts0]) u1p um
    have fin : ∀ s7 k7 cyc7, k7 ≤ 44 → cyc7 ≤ 60 → PSteps img P s k7 cyc7 s7 → s7.pc = R + 292#64 →
        s7.getReg .x14 = c6w → (∀ reg, reg ∉ [Reg.x14, .x31] → s7.getReg reg = s6b.getReg reg) →
        (∀ a, s7.getMem a = s.getMem a) →
        ∃ s7 k7 cyc7, k7 ≤ 44 ∧ cyc7 ≤ 60 ∧ PSteps img P s k7 cyc7 s7 ∧
          s7.pc = R + 292#64 ∧ s7.getReg .x14 = c6w ∧ s7.getReg .x24 = cur7' ∧
          (∀ reg, reg ∉ [Reg.x14, .x24, .x31] → s7.getReg reg = s6.getReg reg) ∧
          (∀ a, s7.getMem a = s.getMem a) := by
      intro s7 k7 cyc7 hk7 hc7 st7 p7 r7_14 r7_reg m7
      exact ⟨s7, k7, cyc7, hk7, hc7, st7, p7, r7_14, (r7_reg .x24 (by decide)).trans s6b_24,
        fun reg hr => (r7_reg reg (nm hr (by decide))).trans (s6bp reg (nm hr (by decide))), m7⟩
    by_cases hneg : ddw.slt 0#64 = true
    · have p6c : s6c.pc = R + 236#64 := by rw [s6c_pc, if_pos hneg]
      have stNeg := symRun_psteps_reloc symC6Neg (by decide) (CodeAt.sub hcode 59 2 (by decide))
        (NibbleTail.hP_sub (k := 59) (m := 2) hP (by decide)) s6c p6c trivial
      set s6d := symC6Neg.res.st.toState s6c (symC6Neg.res.pc.eval s6c + (R + 236#64 - 0x1000#64)) with hs6d
      have s6dp : ∀ reg, reg ≠ .x14 → s6d.getReg reg = s6b.getReg reg := fun reg hne =>
        (SymState.regsPreserved (clob := [.x14]) (by decide) s6c _ reg (by simpa using hne)).trans (s6cp reg)
      have s6d_14 : s6d.getReg .x14 = ew := by
        rw [hs6d, SymState.toState_getReg]
        simp only [symC6Neg.res, RegFile.get, E.eval, BinOp.eval, s6cp .x14, s6b_14, ew, if_pos hneg] <;> rfl
      have r21' : s6c.getReg .x21 = isFts := (s6cp .x21).trans ((s6bp .x21 (by decide)).trans r6_21)
      have s6d_pc : s6d.pc = if isFts = 0#64 then R + 256#64 else R + 244#64 := by
        have raw : s6d.pc = (if s6c.getReg .x21 == 0#64 then 4116#64 else 4104#64) + (R + 236#64 - 0x1000#64) := rfl
        rw [raw, r21']
        by_cases h0 : isFts = 0#64
        · simp [h0, NibbleTail.pc_reloc R 4116#64 236#64 256#64 (by decide)]
        · rw [beq_false_of_ne h0]; simp [h0, NibbleTail.pc_reloc R 4104#64 236#64 244#64 (by decide)]
      by_cases hfts0 : isFts = 0#64
      · obtain ⟨s7, k7, cyc7, hk7, hc7, st7', p7, r7_14, r7_reg, m7⟩ := finish_norm s6d _ _
          (by simp [symR3.res, symC6Br.res, symC6Neg.res]; omega) (by simp [symR3.res, symC6Br.res, symC6Neg.res]; omega)
          (((st6.trans stR3).trans stBr).trans stNeg) (by rw [s6d_pc, if_pos hfts0]) (by simp [hfts0]) s6d_14 s6dp m6
        exact fin s7 k7 cyc7 hk7 hc7 st7' p7 r7_14 r7_reg m7
      · have p6d : s6d.pc = R + 244#64 := by rw [s6d_pc, if_neg hfts0]
        have stF := symRun_psteps_reloc symC6F (by decide) (CodeAt.sub hcode 61 3 (by decide))
          (NibbleTail.hP_sub (k := 61) (m := 3) hP (by decide)) s6d p6d trivial
        set s7 := symC6F.res.st.toState s6d (symC6F.res.pc.eval s6d + (R + 244#64 - 0x1000#64)) with hs7
        have s7p : ∀ reg, reg ≠ .x14 → s7.getReg reg = s6d.getReg reg := fun reg hne =>
          SymState.regsPreserved (clob := [.x14]) (by decide) s6d _ reg (by simpa using hne)
        refine fin s7 _ _ (by simp [symR3.res, symC6Br.res, symC6Neg.res, symC6F.res]; omega)
          (by simp [symR3.res, symC6Br.res, symC6Neg.res, symC6F.res]; omega)
          ((((st6.trans stR3).trans stBr).trans stNeg).trans stF)
          (by change 4144#64 + (R + 244#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4144#64 244#64 292#64 (by decide))
          ?_ (fun reg hr => (s7p reg (fun e => hr (by simp [e]))).trans (s6dp reg (fun e => hr (by simp [e])))) m6
        rw [hs7, SymState.toState_getReg]
        simp only [symC6F.res, RegFile.get, E.eval, BinOp.eval, s6d_14, c6w, if_pos (And.intro hneg hfts0)] <;> rfl
    · have p6c : s6c.pc = R + 256#64 := by rw [s6c_pc, if_neg hneg]
      obtain ⟨s7, k7, cyc7, hk7, hc7, st7', p7, r7_14, r7_reg, m7⟩ := finish_norm s6c _ _
        (by simp [symR3.res, symC6Br.res]; omega) (by simp [symR3.res, symC6Br.res]; omega)
        ((st6.trans stR3).trans stBr) p6c (by simp [hneg]) (by rw [s6cp .x14, s6b_14]; simp [ew, hneg])
        (fun reg _ => s6cp reg) m6
      exact fin s7 k7 cyc7 hk7 hc7 st7' p7 r7_14 r7_reg m7
  obtain ⟨s7, k7, cyc7, hk7, hc7, st7, p7, r7_14, r7_24, r7_reg, m7⟩ := h7_ex
  have r7s : ∀ reg, reg ∉ [Reg.x5, .x10, .x11, .x12, .x13, .x14, .x23, .x24, .x26, .x30, .x31] →
      s7.getReg reg = s.getReg reg :=
    fun reg hr => (r7_reg reg (nm hr (by decide))).trans (r6s reg (nm hr (by decide)))
  have r7_6 : s7.getReg .x13 = c7w := (r7_reg .x13 (by decide)).trans r6_13
  have r7_11 : s7.getReg .x11 = c3w := (r7_reg .x11 (by decide)).trans r6_11
  have r7_12 : s7.getReg .x12 = c4w := (r7_reg .x12 (by decide)).trans r6_12
  have r7_5 : s7.getReg .x5 = c1w := (r7_reg .x5 (by decide)).trans ((r6_reg .x5 (by decide)).trans r5_5)
  have r7_10 : s7.getReg .x10 = c0w := (r7_reg .x10 (by decide)).trans ((r6_reg .x10 (by decide)).trans r5_10)
  have r7_23 : s7.getReg .x23 = cur0' := (r7_reg .x23 (by decide)).trans ((r6_reg .x23 (by decide)).trans r5_23)
  have r7_26 : s7.getReg .x26 = c5w := (r7_reg .x26 (by decide)).trans ((r6_reg .x26 (by decide)).trans r5_26)
  have r7_30 : s7.getReg .x30 = c2w := (r7_reg .x30 (by decide)).trans ((r6_reg .x30 (by decide)).trans r5_30)
  have r7_7 : s7.getReg .x7 = BitVec.ofNat 64 rowA := (r7s .x7 (by decide)).trans ht2
  have r7_2 : s7.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + off) := (r7s .x2 (by decide)).trans hsp
  have r7_20 : s7.getReg .x20 = BitVec.ofNat 64 (treeH t) := (r7s .x20 (by decide)).trans hs4
  have r7_25 : s7.getReg .x25 = BitVec.ofNat 64 r := (r7s .x25 (by decide)).trans hs9
  -- Step 4: Store row & loop branch (`[71..82]`)
  have hobS : symStore.res.obligsSafe s7 := by
    simp only [Result.obligsSafe, symStore.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, r7_7, BitVec.add_zero, bv_ofNat_add]
    repeat' constructor
    all_goals first | exact safeAccessValid_of_accessValid (addr_accessValid _ (by omega) (by omega)) (NibbleTail.safeRange_hi_1 (by unfold VM_HI; omega) (by omega)) | trivial
  have stS := symRun_psteps_reloc symStore (by decide) (CodeAt.sub hcode 73 12 (by decide))
    (NibbleTail.hP_sub (k := 73) (m := 12) hP (by decide)) s7 p7 hobS
  set u := symStore.res.st.toState s7 (symStore.res.pc.eval s7 + (R + 292#64 - 0x1000#64)) with hu
  have up : ∀ reg, reg ∉ [Reg.x2, .x7, .x25] → u.getReg reg = s7.getReg reg :=
    SymState.regsPreserved (clob := [.x2, .x7, .x25]) (by decide) s7 _
  have hgen : rowWords t r = (genRow t (treeH t) r cur0 cur7 off).1 := rfl
  have hrw : (genRow t (treeH t) r cur0 cur7 off).1 = [c0w, c1w, c2w, c3w, c4w, c5w, c6w, c7w] := rfl
  have hcur : (rowState t r).1 = cur0' ∧ (rowState t r).2 = cur7' := by
    cases r with
    | zero => omega
    | succ r' => exact ⟨rfl, rfl⟩
  refine ⟨u, _, _, by simp [symStore.res]; omega, by simp [symStore.res]; omega, st7.trans stS, ?_,
    ?_, (up .x6 (by decide)).trans ((r7s .x6 (by decide)).trans ht1), ?_,
    (up .x8 (by decide)).trans ((r7s .x8 (by decide)).trans hs0),
    (up .x16 (by decide)).trans ((r7s .x16 (by decide)).trans ha6),
    (up .x17 (by decide)).trans ((r7s .x17 (by decide)).trans ha7),
    (up .x19 (by decide)).trans ((r7s .x19 (by decide)).trans hs3),
    (up .x20 (by decide)).trans r7_20,
    (up .x21 (by decide)).trans ((r7s .x21 (by decide)).trans hs5),
    by rw [up .x23 (by decide), r7_23, hcur.1], by rw [up .x24 (by decide), r7_24, hcur.2], ?_,
    (up .x27 (by decide)).trans ((r7s .x27 (by decide)).trans hs11), ?_, ?_⟩
  · have raw : u.pc = (if !BitVec.slt (s7.getReg .x20) (s7.getReg .x25 + 1#64) then 3904#64 else 4144#64) + (R + 292#64 - 0x1000#64) := rfl
    rw [raw, r7_20, r7_25, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, slt_small (treeH t) (by omega) (r + 1) (by omega)]
    by_cases hlt : r < treeH t
    · simp [hlt, show ¬treeH t < r + 1 by omega, NibbleTail.pc_reloc R 3904#64 292#64 100#64 (by decide)]
    · simp [hlt, show treeH t < r + 1 by omega, NibbleTail.pc_reloc R 4144#64 292#64 340#64 (by decide)]
  · change s7.getReg .x2 + 2#64 = _; rw [r7_2, bv_ofNat_add]; rw [hoff]; exact congrArg (BitVec.ofNat 64) (by unfold rowOff; omega)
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
    rw [hgen, hrw]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
        r7_10, r7_5, r7_30, r7_11, r7_12, r7_26, r7_14, r7_6] <;> simp
  · intro a ha
    rw [hu, SymState.toState_getMem]
    simp only [symStore.res, memEval, Addr.eval, E.eval, r7_7, BitVec.add_zero, bv_ofNat_add]
    have hne : ∀ d < 64, a ≠ BitVec.ofNat 64 (rowA + d) := fun d hd heq => by
      rw [heq, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [if_neg (hne 56 (by decide)), if_neg (hne 48 (by decide)), if_neg (hne 40 (by decide)), if_neg (hne 32 (by decide)),
      if_neg (hne 24 (by decide)), if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
    exact m7 a


private theorem row_loop {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 112, P (R + BitVec.ofNat 64 (4 * i)))
    (t : Nat) (ht : t < 7) :
    ∀ n r (s : MachineState), r + n = treeH t → 1 ≤ r → s.pc = R + 100#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + rowOff t r) →
      s.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t) →
      s.getReg .x7 = BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 64 * r) →
      s.getReg .x8 = BitVec.ofNat 64 t →
      s.getReg .x16 = 0x10000#64 → s.getReg .x17 = 1#64 → s.getReg .x19 = treeR t →
      s.getReg .x20 = BitVec.ofNat 64 (treeH t) → s.getReg .x21 = BitVec.ofNat 64 t >>> 2 →
      s.getReg .x23 = (rowState t (r - 1)).1 → s.getReg .x24 = (rowState t (r - 1)).2 →
      s.getReg .x25 = BitVec.ofNat 64 r → s.getReg .x27 = 0xffe7f0#64 →
      LebAt s →
      (∀ r' < r - 1, ∀ j < 8,
        s.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0) →
      ∃ u k cyc, k ≤ 60 * (n + 1) ∧ cyc ≤ 76 * (n + 1) ∧ PSteps img P s k cyc u ∧
        u.pc = R + 340#64 ∧
        u.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + (treeOff t + 2 * treeH t)) ∧
        u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t) ∧
        u.getReg .x8 = BitVec.ofNat 64 t ∧
        u.getReg .x16 = 0x10000#64 ∧ u.getReg .x17 = 1#64 ∧ u.getReg .x27 = 0xffe7f0#64 ∧
        (∀ r' < treeH t, ∀ j < 8,
          u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0) ∧
        (∀ a : Word, a.toNat < 0xffe7f0 + 8 * tabOff t + 64 * r ∨ 0xffe7f0 + 8 * tabOff t + 64 * (treeH t + 1) ≤ a.toNat →
          u.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro r s hrn hr1 hpc hsp ht1 ht2 hs0 ha6 ha7 hs3 hs4 hs5 hs7 hs8 hs9 hs11 hdata hprev
    have hrH : r = treeH t := by omega
    have htp := treeParam_ok t ht
    have hbd := tab_bound t ht
    obtain ⟨u, k, cyc, hk, hcyc, hst, upc, u2, u6, _, u8, u16, u17, _, _, _, _, _, _, u27, uw, um⟩ :=
      row_step hcode hP t r ht hr1 (by omega) s hpc hsp ht1 ht2 hs0 ha6 ha7 hs3 hs4 hs5 hs7 hs8 hs9 hs11 hdata
    refine ⟨u, k, cyc, by omega, by omega, hst, by rw [upc, if_neg (by omega)],
      by rw [u2]; exact congrArg (BitVec.ofNat 64) (by unfold rowOff; omega),
      u6, u8, u16, u17, u27, fun r' hr' j hj => ?_, fun a ha => um a (by omega)⟩
    by_cases heq : r' + 1 = r
    · rw [heq]; exact uw j hj
    · rw [um _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
      exact hprev r' (by omega) j hj
  | succ n ih =>
    intro r s hrn hr1 hpc hsp ht1 ht2 hs0 ha6 ha7 hs3 hs4 hs5 hs7 hs8 hs9 hs11 hdata hprev
    have htp := treeParam_ok t ht
    have hbd := tab_bound t ht
    obtain ⟨s1, k1, c1, hk1, hc1, st1, p1, r1_2, r1_6, r1_7, r1_8, r1_16, r1_17, r1_19, r1_20, r1_21, r1_23, r1_24, r1_25, r1_27, w1, m1⟩ :=
      row_step hcode hP t r ht hr1 (by omega) s hpc hsp ht1 ht2 hs0 ha6 ha7 hs3 hs4 hs5 hs7 hs8 hs9 hs11 hdata
    have hdata1 : LebAt s1 := hdata.of_getMem_eq fun a ha => m1 a (.inr (by omega))
    have hprev1 : ∀ r' < r, ∀ j < 8,
        s1.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 64 * (r' + 1) + 8 * j)) = (rowWords t (r' + 1)).getD j 0 := by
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
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 112, P (R + BitVec.ofNat 64 (4 * i)))
    (t : Nat) (ht : t < 7) (s : MachineState) (hpc : s.pc = R + 16#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + treeOff t))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 t)
    (ha6 : s.getReg .x16 = 0x10000#64) (ha7 : s.getReg .x17 = 1#64) (hs11 : s.getReg .x27 = 0xffe7f0#64)
    (hdata : LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 + 8 * tabOff t ≤ a.toNat → a.toNat < 0xffe7f0 + 8 * (tabOff t + tabCnt t) →
      s.getMem a = 0#64) :
    ∃ u k cyc, k ≤ 25 + 60 * treeH t ∧ cyc ≤ 40 + 76 * treeH t ∧ PSteps img P s k cyc u ∧
      u.pc = (if t + 1 < 7 then R + 16#64 else R + 356#64) ∧
      u.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + treeOff (t + 1)) ∧
      u.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t) ∧
      u.getReg .x8 = BitVec.ofNat 64 (t + 1) ∧
      u.getReg .x16 = 0x10000#64 ∧ u.getReg .x17 = 1#64 ∧ u.getReg .x27 = 0xffe7f0#64 ∧
      (∀ i < tabCnt t, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * (tabOff t + i))) = msWordRaw (tabOff t + i)) ∧
      (∀ a : Word, a.toNat < 0xffe7f0 + 8 * tabOff t ∨ 0xffe7f0 + 8 * (tabOff t + tabCnt t) ≤ a.toNat →
        u.getMem a = s.getMem a) := by
  have htp := treeParam_ok t ht
  obtain ⟨hH1, hH10, hoffS, hoffB, hcnt, hrowsC, hcnt8, hHR, hOF⟩ := htp
  have hbd := tab_bound t ht
  have hoff_le : treeOff t + 4 ≤ 144 := by omega
  set off := treeOff t with hoff
  have hal : (0xfffd60 + off) % 2 = 0 := by have := treeOff_even t ht; omega
  obtain ⟨s1, st1, p1, r1_20, r1_ne, m1⟩ := lbu_step (img := img) (P := P) (rd := .x20) (rs1 := .x2) (off := 2#12) (A := 0xfffd60 + (off + 2))
    (by decide) (by rw [hpc]; exact hP 4 (by decide)) (by unfold VM_HI; omega)
    (by rw [CodeAt.fetch_at hcode 4 0x00214a03#32 rfl s hpc]; rfl)
    (by rw [hsp, show signExtend12 2#12 = 2#64 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)) (by omega)
  have p1' : s1.pc = R + 20#64 := p1.trans (by rw [hpc]; exact NibbleTail.pc_add_const R 16#64 4#64 20#64 (by decide))
  have r1_20' : s1.getReg .x20 = (msParams.getD (off + 2) 0#8).zeroExtend 64 := by
    rw [r1_20, hdata (off + 2) (by omega), sgData_ms (by omega)]
  obtain ⟨s2, st2, p2, r2_18, r2_ne, m2⟩ := lhu_step (img := img) (P := P) (rd := .x18) (rs1 := .x2) (off := 0#12) (A := 0xfffd60 + off)
    (by decide) (by rw [p1']; exact hP 5 (by decide)) (by unfold VM_HI; omega)
    (by rw [CodeAt.fetch_at hcode 5 0x00015903#32 rfl s1 p1']; rfl)
    (by rw [r1_ne .x2 (by decide), hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero])
    hal (by omega)
  have p2' : s2.pc = R + 24#64 := p2.trans (by rw [p1']; exact NibbleTail.pc_add_const R 20#64 4#64 24#64 (by decide))
  have r2_18' : s2.getReg .x18 = rowPair off := by
    rw [r2_18, getByte_of_memEq m1, getByte_of_memEq m1,
      show 0xfffd60 + off + 1 = 0xfffd60 + (off + 1) by omega,
      hdata off (by omega), hdata (off + 1) (by omega), sgData_ms (by omega), sgData_ms (by omega), rowPair]
  obtain ⟨s3, st3, p3, r3_6, r3_ne, m3⟩ := lbu_step (img := img) (P := P) (rd := .x6) (rs1 := .x2) (off := 3#12) (A := 0xfffd60 + (off + 3))
    (by decide) (by rw [p2']; exact hP 6 (by decide)) (by unfold VM_HI; omega)
    (by rw [CodeAt.fetch_at hcode 6 0x00314303#32 rfl s2 p2']; rfl)
    (by rw [r2_ne .x2 (by decide), r1_ne .x2 (by decide), hsp, show signExtend12 3#12 = 3#64 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)) (by omega)
  have p3' : s3.pc = R + 28#64 := p3.trans (by rw [p2']; exact NibbleTail.pc_add_const R 24#64 4#64 28#64 (by decide))
  have r3_6' : s3.getReg .x6 = (msParams.getD (off + 3) 0#8).zeroExtend 64 := by
    rw [r3_6, getByte_of_memEq m2, getByte_of_memEq m1, hdata (off + 3) (by omega), sgData_ms (by omega)]
  have s3_mem : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [m3, m2, m1]
  have s3_reg : ∀ reg, reg ∉ [Reg.x6, .x18, .x20] → s3.getReg reg = s.getReg reg := fun reg hr => by
    rw [r3_ne reg (fun h => hr (by rw [h]; simp)), r2_ne reg (fun h => hr (by rw [h]; simp)), r1_ne reg (fun h => hr (by rw [h]; simp))]
  have s3_18 : s3.getReg .x18 = rowPair off := by rw [r3_ne .x18 (by decide), r2_18']
  have s3_20 : s3.getReg .x20 = (msParams.getD (off + 2) 0#8).zeroExtend 64 := by
    rw [r3_ne .x20 (by decide), r2_ne .x20 (by decide), r1_20']
  -- `x6 := (byte <<< 6) + x27`, the base of table `t`
  have stA := symRun_psteps_reloc symHdrA (by decide) (CodeAt.sub hcode 7 2 (by decide))
    (NibbleTail.hP_sub (k := 7) (m := 2) hP (by decide)) s3 p3' trivial
  set sh := symHdrA.res.st.toState s3 (symHdrA.res.pc.eval s3 + (R + 28#64 - 0x1000#64)) with hsh
  have ph' : sh.pc = R + 36#64 := by
    change 4104#64 + (R + 28#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4104#64 28#64 36#64 (by decide)
  have sh3 : ∀ reg, reg ≠ .x6 → sh.getReg reg = s3.getReg reg := fun reg hne =>
    SymState.regsPreserved (clob := [.x6]) (by decide) s3 _ reg (by simpa using hne)
  have sh_6 : sh.getReg .x6 = BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t) := by
    rw [hsh, SymState.toState_getReg]
    simp only [symHdrA.res, RegFile.get, E.eval, BinOp.eval, r3_6', s3_reg .x27 (by decide), hs11]
    exact hOF
  have sh_mem : ∀ a, sh.getMem a = s.getMem a := s3_mem
  have sh_reg : ∀ reg, reg ∉ [Reg.x6, .x18, .x20] → sh.getReg reg = s.getReg reg := fun reg hr =>
    (sh3 reg (fun e => hr (by simp [e]))).trans (s3_reg reg hr)
  have sh_18 : sh.getReg .x18 = rowPair off := (sh3 .x18 (by decide)).trans s3_18
  have sh_20 : sh.getReg .x20 = (msParams.getD (off + 2) 0#8).zeroExtend 64 := (sh3 .x20 (by decide)).trans s3_20
  have hobH : symHdr.res.obligsSafe sh := by
    simp only [Result.obligsSafe, symHdr.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      sh_6, BitVec.add_zero, bv_ofNat_add]
    repeat' constructor
    all_goals first | exact safeAccessValid_of_accessValid (addr_accessValid _ (by omega) (by omega)) (NibbleTail.safeRange_hi_1 (by unfold VM_HI; omega) (by omega)) | trivial
  have stH := symRun_psteps_reloc symHdr (by decide) (CodeAt.sub hcode 9 16 (by decide))
    (NibbleTail.hP_sub (k := 9) (m := 16) hP (by decide)) sh ph' hobH
  set s4 := symHdr.res.st.toState sh (symHdr.res.pc.eval sh + (R + 36#64 - 0x1000#64)) with hs4_def
  have s4p : ∀ reg, reg ∉ [Reg.x7, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x31] → s4.getReg reg = sh.getReg reg :=
    SymState.regsPreserved (clob := [.x7, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x31]) (by decide) sh _
  have s4_pc : s4.pc = R + 100#64 := by
    change 4160#64 + (R + 36#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4160#64 36#64 100#64 (by decide)
  have s4_19 : s4.getReg .x19 = treeR t := by
    rw [hs4_def, SymState.toState_getReg]
    simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_20, treeR, off] <;> rfl
  have s4_20 : s4.getReg .x20 = BitVec.ofNat 64 (treeH t) := by
    rw [hs4_def, SymState.toState_getReg]
    simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_20]
    exact hHR
  have s4_hdr : ∀ j < 4, s4.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 8 * j)) = (hdrWords t).getD j 0 := by
    intro j hj
    rw [hs4_def, SymState.toState_getMem]
    have h24 : (BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 8 * j) = BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 24)) ↔ 8 * j = 24 := eq_ofNat_add_iff (by omega) (by omega)
    have h16 : (BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 8 * j) = BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 16)) ↔ 8 * j = 16 := eq_ofNat_add_iff (by omega) (by omega)
    have h8  : (BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 8 * j) = BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 8))  ↔ 8 * j = 8  := eq_ofNat_add_iff (by omega) (by omega)
    have h0  : (BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + 8 * j) = BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t))      ↔ 8 * j = 0  := eq_ofNat_add_zero_iff (by omega)
    simp only [symHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
      sh_6, BitVec.add_zero, bv_ofNat_add, h24, h16, h8, h0]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    · simp only [hdrWords, treeR, off, List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte,
        sh_18, sh_20, sh_reg .x8 (by decide), hs0]; try rfl
  have s4_out : ∀ a : Word, a.toNat < 0xffe7f0 + 8 * tabOff t ∨ 0xffe7f0 + 8 * tabOff t + 32 ≤ a.toNat →
      s4.getMem a = s.getMem a := by
    intro a ha
    rw [hs4_def, SymState.toState_getMem]
    simp only [symHdr.res, memEval, Addr.eval, E.eval, sh_6, BitVec.add_zero, bv_ofNat_add]
    have hne : ∀ d < 32, a ≠ BitVec.ofNat 64 (0xffe7f0 + 8 * tabOff t + d) := fun d hd heq => by
      rw [heq, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    rw [if_neg (hne 24 (by decide)), if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)),
      if_neg (by simpa using hne 0 (by decide))]
    exact sh_mem a
  obtain ⟨s5, kR, cR, hkR, hcR, stR, p5, r5_2, r5_6, r5_8, r5_16, r5_17, r5_27, wR, mR⟩ :=
    row_loop hcode hP t ht (treeH t - 1) 1 s4 (by omega) le_rfl s4_pc
      (by rw [s4p .x2 (by decide), sh_reg .x2 (by decide), hsp]; exact congrArg (BitVec.ofNat 64) (by simp [rowOff, hoff]))
      ((s4p .x6 (by decide)).trans sh_6)
      (by rw [hs4_def, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_6, bv_ofNat_add])
      ((s4p .x8 (by decide)).trans ((sh_reg .x8 (by decide)).trans hs0))
      ((s4p .x16 (by decide)).trans ((sh_reg .x16 (by decide)).trans ha6))
      ((s4p .x17 (by decide)).trans ((sh_reg .x17 (by decide)).trans ha7))
      s4_19 s4_20
      (by rw [hs4_def, SymState.toState_getReg]
          simp only [symHdr.res, RegFile.get, E.eval, BinOp.eval, sh_reg .x8 (by decide), hs0] <;> rfl)
      rfl rfl rfl ((s4p .x27 (by decide)).trans ((sh_reg .x27 (by decide)).trans hs11))
      (hdata.of_getMem_eq fun a ha => s4_out a (.inr (by omega)))
      (fun r' hr' => absurd hr' (Nat.not_lt_zero r'))
  have stN := symRun_psteps_reloc symNextTr (by decide) (CodeAt.sub hcode 85 4 (by decide))
    (NibbleTail.hP_sub (k := 85) (m := 4) hP (by decide)) s5 p5 trivial
  set u := symNextTr.res.st.toState s5 (symNextTr.res.pc.eval s5 + (R + 340#64 - 0x1000#64)) with hu
  have up : ∀ reg, reg ∉ [Reg.x2, .x8, .x31] → u.getReg reg = s5.getReg reg :=
    SymState.regsPreserved (clob := [.x2, .x8, .x31]) (by decide) s5 _
  refine ⟨u, _, _, by simp [symHdrA.res, symHdr.res, symNextTr.res]; omega, by simp [symHdrA.res, symHdr.res, symNextTr.res]; omega,
    (((((st1.trans st2).trans st3).trans stA).trans stH).trans stR).trans stN, ?_,
    ?_, (up .x6 (by decide)).trans r5_6, ?_,
    (up .x16 (by decide)).trans r5_16, (up .x17 (by decide)).trans r5_17, (up .x27 (by decide)).trans r5_27, ?_, ?_⟩
  · have raw : u.pc = (if (s5.getReg .x8 + 1#64).slt 7#64 then 3772#64 else 4112#64) + (R + 340#64 - 0x1000#64) := rfl
    rw [raw, r5_8, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, slt_small (t + 1) (by omega) 7 (by decide)]
    by_cases hc : t + 1 < 7
    · simp [hc, NibbleTail.pc_reloc R 3772#64 340#64 16#64 (by decide)]
    · simp [hc, NibbleTail.pc_reloc R 4112#64 340#64 356#64 (by decide)]
  · change s5.getReg .x2 + 4#64 = _; rw [r5_2, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  · change s5.getReg .x8 + 1#64 = _; rw [r5_8, bv_ofNat_add]
  · intro i hi
    change s5.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * (tabOff t + i))) = msWordRaw (tabOff t + i)
    rw [show 0xffe7f0 + 8 * (tabOff t + i) = 0xffe7f0 + 8 * tabOff t + 8 * i by omega]
    by_cases h4 : i < 4
    · rw [mR _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), s4_hdr i h4]
      exact hdrWords_eq t ht i h4
    · by_cases h8 : i < 8
      · rw [mR _ (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
          s4_out _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
          hzero _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have := (hdrZero_eq t ht (i - 4) (by omega)).symm
        rwa [show tabOff t + 4 + (i - 4) = tabOff t + i by omega] at this
      · have hij : 0xffe7f0 + 8 * tabOff t + 8 * i =
            0xffe7f0 + 8 * tabOff t + 64 * ((i - 8) / 8 + 1) + 8 * ((i - 8) % 8) := by omega
        have hi2 : tabOff t + i = tabOff t + 8 * ((i - 8) / 8 + 1) + (i - 8) % 8 := by omega
        have hreq := rowWords_eq t ht ((i - 8) / 8) (by omega) ((i - 8) % 8) (by omega) (by omega)
        rw [hij, hi2, ← hreq]
        by_cases hrH : (i - 8) / 8 < treeH t
        · rw [if_pos hrH]; exact wR _ hrH _ (by omega)
        · rw [if_neg hrH,
            mR _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            s4_out _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            hzero _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
  · intro a ha; change s5.getMem a = s.getMem a; rw [mR a (by omega), s4_out a (by omega)]

private theorem tree_loop {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 112, P (R + BitVec.ofNat 64 (4 * i))) :
    ∀ n t (s : MachineState), t + n = 6 → s.pc = R + 16#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + treeOff t) →
      s.getReg .x8 = BitVec.ofNat 64 t →
      s.getReg .x16 = 0x10000#64 → s.getReg .x17 = 1#64 → s.getReg .x27 = 0xffe7f0#64 →
      LebAt s →
      (∀ j < t, ∀ i < tabCnt j,
        s.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * (tabOff j + i))) = msWordRaw (tabOff j + i)) →
      (∀ j, t ≤ j → j < 7 → ∀ a : Word, 0xffe7f0 + 8 * tabOff j ≤ a.toNat →
        a.toNat < 0xffe7f0 + 8 * (tabOff j + tabCnt j) → s.getMem a = 0#64) →
      ∃ u k cyc, k ≤ 25 * (n + 1) + 60 * hTail t ∧ cyc ≤ 40 * (n + 1) + 76 * hTail t ∧ PSteps img P s k cyc u ∧
        u.pc = R + 356#64 ∧
        u.getReg .x2 = 0xfffdf0#64 ∧
        u.getReg .x6 = 0xffed30#64 ∧
        u.getReg .x17 = 1#64 ∧
        u.getReg .x27 = 0xffe7f0#64 ∧
        (∀ j < 7, ∀ i < tabCnt j,
          u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * (tabOff j + i))) = msWordRaw (tabOff j + i)) ∧
        (∀ a : Word, (∀ j, t ≤ j → j < 7 →
            a.toNat < 0xffe7f0 + 8 * tabOff j ∨ 0xffe7f0 + 8 * (tabOff j + tabCnt j) ≤ a.toNat) →
          u.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro t s htn hpc hsp hs0 ha6 ha7 hs11 hdata hprev hzero
    obtain rfl : t = 6 := by omega
    obtain ⟨u, k, cyc, hk, hc, hst, upc, u2, u6, _, _, u17, u27, uw, um⟩ :=
      tree_step hcode hP 6 (by decide) s hpc hsp hs0 ha6 ha7 hs11 hdata (hzero 6 le_rfl (by decide))
    have h6 := hTail_succ 6 (by decide)
    rw [hTail_7] at h6
    refine ⟨u, k, cyc, by rw [h6]; omega, by rw [h6]; omega, hst, by rw [upc]; rfl,
      by rw [u2]; decide, by rw [u6]; decide, u17, u27, fun j hj i hi => ?_,
      fun a ha => um a (ha 6 le_rfl (by decide))⟩
    by_cases hj6 : j = 6
    · subst hj6; exact uw i hi
    · have hd := tab_disj j hj 6 (by decide) hj6
      have hb := tab_bound j hj
      have hb6 := tab_bound 6 (by decide)
      rw [um _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hprev j (by omega) i hi
  | succ n ih =>
    intro t s htn hpc hsp hs0 ha6 ha7 hs11 hdata hprev hzero
    have ht : t < 7 := by omega
    have hbt := tab_bound t ht
    obtain ⟨s1, k1, c1, hk1, hc1, st1, p1, r1_2, r1_6, r1_8, r1_16, r1_17, r1_27, w1, m1⟩ :=
      tree_step hcode hP t ht s hpc hsp hs0 ha6 ha7 hs11 hdata (hzero t le_rfl ht)
    have hprev1 : ∀ j < t + 1, ∀ i < tabCnt j,
        s1.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * (tabOff j + i))) = msWordRaw (tabOff j + i) := by
      intro j hj i hi
      by_cases hjt : j = t
      · subst hjt; exact w1 i hi
      · have hd := tab_disj j (by omega) t ht hjt
        have hb := tab_bound j (by omega)
        rw [m1 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact hprev j (by omega) i hi
    have hzero1 : ∀ j, t + 1 ≤ j → j < 7 → ∀ a : Word, 0xffe7f0 + 8 * tabOff j ≤ a.toNat →
        a.toNat < 0xffe7f0 + 8 * (tabOff j + tabCnt j) → s1.getMem a = 0#64 := by
      intro j hj1 hj7 a ha1 ha2
      have hd := tab_disj j hj7 t ht (by omega)
      rw [m1 a (by omega)]; exact hzero j (by omega) hj7 a ha1 ha2
    obtain ⟨u, k2, c2, hk2, hc2, st2, upc, u2, u6, u17, u27, uw, um⟩ :=
      ih (t + 1) s1 (by omega) (by rw [p1, if_pos (by omega)]) r1_2 r1_8 r1_16 r1_17 r1_27
        (hdata.of_getMem_eq fun a ha => m1 a (.inr (by omega))) hprev1 hzero1
    have hts := hTail_succ t ht
    refine ⟨u, k1 + k2, c1 + c2, by rw [hts]; omega, by rw [hts]; omega, st1.trans st2, upc, u2, u6, u17, u27, uw,
      fun a ha => ?_⟩
    rw [um a (fun j hj1 hj7 => ha j (by omega) hj7), m1 a (ha t le_rfl ht)]

/-- Relocatable `msWords` generator (`112` words, `≤ 5,000` steps / `≤ 5,400` cycles). -/
theorem generate_psteps {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgGenCore) (hP : ∀ i < 112, P (R + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = R)
    (hsp : s.getReg .x2 = 0xfffd60#64) (hs0 : s.getReg .x8 = 0#64) (hleb : LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ u k cyc, k ≤ 5000 ∧ cyc ≤ 5400 ∧ PSteps img P s k cyc u ∧
      u.pc = R + 448#64 ∧ u.getReg .x2 = 0xfffdf0#64 ∧ u.getReg .x17 = 1#64 ∧
      u.getReg .x27 = 0xffe7f0#64 ∧
      (∀ k < 560, u.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      (∀ a : Word, a.toNat < 0xffe7f0 ∨ 0xfff970 ≤ a.toNat → u.getMem a = s.getMem a) := by
  have st := symRun_psteps_reloc symInit (by decide) (CodeAt.sub hcode 0 4 (by decide))
    (NibbleTail.hP_sub (k := 0) (m := 4) hP (by decide)) s (by rw [hpc]; exact (BitVec.add_zero R).symm) trivial
  set s1 := symInit.res.st.toState s (symInit.res.pc.eval s + (R + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
  have s1_pc : s1.pc = R + 16#64 := by
    change 4112#64 + (R + 0#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4112#64 0#64 16#64 (by decide)
  obtain ⟨u0, k, c, hk, hc, hrun, hp, rs, rd, r17, r27, table, mem⟩ :=
    tree_loop hcode hP 6 0 s1 rfl s1_pc (by change s.getReg .x2 = _; rw [hsp]; rfl)
      (by change s.getReg .x8 = _; rw [hs0]) rfl rfl rfl
      (hleb.of_getMem_eq fun _ _ => rfl) (fun j hj => absurd hj (Nat.not_lt_zero j))
      (fun j _ hj a h1 h2 => hzero a (by omega) (by have := tab_bound j hj; omega))
  rw [hTail_0] at hk hc
  have hobP : symPatch.res.obligsSafe u0 := by
    simp only [Result.obligsSafe, symPatch.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, rd]; decide
  have stP := symRun_psteps_reloc symPatch (by decide) (CodeAt.sub hcode 89 23 (by decide))
    (NibbleTail.hP_sub (k := 89) (m := 23) hP (by decide)) u0 hp hobP
  set u := symPatch.res.st.toState u0 (symPatch.res.pc.eval u0 + (R + 356#64 - 0x1000#64)) with hu_def
  have tbl : ∀ k < 560, u0.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWordRaw k := by
    intro k hk
    obtain ⟨j, hj, h1, h2⟩ := tab_cover k hk
    have := table j hj (k - tabOff j) (by omega)
    rwa [show tabOff j + (k - tabOff j) = k by omega] at this
  have up : ∀ reg, reg ∉ [Reg.x5, .x30, .x31] → u.getReg reg = u0.getReg reg :=
    SymState.regsPreserved (clob := [.x5, .x30, .x31]) (by decide) u0 _
  refine ⟨u, _, _, by simp [symInit.res, symPatch.res]; omega, by simp [symInit.res, symPatch.res]; omega,
    (st.trans hrun).trans stP,
    by change 4188#64 + (R + 356#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4188#64 356#64 448#64 (by decide),
    (up .x2 (by decide)).trans rs, (up .x17 (by decide)).trans r17, (up .x27 (by decide)).trans r27, ?_, ?_⟩
  · intro i hi
    rw [hu_def, SymState.toState_getMem]
    simp only [symPatch.res, memEval, Addr.eval, E.eval, BinOp.eval, rd]
    have ha167 : (0xffed30#64 + 18446744073709551608#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 167) := by decide
    have ha303 : (0xffed30#64 + 1080#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 303) := by decide
    have ha308 : (0xffed30#64 + 1120#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 308) := by decide
    have ha311 : (0xffed30#64 + 1144#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 311) := by decide
    have ha316 : (0xffed30#64 + 1184#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 316) := by decide
    have ha319 : (0xffed30#64 + 1208#64 : Word) = BitVec.ofNat 64 (0xffe7f0 + 8 * 319) := by decide
    rw [ha167, ha303, ha308, ha311, ha316, ha319, tbl 167 (by decide), tbl 303 (by decide), tbl 308 (by decide),
      tbl 311 (by decide), tbl 316 (by decide), tbl 319 (by decide), tbl i hi]
    by_cases hpi : i = 167 ∨ i = 303 ∨ i = 308 ∨ i = 311 ∨ i = 316 ∨ i = 319
    · rcases hpi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    · simp only [not_or] at hpi
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpi
      rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
        if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega))]
      simp [msWordRaw, h1, h2, h3, h4, h5, h6]
  · intro a ha
    rw [hu_def, SymState.toState_getMem]
    simp only [symPatch.res, memEval, Addr.eval, E.eval, BinOp.eval, rd]
    have hne : ∀ c : Word, 0xffe7f0 ≤ c.toNat → c.toNat < 0xfff970 → a ≠ c := fun c h1 h2 h => by
      subst h; omega
    rw [if_neg (hne _ (by decide) (by decide)), if_neg (hne _ (by decide) (by decide)), if_neg (hne _ (by decide) (by decide)),
      if_neg (hne _ (by decide) (by decide)), if_neg (hne _ (by decide) (by decide)), if_neg (hne _ (by decide) (by decide))]
    exact mem a (fun j _ hj => by have := tab_bound j hj; omega)

/-- Full relocatable 172-word Sign table boot (`sgGenCore ++ sgMtPrep ++ MtExpand.bodyWords ++ Rodec.rodecCode ++ NibbleTail.vfWords`).
    Reconstructs `RodataAt`, all 560 `msWords`, and `CodeW.Dig.M.MidTabAt` from `sgData` (663 B at `0xfffd60`). -/
theorem run_boot_body_psteps {img : Image} {P : Word → Prop} {R : Word}
    (hcode : CodeAt img R sgBootBody) (hP : ∀ i < 172, P (R + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = R)
    (hsp : s.getReg .x2 = 0xfffd60#64) (hs0 : s.getReg .x8 = 0#64) (hleb : LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 18500 ∧ cyc ≤ 19000 ∧ PSteps img P s k cyc t ∧
      t.pc = R + 688#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧
      t.getReg .x27 = 0xffe7f0#64 ∧
      RodataAt t ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      CodeW.Dig.M.MidTabAt t ∧
      (∀ a : Word, a.toNat < 0xffe4f0 → t.getMem a = s.getMem a) := by
  have hgenC : CodeAt img R sgGenCore := by
    have h := CodeAt.sub hcode 0 112 (by decide)
    have he : (sgBootBody.drop 0).take 112 = sgGenCore := by decide +kernel
    rw [he] at h; simpa using h
  have hprepC : CodeAt img (R + 448#64) sgMtPrep := by
    have h := CodeAt.sub hcode 112 3 (by decide)
    have he : (sgBootBody.drop 112).take 3 = sgMtPrep := by decide +kernel
    rw [he] at h; exact h
  have hmtC : CodeAt img (R + 460#64) MtExpand.bodyWords := by
    have h := CodeAt.sub hcode 115 24 (by decide)
    have he : (sgBootBody.drop 115).take 24 = MtExpand.bodyWords := by decide +kernel
    rw [he] at h; exact h
  have hrdC : CodeAt img (R + 556#64) Rodec.rodecCode := by
    have h := CodeAt.sub hcode 139 19 (by decide)
    have he : (sgBootBody.drop 139).take 19 = Rodec.rodecCode := by decide +kernel
    rw [he] at h; exact h
  have hntC : CodeAt img (R + 632#64) NibbleTail.vfWords := by
    have h := CodeAt.sub hcode 158 14 (by decide)
    have he : (sgBootBody.drop 158).take 14 = NibbleTail.vfWords := by decide +kernel
    rw [he] at h; exact h
  obtain ⟨u1, k1, c1, hk1, hc1, st1, p1, u1_2, u1_17, u1_27, hms, hm1⟩ :=
    generate_psteps hgenC (fun i hi => hP i (by omega)) s hpc hsp hs0 hleb hzero
  have stP := symRun_psteps_reloc symMtPrep (by decide) hprepC
    (NibbleTail.hP_sub (k := 112) (m := 3) hP (by decide)) u1 p1 trivial
  set u2 := symMtPrep.res.st.toState u1 (symMtPrep.res.pc.eval u1 + (R + 448#64 - 0x1000#64)) with hu2
  have u2p : ∀ reg, reg ∉ [Reg.x4, .x6, .x31] → u2.getReg reg = u1.getReg reg :=
    SymState.regsPreserved (clob := [.x4, .x6, .x31]) (by decide) u1 _
  have p2 : u2.pc = R + 460#64 := by
    change 4108#64 + (R + 448#64 - 0x1000#64) = _; exact NibbleTail.pc_reloc R 4108#64 448#64 460#64 (by decide)
  have u2_6 : u2.getReg .x6 = 0xffe4f0#64 := by
    rw [hu2, SymState.toState_getReg]; simp only [symMtPrep.res, RegFile.get, E.eval, BinOp.eval, u1_27]; decide
  have u2_leb : LebAt u2 := hleb.of_getMem_eq fun a ha => hm1 a (.inr (by omega))
  obtain ⟨u3, st3, p3, u3_10, u3_6, u3_4, u3_29, hr0, hr1, hr14, hmt, hm3, hreg3⟩ :=
    MtExpand.run_body_psteps hmtC (NibbleTail.hP_sub (k := 115) (m := 24) hP (by decide))
      0xfffdf0 (by decide) (by decide) u2 p2
      ((u2p .x2 (by decide)).trans u1_2) u2_6 rfl ((u2p .x17 (by decide)).trans u1_17) rfl
      (fun i hi => by rw [show 0xfffdf0 + i = 0xfffd60 + (144 + i) by omega, u2_leb _ (by omega), sgData_mt_all i hi])
  have p3' : u3.pc = R + 556#64 := p3.trans (NibbleTail.pc_add_const R 460#64 96#64 556#64 (by decide))
  have u3_leb : ∀ i < 375, u3.getByte (BitVec.ofNat 64 (0xfffe7e + i)) = vfData.getD i 0#8 := fun i hi => by
    unfold MachineState.getByte
    rw [hm3 _ (.inr (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)))]
    have hb := u2_leb (286 + i) (by omega)
    rw [show 0xfffd60 + (286 + i) = 0xfffe7e + i by omega, sgData_vf_all i hi] at hb
    exact hb
  obtain ⟨u4, st4, p4, u4_10, u4_6, hdw, hm4, hreg4⟩ :=
    Rodec.rd_run_psteps hrdC (NibbleTail.hP_sub (k := 139) (m := 19) hP (by decide))
      0xfffe7e (by decide) (by decide) u3 p3' u3_10 u3_6 u3_4 u3_29 (fun i hi => u3_leb i (by omega))
  have p4' : u4.pc = R + 632#64 := p4.trans (NibbleTail.pc_add_const R 556#64 76#64 632#64 (by decide))
  have u4_4 : u4.getReg .x4 = 0x1000000#64 := (hreg4 .x4 (by decide)).trans u3_4
  have u4_src : ∀ j < 120, u4.getByte (BitVec.ofNat 64 (0xffff7d + j)) = NibbleTail.lzData j := fun j hj => by
    unfold MachineState.getByte
    rw [hm4 _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))]
    have hb := u3_leb (255 + j) (by omega)
    rw [show 0xfffe7e + (255 + j) = 0xffff7d + j by omega] at hb
    exact hb
  obtain ⟨t, st5, p5, hreg5, hro, hm5⟩ :=
    NibbleTail.run_vf_psteps hntC (NibbleTail.hP_sub (k := 158) (m := 14) hP (by decide))
      0xffff7d (by decide) (by decide) u4 p4' u4_10 u4_6 u4_4 u4_src (NibbleTail.roPreBytes_of_words hdw)
  have hkeep3 : ∀ a : Word, a.toNat < 0xfffa70 → t.getMem a = u3.getMem a := fun a ha =>
    (hm5 a (by omega)).trans (hm4 a (.inl ha))
  refine ⟨t, _, _, by simp [symMtPrep.res]; omega, by simp [symMtPrep.res]; omega,
    (((st1.trans stP).trans st3).trans st4).trans st5,
    p5.trans (NibbleTail.pc_add_const R 632#64 56#64 688#64 (by decide)),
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
