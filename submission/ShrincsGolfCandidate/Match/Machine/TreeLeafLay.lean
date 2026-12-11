import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.S2795.Machine.TreeLeafFrame

/-!
# Code of the tree routines at any base address

`TreeAt image E`: `ht_leaf`, `ht_tree` and everything they call, with entry points `E`. The proofs use only this, so they serve keygen and sign. `mulmodC` and the
`treeC` lists are the code of `ImgKeygen.lean` and `ImgSign.lean`; the calls (`CallAt`) are separate, because their offsets differ.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img

/-- `mulmod` for the prime `135 * 2 ^ 121 - 7`. -/
def mulmodC : List (BitVec 32) := [
  0x02d502b3#32, 0x02d53333#32, 0x02d583b3#32, 0x02d5be33#32, 0x02d60eb3#32, 0x00e282b3#32, 0x00e2bf33#32, 0x01e30333#32, 0x00730333#32, 0x00733f33#32,
  0x00f30333#32, 0x00f33fb3#32, 0x01de0e33#32, 0x01ee0e33#32, 0x01fe0e33#32, 0x010e0e33#32, 0x007e1e13#32, 0x03935e93#32, 0x01de6e33#32, 0x08700f13#32,
  0x03ee58b3#32, 0x03ee7e33#32, 0x00188893#32, 0x00700f93#32, 0x03f88fb3#32, 0x01f282b3#32, 0x01f2bfb3#32, 0x00731313#32, 0x00735313#32, 0x01f30333#32,
  0x03935f93#32, 0x01fe0e33#32, 0x00731313#32, 0x00735313#32, 0x01ee3fb3#32, 0x41f888b3#32, 0xffff8e93#32, 0x01eefeb3#32, 0x41de0e33#32, 0x41f00fb3#32,
  0x007fff93#32, 0x039e1f13#32, 0x01e36333#32, 0x007e5613#32, 0x01f2bf33#32, 0x41f28533#32, 0x01e33fb3#32, 0x41e305b3#32, 0x41f60633#32, 0x00008067#32]
/-- The first two pieces of the body of `ht_leaf`: once `CODE_ht_leaf_s0.drop 11` and `CODE_ht_leaf_s1` of the 2,795 tree,
now lists of this file, so that the body can differ from that tree. -/
def leafC0 : List (BitVec 32) := [
  0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00080b13#32, 0x00000c13#32, 0x000012b7#32, 0x60028293#32,
  0x18028313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00000d93#32, 0x00397513#32, 0x01600293#32, 0x02550533#32, 0x01b50533#32, 0x00150513#32,
  0x000b0593#32]
def leafC1 : List (BitVec 32) := [
  0x00c41693#32, 0x01091293#32, 0x0056e6b3#32, 0x01cd9293#32, 0x0056e6b3#32, 0x06098263#32, 0x06d13423#32, 0x000012b7#32, 0x003d9313#32, 0x006282b3#32,
  0x2602b383#32, 0x06713823#32, 0x407a8833#32, 0x07013c23#32, 0x00048713#32, 0x00000793#32, 0x00000893#32]
/-- `ht_leaf` after the chain call: words 70 to 80, and 82 to 95 (behind the call of `fold_buf`). -/
def leafC4 : List (BitVec 32) := [
  0x004d9293#32, 0x00001337#32, 0x00530333#32, 0x60a33823#32, 0x60b33c23#32, 0x01b612b3#32, 0x005c6c33#32, 0x001d8d93#32, 0xf34dece3#32, 0x000a0513#32]
def leafC5 : List (BitVec 32) := [
  0x10000313#32, 0x00c41393#32, 0x00736333#32, 0x01091393#32, 0x00736333#32, 0x028c1393#32, 0x00736333#32, 0x00653023#32, 0x00953423#32, 0x00000293#32,
  0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32]
def treeC0 : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32,
  0x05813423#32, 0x05913823#32, 0x07013023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00000b13#32,
  0x003b7293#32, 0x02029863#32, 0x002b5613#32, 0x0029d293#32, 0x00004bb7#32, 0x300b8b93#32, 0x00560e63#32, 0xe00b8b93#32, 0x00040513#32, 0x00048593#32,
  0x008ab683#32, 0x000b8713#32]
def treeC1 : List (BitVec 32) := [
  0x013b1c63#32, 0x000012b7#32, 0x3602b503#32, 0x3682b583#32, 0x3702b603#32, 0x0300006f#32, 0x00000693#32, 0x014b1463#32, 0x070ab683#32, 0x00040513#32,
  0x00048593#32, 0x000b0613#32, 0x018ab703#32, 0x020ab783#32, 0xfff78793#32, 0x000b8813#32]
def treeC2 : List (BitVec 32) := [
  0x00050693#32, 0x00058713#32, 0x00060793#32, 0x000b0513#32, 0x068ab583#32]
def treeC3 : List (BitVec 32) := [
  0x000ab283#32, 0x40b282b3#32, 0x00100313#32, 0x00531333#32, 0x00a302b3#32, 0x00529293#32, 0x005902b3#32, 0x00d2b023#32, 0x00e2b423#32, 0x00f2b823#32,
  0x001b0b13#32, 0x008ab283#32, 0xf45b60e3#32, 0x06013503#32, 0x00090593#32, 0x00048613#32]
def treeC4 : List (BitVec 32) := [
  0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32,
  0x05013c83#32, 0x07010113#32, 0x00008067#32]
/-- Entry and exit of the keygen `ht_tree`, which saves and restores `ra` only and leaves `sp` 112 below. -/
def treeK0 : List (BitVec 32) := [0xf9010113#32]
def treeK4 : List (BitVec 32) := [0x00013083#32, 0x00008067#32]

/-- `coefs` body (59 words, after the 2-word shared save prologue and before the 2-word shared restore epilogue). -/
def coefsC : List (BitVec 32) := [
  0x00261293#32, 0x405686b3#32, 0x00400293#32, 0x0056e463#32, 0x00028693#32, 0x00070993#32, 0x00669293#32, 0x005702b3#32, 0x12573023#32, 0x02028a13#32,
  0x00001837#32, 0x00c51313#32, 0x01061393#32, 0x00736333#32, 0x00136313#32, 0x00b83423#32, 0x01003383#32, 0x00783823#32, 0x01803383#32, 0x00783c23#32,
  0x02083023#32, 0x02083423#32, 0x02083823#32, 0x02083c23#32, 0x00004937#32, 0x00090613#32, 0x00080513#32, 0x04000593#32, 0x00000293#32, 0x100003b7#32,
  0x00683023#32, 0x00000073#32, 0x00730333#32, 0x02060613#32, 0xff860493#32, 0xfff68693#32, 0xfe06d4e3#32, 0x00000513#32, 0x00000593#32, 0x00000613#32,
  0x00100693#32, 0x02069693#32, 0x00000793#32, 0x00000813#32, 0x00048a93#32, 0x004ae703#32, 0xe79ff0ef#32, 0x02089b93#32, 0x000ae703#32, 0xe6dff0ef#32,
  0x011bebb3#32, 0x017ab023#32, 0xff8a8a93#32, 0xff2af0e3#32, 0x00a9b023#32, 0x00b9b423#32, 0x00c9b823#32, 0x02098993#32, 0xfb49e6e3#32]
/-- `poly_at` body (12 words, after the 2-word shared save prologue and before the 2-word shared restore epilogue). -/
def polyAtC : List (BitVec 32) := [
  0x1205b403#32, 0x00058493#32, 0x00050693#32, 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00043703#32, 0x00843783#32, 0x01043803#32, 0xe11ff0ef#32,
  0xfe040413#32, 0xfe9476e3#32]

/-- Offset of `poly_at` from `mulmod` (`50w + 63w = 113w = 0x1c4`). -/
abbrev FIELD_poly_at_m : BitVec 64 := 0x1c4#64

section FieldFrames
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

/-- Registers saved by `coefs` (slots `4..12` of `CODE_save`: `ra, s0..s7` at `sp - 80 + {0..64}`). -/
def SavedCoefs (s t : MachineState) : Prop :=
  t.getMem (s.getReg .x2 + 18446744073709551536#64) = s.getReg .x1 ∧
  t.getMem (s.getReg .x2 + 18446744073709551544#64) = s.getReg .x8 ∧
  t.getMem (s.getReg .x2 + 18446744073709551552#64) = s.getReg .x9 ∧
  t.getMem (s.getReg .x2 + 18446744073709551560#64) = s.getReg .x18 ∧
  t.getMem (s.getReg .x2 + 18446744073709551568#64) = s.getReg .x19 ∧
  t.getMem (s.getReg .x2 + 18446744073709551576#64) = s.getReg .x20 ∧
  t.getMem (s.getReg .x2 + 18446744073709551584#64) = s.getReg .x21 ∧
  t.getMem (s.getReg .x2 + 18446744073709551592#64) = s.getReg .x22 ∧
  t.getMem (s.getReg .x2 + 18446744073709551600#64) = s.getReg .x23

/-- Registers saved by `poly_at` (slots `10..12` of `CODE_save`: `ra, s0, s1` at `sp - 32 + {0, 8, 16}`). -/
def SavedPoly (s t : MachineState) : Prop :=
  t.getMem (s.getReg .x2 + 18446744073709551584#64) = s.getReg .x1 ∧
  t.getMem (s.getReg .x2 + 18446744073709551592#64) = s.getReg .x8 ∧
  t.getMem (s.getReg .x2 + 18446744073709551600#64) = s.getReg .x9

/-- Frame entry of `coefs` (`addi sp, sp, -80; jal t4, save+16`). -/
def CoefsPro (image : Image) (p : Word) : Prop :=
  ∀ s : MachineState, s.pc = p → StackOK s 80 →
    ∃ t, Steps image s 12 12 t ∧ t.pc = p + 8#64 ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
      SavedCoefs s t ∧ MemEqOutside [stk s 80] s t

/-- Frame exit of `coefs` (`addi t0, sp, 80; j restore+16`). -/
def CoefsEpi (image : Image) (p : Word) : Prop :=
  ∀ s0 s : MachineState, s.pc = p → StackOK s0 80 →
    s.getReg .x2 = s0.getReg .x2 + 18446744073709551536#64 → SavedCoefs s0 s →
    ∃ t, Steps image s 13 13 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x1, .x2, .x5, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s t ∧
      (∀ r ∈ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s0.getReg r) ∧
      ∀ m, t.getMem m = s.getMem m

/-- Frame entry of `poly_at` (`addi sp, sp, -32; jal t4, save+40`). -/
def PolyPro (image : Image) (p : Word) : Prop :=
  ∀ s : MachineState, s.pc = p → StackOK s 32 →
    ∃ t, Steps image s 6 6 t ∧ t.pc = p + 8#64 ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551584#64 ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
      SavedPoly s t ∧ MemEqOutside [stk s 32] s t

/-- Frame exit of `poly_at` (`addi t0, sp, 32; j restore+40`). -/
def PolyEpi (image : Image) (p : Word) : Prop :=
  ∀ s0 s : MachineState, s.pc = p → StackOK s0 32 →
    s.getReg .x2 = s0.getReg .x2 + 18446744073709551584#64 → SavedPoly s0 s →
    ∃ t, Steps image s 7 7 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x1, .x2, .x5, .x8, .x9] s t ∧
      (∀ r ∈ [Reg.x1, .x2, .x8, .x9], t.getReg r = s0.getReg r) ∧
      ∀ m, t.getMem m = s.getMem m

end FieldFrames

/-- Field routines (`field.s`), sharing `CODE_save`/`CODE_restore` frames. -/
structure FieldAt (image : Image) (b : BitVec 64) : Prop where
  mulmod : CodeAt image b mulmodC
  coefs_body : CodeAt image (b + FIELD_coefs + 8#64) coefsC
  coefs_pro : CoefsPro image (b + FIELD_coefs)
  coefs_epi : CoefsEpi image (b + FIELD_coefs + BitVec.ofNat 64 (4 * 61))
  poly_body : CodeAt image (b + FIELD_poly_at_m + 8#64) polyAtC
  poly_pro : PolyPro image (b + FIELD_poly_at_m)
  poly_epi : PolyEpi image (b + FIELD_poly_at_m + BitVec.ofNat 64 (4 * 14))

abbrev FIELD_poly_at69 : BitVec 64 := FIELD_poly_at_m

/-- Entry points used by the tree routines. -/
structure TreeEnt where
  run_chain : BitVec 64
  run_fold : BitVec 64
  fold_buf : BitVec 64
  hout_nodem : BitVec 64
  field : BitVec 64
  leaf_pos : BitVec 64
  ht_leaf : BitVec 64
  ht_tree : BitVec 64
  ms_search : BitVec 64
  /-- [yG] Real entries: `ht_leaf` and `ht_tree` are body bases (word `i` at `ht_leaf + 4 i`); with the shared save block
  the entries are later than the bases (`ht_leaf + 0x24`, `ht_tree + 0x28`). -/
  leaf_in : BitVec 64
  tree_in : BitVec 64
  /-- [yG] `ht_leaf` saves the slots of `s7`, `s9`, `s10` too (shared save block). -/
  lx : Bool

section Frames
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.TreeT

/-- [yG] The extra slots that a save-block frame of `ht_leaf` holds. -/
def lxL : Bool → List (Reg × Nat)
  | false => []
  | true => [(.x23, 64), (.x25, 80), (.x26, 88)]

theorem lxL_ok : ∀ (b : Bool), ∀ p ∈ lxL b, p.1 ∉ leafAll ∧ p.2 % 8 = 0 ∧ p.2 ≤ 96 := by
  intro b; cases b <;> decide

/-- The registers that `ht_leaf` saves and restores: all of `leafSave` in sign (`lx = true`); in keygen (`lx = false`) not `ra`, `s8` and `s11`,
which neither the tree routine of keygen nor its caller reads after a leaf. -/
def leafSv : Bool → List (Reg × Nat)
  | true => leafSave
  | false => [(.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56)]

/-- Where `ht_leaf` goes back to: `ra` in sign; in keygen, whose only call of it is in `ht_tree`, the word after that call. -/
def leafRet (E : TreeEnt) (s : MachineState) : BitVec 64 :=
  if E.lx then s.getReg .x1 &&& ~~~1#64 else E.ht_tree + 0xc8#64

/-- `Ret` of `ht_leaf`: it goes back to `leafRet E s`. -/
def RetL (E : TreeEnt) (s t : MachineState) (clob : List Reg) (rs : List (Nat × Nat)) : Prop :=
  t.pc = leafRet E s ∧ RegsPreserved clob s t ∧ MemEqOutside rs s t

/-- What a call of `ht_leaf` may change: the caller-saved registers, and `s8`, `s11` in keygen. -/
def leafClobB : Bool → List Reg
  | true => callerClob
  | false => .x24 :: .x27 :: callerClob

theorem leafSv_ok : ∀ (b : Bool), (∀ p ∈ leafSv b, p.2 % 8 = 0 ∧ p.2 ≤ 96) ∧ (∀ r ∈ Reg.x2 :: Reg.x5 :: (leafSv b).map Prod.fst, r ∈ leafAll) ∧
    (∀ r ∈ leafAll, r ∈ leafClobB b ∨ r = .x2 ∨ r ∈ (leafSv b).map Prod.fst) ∧ (∀ r ∈ callerClob, r ∈ leafClobB b) := by
  intro b; cases b <;> decide
theorem leafSv_lt104 : ∀ (b : Bool), ∀ p ∈ leafSv b, p.2 < 104 := by
  intro b; cases b <;> decide
theorem leafSv_lt128 : ∀ (b : Bool), ∀ p ∈ leafSv b, p.2 < 128 := by
  intro b; cases b <;> decide

/-- [yG] Saved registers of `ht_tree`. -/
def treeSv : List (Reg × Nat) :=
  [(.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56), (.x23, 64), (.x24, 72), (.x25, 80)]

/-- [yG] Frame entry of `ht_leaf` (to body word 11). -/
def LeafPro (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.leaf_in → s.getReg .x2 = BitVec.ofNat 64 (F + 128) → F % 8 = 0 → F + 128 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 16 ∧ Steps image s k k t ∧ t.pc = E.ht_leaf + 0x2c#64 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧ MemEqOutside [(F, F + 104)] s t ∧
      Saved (leafSv E.lx) F s t ∧ Saved (lxL E.lx) F s t

/-- [yG] Frame exit of `ht_leaf` (from body word 97). -/
def LeafEpi (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s0 s : MachineState) (F : Nat), s.pc = E.ht_leaf + 0x178#64 → s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → F + 128 ≤ MEMORY_BYTES →
    Saved (lxL E.lx) F s0 s → (∀ p ∈ lxL E.lx, s.getReg p.1 = s0.getReg p.1) →
    ∃ t k, k ≤ 17 ∧ Steps image s k k t ∧ t.pc = (if E.lx then t.getReg .x1 &&& ~~~1#64 else E.ht_tree + 0xc8#64) ∧
      RegsPreserved (.x2 :: .x5 :: (leafSv E.lx).map Prod.fst) s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 128) ∧
      ∀ p ∈ leafSv E.lx, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2))

/-- [yG] Frame entry of `ht_tree` (to body word 12). -/
def TreePro (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.tree_in → s.getReg .x2 = BitVec.ofNat 64 (F + 112) → F % 8 = 0 → F + 112 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 14 ∧ Steps image s k k t ∧ t.pc = E.ht_tree + 0x30#64 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧ MemEqOutside [(F, F + 88)] s t ∧ Saved treeSv F s t

/-- [yG] Frame exit of `ht_tree` (from body word 74). -/
def TreeEpi (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.ht_tree + 0x124#64 → s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → F + 112 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 15 ∧ Steps image s k k t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: .x5 :: treeSv.map Prod.fst) s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧
      ∀ p ∈ treeSv, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2))

/-- What the keygen `ht_tree` saves. -/
def treeSaveK : List (Reg × Nat) := [(.x1, 0)]

/-- Frame entry of the keygen `ht_tree` (to body word 12): `sp` goes down, nothing is saved. -/
def TreeProK (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.tree_in → s.getReg .x2 = BitVec.ofNat 64 (F + 112) → F % 8 = 0 → F + 112 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 14 ∧ Steps image s k k t ∧ t.pc = E.ht_tree + 0x30#64 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧ MemEqOutside [(F, F + 88)] s t

/-- Frame exit of the keygen `ht_tree` (from body word 74): `ra` comes back, `sp` stays 112 below. -/
def TreeEpiK (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.ht_tree + 0x124#64 → s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → F + 112 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 15 ∧ Steps image s k k t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x1] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ ∀ p ∈ treeSaveK, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2))

end Frames

/-- What `ht_leaf` uses of the new routines (lane R proves it from their code). -/
def LeafFoldSetup (image : Image) (b : Word) : Prop :=
  ∀ (s : MachineState) (L l : Nat), s.pc = b + 0x134#64 → 3 ≤ L → L ≤ 22 → l < 4 →
    s.getReg .x20 = BitVec.ofNat 64 L → s.getReg .x8 = BitVec.ofNat 64 l →
    s.getReg .x6 = BitVec.ofNat 64 (0x1000 + 16 * (L - 1)) →
    ∃ t k, k ≤ 12 ∧ Steps image s k k t ∧ t.pc = b + 0x148#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * L) ∧
      t.getReg .x6 = (0x100#64 ||| (BitVec.ofNat 64 l <<< 12)) ∧
      t.getReg .x24 = s.getReg .x24 >>> (L - 3) ∧
      S2795.Machine.Base.RegsPreserved (.x24 :: S2795.Machine.MemPreds.callerClob) s t ∧ ∀ a, t.getMem a = s.getMem a

structure FoldRuns (image : Image) (E : TreeEnt) : Prop where
  low : RunFoldLow image E.run_fold
  high : RunFoldHigh image E.run_fold
  setup : LeafFoldSetup image E.ht_leaf

/-- Code of `ht_leaf` and `ht_tree` (`tree.s`) with everything they call but `ms_search`: segments `_s` and calls `_c`. -/
structure TreeAt (image : Image) (E : TreeEnt) : Prop where
  run_chain : CodeAt image E.run_chain CODE_run_chain
  fold : FoldRuns image E
  hout_nodem : CodeAt image E.hout_nodem CODE_hout_nodem
  field : FieldAt image E.field
  leaf_pos : CodeAt image E.leaf_pos CODE_leaf_pos
  ht_leaf_s0 : CodeAt image (E.ht_leaf + 0x2c#64) leafC0
  ht_leaf_c0 : CallAt image (E.ht_leaf + 0x80#64) (E.field + FIELD_poly_at69)  -- poly_at
  ht_leaf_s1 : CodeAt image (E.ht_leaf + 0x84#64) leafC1
  ht_leaf_c1 : CallAt image (E.ht_leaf + 0xc8#64) E.run_fold
  ht_leaf_s2 : CodeAt image (E.ht_leaf + 0xcc#64) CODE_ht_leaf_s2
  ht_leaf_c2 : CallAt image (E.ht_leaf + 0xf4#64) E.run_fold
  ht_leaf_s3 : CodeAt image (E.ht_leaf + 0xf8#64) CODE_ht_leaf_s3
  ht_leaf_c3 : CallAt image (E.ht_leaf + 0x10c#64) E.run_fold
  ht_leaf_s4 : CodeAt image (E.ht_leaf + 0x110#64) (leafC4.take 9)
  ht_leaf_s6 : CodeAt image (E.ht_leaf + 0x148#64) (leafC5.drop 3)
  ht_leaf_c4 : CallAt image (E.ht_leaf + 0x174#64) E.hout_nodem  -- hout_nodem
  ht_tree_s0 : CodeAt image (E.ht_tree + 0x30#64) (treeC0.drop 12)
  ht_tree_c0 : CallAt image (E.ht_tree + 0x80#64) (E.field + FIELD_coefs)
  ht_tree_s1 : CodeAt image (E.ht_tree + 0x84#64) treeC1
  ht_tree_c1 : CallAt image (E.ht_tree + 0xc4#64) E.leaf_in
  ht_tree_s2 : CodeAt image (E.ht_tree + 0xc8#64) treeC2
  ht_tree_c2 : CallAt image (E.ht_tree + 0xdc#64) E.leaf_pos
  ht_tree_s3 : CodeAt image (E.ht_tree + 0xe0#64) treeC3
  ht_tree_c3 : CallAt image (E.ht_tree + 0x120#64) E.ms_search
  lpro : LeafPro image E
  lepi : LeafEpi image E

/-- The three places for coefficients. The third is for the sibling leaf of the layer above, which `ht_sign` computes first. -/
abbrev CBuf (b : Word) : Prop := b = ADDR_COEF_A ∨ b = ADDR_COEF_B ∨ b = 0x4700#64
theorem cbuf {b : Word} (h : b = ADDR_COEF_A ∨ b = ADDR_COEF_B) : CBuf b := h.imp_right Or.inl

/-- Polynomial coefficients as `coefs` leaves them: 32 bytes each, address of the last one at offset 288. -/
structure CoefAt (s : MachineState) (a : Word) (cs : List Nat) : Prop where
  pos : 1 ≤ cs.length
  len : cs.length ≤ 9
  lt : ∀ x ∈ cs, x < P_F
  mem : ∀ i < cs.length, S2795.Machine.MemPreds.NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 (cs.getD i 0))
  last : s.getMem (a + 288#64) = a + BitVec.ofNat 64 (32 * (cs.length - 1))

theorem polyAt_lt (x : Nat) (cs : List Nat) : polyAt x cs < P_F := by
  cases cs with
  | nil => exact (by norm_num [P_F] : 0 < P_F)
  | cons c cs => exact Nat.mod_lt _ (by norm_num [P_F])

end ShrincsGolfCandidate.S2769.Machine
