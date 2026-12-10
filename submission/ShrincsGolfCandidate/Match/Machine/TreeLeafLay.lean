import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.S2795.Machine.TreeLeafFrame
import ShrincsGolfCandidate.Match.Machine.GpRun

/-!
# Code of the tree routines at any base address

`TreeAt image E`: `ht_leaf`, `ht_tree` and everything they call, with entry points `E`. The proofs use only this, so they serve keygen and sign. `mulmodC` and the
`treeC` lists are the code of `ImgKeygen.lean` and `ImgSign.lean`; the calls (`CallAt`) are separate, because their offsets differ.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base

/-- `mulmod` for the prime `138 * 2 ^ 121 - 5`. -/
def mulmodC : List (BitVec 32) := [
  0x02d502b3#32, 0x02d53333#32, 0x02d583b3#32, 0x02d5be33#32, 0x02d60eb3#32, 0x00e282b3#32, 0x00e2bf33#32, 0x01e30333#32, 0x00730333#32, 0x00733f33#32,
  0x00f30333#32, 0x00f33fb3#32, 0x01de0e33#32, 0x01ee0e33#32, 0x01fe0e33#32, 0x010e0e33#32, 0x007e1e13#32, 0x03935e93#32, 0x01de6e33#32, 0x08800f13#32,
  0x03ee58b3#32, 0x03ee7e33#32, 0x00188893#32, 0x00100f93#32, 0x03f88fb3#32, 0x01f282b3#32, 0x01f2bfb3#32, 0x00731313#32, 0x00735313#32, 0x01f30333#32,
  0x03935f93#32, 0x01fe0e33#32, 0x00731313#32, 0x00735313#32, 0x01ee3fb3#32, 0x41f888b3#32, 0xffff8e93#32, 0x01eefeb3#32, 0x41de0e33#32, 0x41f00fb3#32,
  0x001fff93#32, 0x039e1f13#32, 0x01e36333#32, 0x007e5613#32, 0x01f2bf33#32, 0x41f28533#32, 0x01e33fb3#32, 0x41e305b3#32, 0x41f60633#32, 0x00008067#32]
/-- Body of `ht_leaf` in V15-A (`CODE_ht_leaf.drop 11`, taking 20, 17, 10, 13 words; `leafS2/S3` match `S2795`). -/
def leafS0 : List (BitVec 32) := [
  0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00080b13#32, 0x00000c13#32, 0xe0018293#32, 0x18028313#32,
  0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00000d93#32, 0x00397513#32, 0x01600293#32, 0x02550533#32, 0x01b50533#32, 0x00150513#32, 0x000b0593#32]
def leafS1 : List (BitVec 32) := [
  0x00c41693#32, 0x01091293#32, 0x0056e6b3#32, 0x01cd9293#32, 0x0056e6b3#32, 0x06098263#32, 0x06d13423#32, 0x000012b7#32, 0x003d9313#32, 0x006282b3#32,
  0x2602b383#32, 0x06713823#32, 0x407a8833#32, 0x07013c23#32, 0x00048713#32, 0x00000793#32, 0x00000893#32]
/-- `ht_leaf` after the chain calls: 10 words (`leafC4`) and 13 words (`leafC5`, ending in `ecall`). -/
def leafC4 : List (BitVec 32) := [
  0x004d9293#32, 0x00001337#32, 0x00530333#32, 0x60a33823#32, 0x60b33c23#32, 0x01b612b3#32, 0x005c6c33#32, 0x001d8d93#32, 0xf34dece3#32, 0x000a0513#32]
def leafC5 : List (BitVec 32) := [
  0x10000313#32, 0x00c41393#32, 0x00736333#32, 0x01091393#32, 0x00736333#32, 0x028c1393#32, 0x00736333#32, 0x00653023#32, 0x00953423#32, 0x00000293#32,
  0x08000593#32, 0x84018613#32, 0x00000073#32]
def treeC0 : List (BitVec 32) := [
  0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32, 0x00000000#32,
  0x00000000#32, 0x00000000#32, 0x07013023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00000b13#32,
  0x003b7293#32, 0x02029863#32, 0x002b5613#32, 0x0029d293#32, 0x00004bb7#32, 0x300b8b93#32, 0x00560e63#32, 0xe00b8b93#32, 0x00040513#32, 0x00048593#32,
  0x008ab683#32, 0x000b8713#32]
def treeC1 : List (BitVec 32) := [
  0x013b1a63#32, 0xb601b503#32, 0xb681b583#32, 0xb701b603#32, 0x0300006f#32, 0x00000693#32, 0x014b1463#32, 0x070ab683#32, 0x00040513#32, 0x00048593#32,
  0x000b0613#32, 0x018ab703#32, 0x020ab783#32, 0xfff78793#32, 0x000b8813#32]
def treeC2 : List (BitVec 32) := [
  0x00050693#32, 0x00058713#32, 0x00060793#32, 0x000b0513#32, 0x068ab583#32]
def treeC3 : List (BitVec 32) := [
  0x000ab283#32, 0x40b282b3#32, 0x00100313#32, 0x00531333#32, 0x00a302b3#32, 0x00529293#32, 0x005902b3#32, 0x00d2b023#32, 0x00e2b423#32, 0x00f2b823#32,
  0x001b0b13#32, 0x008ab283#32, 0xf45b62e3#32, 0x06013503#32, 0x00090593#32, 0x00048613#32]
def treeC4 : List (BitVec 32) := [
  0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32,
  0x05013c83#32, 0x07010113#32, 0x00008067#32]
/-- Entry and exit of the keygen `ht_tree`, which saves and restores `ra` only and leaves `sp` 112 below. -/
def treeK0 : List (BitVec 32) := [0xf9010113#32, 0x00113023#32]
def treeK4 : List (BitVec 32) := [0x00013083#32, 0x00008067#32]

/-- Shared 58-word `lwu` body template of `coefs` (words 45 and 48 are `jal ra, mulmod`, checked via `CallAt`). -/
def coefsBodyC : List (BitVec 32) := [
  0x00261293#32, 0x405686b3#32, 0x00400293#32, 0x0056e463#32, 0x00028693#32, 0x00070993#32, 0x00669293#32, 0x005702b3#32, 0x12573023#32, 0x02028a13#32,
  0x00c51313#32, 0x01061393#32, 0x00736333#32, 0x00136313#32, 0x80b1b423#32, 0x01003383#32, 0x8071b823#32, 0x01803383#32, 0x8071bc23#32, 0x8201b023#32,
  0x8201b423#32, 0x8201b823#32, 0x8201bc23#32, 0x00004937#32, 0x00090613#32, 0x80018513#32, 0x04000593#32, 0x00000293#32, 0x100003b7#32, 0x8061b023#32,
  0x00000073#32, 0x00730333#32, 0x02060613#32, 0xff860493#32, 0xfff68693#32, 0xfe06d4e3#32, 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00100693#32,
  0x02069693#32, 0x00000793#32, 0x00000813#32, 0x00048a93#32, 0x004ae703#32, 0xe65ff0ef#32, 0x02089b93#32, 0x000ae703#32, 0xe59ff0ef#32, 0x011bebb3#32,
  0x017ab023#32, 0xff8a8a93#32, 0xff2af0e3#32, 0x00a9b023#32, 0x00b9b423#32, 0x00c9b823#32, 0x02098993#32, 0xfb49e6e3#32]

/-- Shared 12-word body template of `poly_at` (word 9 is `jal ra, mulmod`, checked via `CallAt`). -/
def polyBodyC : List (BitVec 32) := [
  0x1205b403#32, 0x00058493#32, 0x00050693#32, 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00043703#32, 0x00843783#32, 0x01043803#32, 0xdd9ff0ef#32,
  0xfe040413#32, 0xfe9476e3#32]

def coefsSave : List (Reg × Nat) :=
  [(.x1, 0), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x23, 64)]

def cSave (hasX8 : Bool) : List (Reg × Nat) :=
  (if hasX8 then [(.x8, 8), (.x22, 56)] else []) ++ coefsSave

def coefsClob (hasX8 : Bool) : List Reg :=
  if hasX8 then [.x1, .x2, .x5, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
  else [.x1, .x2, .x5, .x9, .x18, .x19, .x20, .x21, .x23]

def polySave : List (Reg × Nat) := [(.x1, 0), (.x8, 8), (.x9, 16)]

structure CoefsCodeAt (image : Image) (b pB : Word) : Prop where
  s0 : CodeAt image pB (coefsBodyC.take 45)
  c0 : CallAt image (pB + BitVec.ofNat 64 (4 * 45)) b
  s1 : CodeAt image (pB + BitVec.ofNat 64 (4 * 46)) ((coefsBodyC.drop 46).take 2)
  c1 : CallAt image (pB + BitVec.ofNat 64 (4 * 48)) b
  s2 : CodeAt image (pB + BitVec.ofNat 64 (4 * 49)) (coefsBodyC.drop 49)

structure PolyCodeAt (image : Image) (b pB : Word) : Prop where
  s0 : CodeAt image pB (polyBodyC.take 9)
  c0 : CallAt image (pB + BitVec.ofNat 64 (4 * 9)) b
  s1 : CodeAt image (pB + BitVec.ofNat 64 (4 * 10)) (polyBodyC.drop 10)

def CoefsPro (image : Image) (hasX8 : Bool) (p pB : Word) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = p → s.getReg .x2 = BitVec.ofNat 64 (F + 80) → F % 8 = 0 → F + 80 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 12 ∧ Steps image s k k t ∧ t.pc = pB ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧ MemEqOutside [(F, F + 80)] s t ∧
      ∀ q ∈ cSave hasX8, t.getMem (BitVec.ofNat 64 (F + q.2)) = s.getReg q.1

def CoefsEpi (image : Image) (hasX8 : Bool) (pB : Word) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = pB + BitVec.ofNat 64 (4 * 58) → s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → F + 80 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 14 ∧ Steps image s k k t ∧ t.pc = s.getMem (BitVec.ofNat 64 F) &&& ~~~1#64 ∧
      RegsPreserved (coefsClob hasX8) s t ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 80) ∧ (∀ q ∈ cSave hasX8, t.getReg q.1 = s.getMem (BitVec.ofNat 64 (F + q.2))) ∧
      ∀ a, t.getMem a = s.getMem a

def PolyPro (image : Image) (p pB : Word) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = p → s.getReg .x2 = BitVec.ofNat 64 (F + 32) → F % 8 = 0 → F + 32 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 6 ∧ Steps image s k k t ∧ t.pc = pB ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧ MemEqOutside [(F, F + 32)] s t ∧
      ∀ q ∈ polySave, t.getMem (BitVec.ofNat 64 (F + q.2)) = s.getReg q.1

def PolyEpi (image : Image) (pB : Word) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = pB + BitVec.ofNat 64 (4 * 12) → s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → F + 32 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 8 ∧ Steps image s k k t ∧ t.pc = s.getMem (BitVec.ofNat 64 F) &&& ~~~1#64 ∧
      RegsPreserved [.x1, .x2, .x5, .x8, .x9] s t ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 32) ∧ (∀ q ∈ polySave, t.getReg q.1 = s.getMem (BitVec.ofNat 64 (F + q.2))) ∧
      ∀ a, t.getMem a = s.getMem a

/-- Field routines (`field.s`). -/
structure FieldAt (image : Image) (b polyOff : BitVec 64) : Prop where
  mulmod : CodeAt image b mulmodC
  coefs : ∃ hasX8 coefsB, CoefsCodeAt image b coefsB ∧ CoefsPro image hasX8 (b + FIELD_coefs) coefsB ∧ CoefsEpi image hasX8 coefsB
  poly : ∃ polyB, PolyCodeAt image b polyB ∧ PolyPro image (b + polyOff) polyB ∧ PolyEpi image polyB

/-- Entry points used by the tree routines. -/
structure TreeEnt where
  run_chain : BitVec 64
  run_fold : BitVec 64
  fold_buf : BitVec 64
  hout_nodem : BitVec 64
  field : BitVec 64
  polyOff : BitVec 64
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

/-- [yG] Saved registers of `ht_tree`. -/
def treeSv : List (Reg × Nat) :=
  [(.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56), (.x23, 64), (.x24, 72), (.x25, 80)]

/-- [yG] Frame entry of `ht_leaf` (to body word 11). -/
def LeafPro (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.leaf_in → s.getReg .x2 = BitVec.ofNat 64 (F + 128) → F % 8 = 0 → F + 128 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 16 ∧ Steps image s k k t ∧ t.pc = E.ht_leaf + 0x2c#64 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧ MemEqOutside [(F, F + 104)] s t ∧
      Saved leafSave F s t ∧ Saved (lxL E.lx) F s t

/-- [yG] Frame exit of `ht_leaf` (from body word 92). -/
def LeafEpi (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s0 s : MachineState) (F : Nat), s.pc = E.ht_leaf + 0x170#64 → s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → F + 128 ≤ MEMORY_BYTES →
    Saved (lxL E.lx) F s0 s → (∀ p ∈ lxL E.lx, s.getReg p.1 = s0.getReg p.1) →
    ∃ t k, k ≤ 17 ∧ Steps image s k k t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: .x5 :: leafSave.map Prod.fst) s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 128) ∧
      ∀ p ∈ leafSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2))

/-- [yG] Frame entry of `ht_tree` (to body word 12). -/
def TreePro (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.tree_in → s.getReg .x2 = BitVec.ofNat 64 (F + 112) → F % 8 = 0 → F + 112 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 14 ∧ Steps image s k k t ∧ t.pc = E.ht_tree + 0x30#64 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧ MemEqOutside [(F, F + 88)] s t ∧ Saved treeSv F s t

/-- [yG] Frame exit of `ht_tree` (from body word 72). -/
def TreeEpi (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.ht_tree + 0x120#64 → s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → F + 112 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 15 ∧ Steps image s k k t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: .x5 :: treeSv.map Prod.fst) s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧
      ∀ p ∈ treeSv, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2))

/-- What the keygen `ht_tree` saves. -/
def treeSaveK : List (Reg × Nat) := [(.x1, 0)]

/-- Frame entry of the keygen `ht_tree` (to body word 12): `ra` goes to the frame, nothing else is saved. -/
def TreeProK (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.tree_in → s.getReg .x2 = BitVec.ofNat 64 (F + 112) → F % 8 = 0 → F + 112 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 14 ∧ Steps image s k k t ∧ t.pc = E.ht_tree + 0x30#64 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧ MemEqOutside [(F, F + 88)] s t ∧
      t.getMem (BitVec.ofNat 64 (F + 0)) = s.getReg .x1

/-- Frame exit of the keygen `ht_tree` (from body word 72): `ra` comes back, `sp` stays 112 below. -/
def TreeEpiK (image : Image) (E : TreeEnt) : Prop :=
  ∀ (s : MachineState) (F : Nat), s.pc = E.ht_tree + 0x120#64 → s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → F + 112 ≤ MEMORY_BYTES →
    ∃ t k, k ≤ 15 ∧ Steps image s k k t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x1] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ ∀ p ∈ treeSaveK, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2))

end Frames

/-- What `ht_leaf` uses of the new routines (lane R proves it from their code). -/
structure FoldRuns (image : Image) (E : TreeEnt) : Prop where
  low : RunFoldLow image E.run_fold
  high : RunFoldHigh image E.run_fold
  buf : FoldBuf image E.fold_buf

/-- Code of `ht_leaf` and `ht_tree` (`tree.s`) with everything they call but `ms_search`: segments `_s` and calls `_c`. -/
structure TreeAt (image : Image) (E : TreeEnt) : Prop where
  run_chain : CodeAt image E.run_chain CODE_run_chain
  fold : FoldRuns image E
  hout_nodem : CodeAt image E.hout_nodem CODE_hout_nodem
  field : FieldAt image E.field E.polyOff
  leaf_pos : CodeAt image E.leaf_pos CODE_leaf_pos
  ht_leaf_s0 : CodeAt image (E.ht_leaf + 0x2c#64) leafS0
  ht_leaf_c0 : CallAt image (E.ht_leaf + 0x7c#64) (E.field + E.polyOff)  -- poly_at
  ht_leaf_s1 : CodeAt image (E.ht_leaf + 0x80#64) leafS1
  ht_leaf_c1 : CallAt image (E.ht_leaf + 0xc4#64) E.run_fold
  ht_leaf_s2 : CodeAt image (E.ht_leaf + 0xc8#64) CODE_ht_leaf_s2
  ht_leaf_c2 : CallAt image (E.ht_leaf + 0xf0#64) E.run_fold
  ht_leaf_s3 : CodeAt image (E.ht_leaf + 0xf4#64) CODE_ht_leaf_s3
  ht_leaf_c3 : CallAt image (E.ht_leaf + 0x108#64) E.run_fold
  ht_leaf_s4 : CodeAt image (E.ht_leaf + 0x10c#64) leafC4
  ht_leaf_c5 : CallAt image (E.ht_leaf + 0x134#64) E.fold_buf
  ht_leaf_s6 : CodeAt image (E.ht_leaf + 0x138#64) leafC5
  ht_leaf_c4 : CallAt image (E.ht_leaf + 0x16c#64) E.hout_nodem  -- hout_nodem
  ht_tree_s0 : CodeAt image (E.ht_tree + 0x30#64) (treeC0.drop 12)
  ht_tree_c0 : CallAt image (E.ht_tree + 0x80#64) (E.field + FIELD_coefs)
  ht_tree_s1 : CodeAt image (E.ht_tree + 0x84#64) treeC1
  ht_tree_c1 : CallAt image (E.ht_tree + 0xc0#64) E.leaf_in
  ht_tree_s2 : CodeAt image (E.ht_tree + 0xc4#64) treeC2
  ht_tree_c2 : CallAt image (E.ht_tree + 0xd8#64) E.leaf_pos
  ht_tree_s3 : CodeAt image (E.ht_tree + 0xdc#64) treeC3
  ht_tree_c3 : CallAt image (E.ht_tree + 0x11c#64) E.ms_search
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
