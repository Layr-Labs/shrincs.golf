import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.ImgKeygen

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
/-- `ht_leaf` after the chain call: words 70 to 80, and 82 to 95 (behind the call of `fold_buf`). -/
def leafC4 : List (BitVec 32) := [
  0x004d9293#32, 0x00001337#32, 0x61030313#32, 0x00530333#32, 0x00a33023#32, 0x00b33423#32, 0x01b612b3#32, 0x005c6c33#32, 0x001d8d93#32, 0xf34de8e3#32,
  0x000a0513#32]
def leafC5 : List (BitVec 32) := [
  0x10000313#32, 0x00c41393#32, 0x00736333#32, 0x01091393#32, 0x00736333#32, 0x028c1393#32, 0x00736333#32, 0x00653023#32, 0x00953423#32, 0x00000293#32,
  0x04000593#32, 0x00001637#32, 0x04060613#32, 0x00000073#32]
def treeC0 : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32,
  0x05813423#32, 0x05913823#32, 0x07013023#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32, 0x00078a93#32, 0x00000b13#32,
  0x003b7293#32, 0x02029863#32, 0x002b5613#32, 0x0029d293#32, 0x00004bb7#32, 0x300b8b93#32, 0x00560e63#32, 0xe00b8b93#32, 0x00040513#32, 0x00048593#32,
  0x008ab683#32, 0x000b8713#32]
def treeC1 : List (BitVec 32) := [
  0x013b1e63#32, 0x000012b7#32, 0x36028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x0300006f#32, 0x00000693#32, 0x014b1463#32, 0x070ab683#32,
  0x00040513#32, 0x00048593#32, 0x000b0613#32, 0x018ab703#32, 0x020ab783#32, 0xfff78793#32, 0x000b8813#32]
def treeC2 : List (BitVec 32) := [
  0x00050693#32, 0x00058713#32, 0x00060793#32, 0x000b0513#32, 0x068ab583#32]
def treeC3 : List (BitVec 32) := [
  0x000ab283#32, 0x40b282b3#32, 0x00100313#32, 0x00531333#32, 0x00a302b3#32, 0x00529293#32, 0x005902b3#32, 0x00d2b023#32, 0x00e2b423#32, 0x00f2b823#32,
  0x001b0b13#32, 0x008ab283#32, 0xf25b6ee3#32, 0x06013503#32, 0x00090593#32, 0x00048613#32]
def treeC4 : List (BitVec 32) := [
  0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32,
  0x05013c83#32, 0x07010113#32, 0x00008067#32]

/-- The leaf stub (`dbl`): test of bit `l` of `dblMask` (words 0 to 3), the second call (5 to 28), the fix of the node (30 to 35). -/
def dblC0 : List (BitVec 32) := [
  dblMaskWord, 0x0082d2b3#32, 0x0012f293#32, 0x00029463#32]
def dblC1 : List (BitVec 32) := [
  0x00441313#32, 0x00936313#32, 0x00831313#32, 0x01091393#32, 0x00736333#32, 0x00653023#32, 0x00953423#32, 0x000012b7#32, 0x0402b303#32, 0x00653823#32,
  0x0482b303#32, 0x00653c23#32, 0x0502b303#32, 0x02653023#32, 0x0582b303#32, 0x02653423#32, 0x02053823#32, 0x02053c23#32, 0x00000293#32, 0x04000593#32,
  0x00001637#32, 0x04060613#32, 0x00000073#32, 0x00008e13#32]
def dblC2 : List (BitVec 32) := [
  0x0385d313#32, 0x03731313#32, 0x00959593#32, 0x0095d593#32, 0x0065e5b3#32, 0x000e0067#32]

/-- Field routines (`field.s`). -/
structure FieldAt (image : Image) (b : BitVec 64) : Prop where
  mulmod : CodeAt image b mulmodC
  coefs : CodeAt image (b + FIELD_coefs) S2795.Machine.Img.CODE_coefs
  poly_at : CodeAt image (b + FIELD_poly_at) S2795.Machine.Img.CODE_poly_at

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
  dbl : BitVec 64

/-- What `ht_leaf` uses of the new routines (lane R proves it from their code). -/
structure FoldRuns (image : Image) (E : TreeEnt) : Prop where
  low : RunFoldLow image E.run_fold
  high : RunFoldHigh image E.run_fold
  buf : FoldBuf image E.fold_buf

/-- A `jal zero` at `pc` that goes to `target`. -/
def LeafJmpAt (image : Image) (pc target : BitVec 64) : Prop :=
  ∃ w off, CodeAt image pc [w] ∧ decodeInstruction w = some (.base (.JAL .x0 off)) ∧ pc + RiscvZkvm.Rv64.signExtend21 off = target

/-- Code of `ht_leaf` and `ht_tree` (`tree.s`) with everything they call but `ms_search`: segments `_s` and calls `_c`. -/
structure TreeAt (image : Image) (E : TreeEnt) : Prop where
  run_chain : CodeAt image E.run_chain CODE_run_chain
  fold : FoldRuns image E
  hout_nodem : CodeAt image E.hout_nodem CODE_hout_nodem
  field : FieldAt image E.field
  leaf_pos : CodeAt image E.leaf_pos CODE_leaf_pos
  ht_leaf_s0 : CodeAt image (E.ht_leaf + 0x0#64) CODE_ht_leaf_s0
  ht_leaf_c0 : CallAt image (E.ht_leaf + 0x84#64) (E.field + FIELD_poly_at)  -- poly_at
  ht_leaf_s1 : CodeAt image (E.ht_leaf + 0x88#64) CODE_ht_leaf_s1
  ht_leaf_c1 : CallAt image (E.ht_leaf + 0xd0#64) E.run_fold
  ht_leaf_s2 : CodeAt image (E.ht_leaf + 0xd4#64) CODE_ht_leaf_s2
  ht_leaf_c2 : CallAt image (E.ht_leaf + 0xfc#64) E.run_fold
  ht_leaf_s3 : CodeAt image (E.ht_leaf + 0x100#64) CODE_ht_leaf_s3
  ht_leaf_c3 : CallAt image (E.ht_leaf + 0x114#64) E.run_fold
  ht_leaf_s4 : CodeAt image (E.ht_leaf + 0x118#64) leafC4
  ht_leaf_c5 : CallAt image (E.ht_leaf + 0x144#64) E.fold_buf
  ht_leaf_s6 : CodeAt image (E.ht_leaf + 0x148#64) leafC5
  ht_leaf_c4 : CallAt image (E.ht_leaf + 0x180#64) E.dbl  -- the leaf stub
  ht_leaf_s5 : CodeAt image (E.ht_leaf + 0x184#64) CODE_ht_leaf_s5
  ht_tree_s0 : CodeAt image (E.ht_tree + 0x0#64) treeC0
  ht_tree_c0 : CallAt image (E.ht_tree + 0x80#64) (E.field + FIELD_coefs)
  ht_tree_s1 : CodeAt image (E.ht_tree + 0x84#64) treeC1
  ht_tree_c1 : CallAt image (E.ht_tree + 0xc8#64) E.ht_leaf
  ht_tree_s2 : CodeAt image (E.ht_tree + 0xcc#64) treeC2
  ht_tree_c2 : CallAt image (E.ht_tree + 0xe0#64) E.leaf_pos
  ht_tree_s3 : CodeAt image (E.ht_tree + 0xe4#64) treeC3
  ht_tree_c3 : CallAt image (E.ht_tree + 0x124#64) E.ms_search
  ht_tree_s4 : CodeAt image (E.ht_tree + 0x128#64) treeC4
  dbl_s0 : CodeAt image (E.dbl + 0x0#64) dblC0
  dbl_j0 : LeafJmpAt image (E.dbl + 0x10#64) E.hout_nodem  -- single leaf: on into hout_nodem
  dbl_s1 : CodeAt image (E.dbl + 0x14#64) dblC1
  dbl_c1 : CallAt image (E.dbl + 0x74#64) E.hout_nodem
  dbl_s2 : CodeAt image (E.dbl + 0x78#64) dblC2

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
