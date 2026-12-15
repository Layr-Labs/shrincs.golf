-- PiHiker. Repacked the row dispatch in unused native blocks, with a
-- shared instruction suffix for the hash call and a reversed row test.
import ShrincsGolfCandidate.Match.Machine.SgHout
import ShrincsGolfCandidate.Match.Machine.SignHashSpec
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
/-- `ht_leaf` after the chain call: words 70 to 80, and 82 to 96 (behind the call of `fold_buf`). -/
def leafC4 : List (BitVec 32) := (CODE_ht_leaf.drop 70).take 11
/-- Stage the three absorbing ends at 0x70000 + 96 * lf for the nonce search. -/
def leafC5 : List (BitVec 32) := (CODE_ht_leaf.drop 82).take 15
def treeC0 : List (BitVec 32) := CODE_ht_tree.take 32
def treeC1 : List (BitVec 32) := [
  0x013b1e63#32, 0x000012b7#32, 0x36028293#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x0300006f#32, 0x00000693#32, 0x014b1463#32, 0x070ab683#32,
  0x00040513#32, 0x00048593#32, 0x000b0613#32, 0x018ab703#32, 0x020ab783#32, 0xfff78793#32, 0x000b8813#32]
def treeC2 : List (BitVec 32) := [
  0x0400006f#32, 0x00000013#32, 0x00000013#32, 0x00000013#32, 0x00000013#32]
def treeC3 : List (BitVec 32) := [
  0x000ab283#32, 0x40b282b3#32, 0x00100313#32, 0x00531333#32, 0x00a302b3#32, 0x00529293#32, 0x005902b3#32, 0x00d2b023#32, 0x00e2b423#32, 0x00f2b823#32,
  0x001b0b13#32, 0x008ab283#32, 0xf25b6ee3#32, 0x06013503#32, 0x00090593#32, 0x00048613#32]
def treeC4 : List (BitVec 32) := [
  0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x03813b03#32, 0x04013b83#32, 0x04813c03#32,
  0x05013c83#32, 0x07010113#32, 0x00008067#32]

/-! ### Ours: code lists of the golfed native coefficient/seed routines (used by `TreeLeafField*` and `SgNat`). -/
def leafExitCode : List (BitVec 32) := [
  0xe89ff2ef#32, 0x06013d83#32, 0x08010113#32, 0x00008067#32, 0x768002ef#32, 0x00050413#32, 0x00058493#32, 0x00060913#32, 0x00068993#32, 0x00070a13#32,
  0x00078a93#32, 0x00030067#32
]

def leafStartCode : List (BitVec 32) := [
  0xf8010113#32, 0x1900036f#32, 0x0380006f#32, 0x00013083#32, 0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32,
  0x03813b03#32, 0x04813c03#32, 0x00028067#32, 0x003e3e13#32, 0x01c383b3#32, 0xe31ff06f#32, 0x07b13023#32, 0x00080b13#32, 0x00000c13#32, 0x000012b7#32,
  0x60028293#32, 0x18028313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x00000d93#32, 0x00c00293#32, 0x02597533#32, 0x01600293#32, 0x02550533#32,
  0x01b50533#32, 0x00150513#32, 0x000b0593#32
]

def treeSaveCode : List (BitVec 32) := [
  0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x03613c23#32, 0x05713023#32, 0x05813423#32,
  0x00028067#32
]

/-- PR 898 port (FTS-N2): words 3 and 75 are unit A's `jal` into the `SG_row` stubs (`stubR14`, `stubR0`); no
field proof runs them. -/
def nativeCoefs : List (BitVec 32) := [
  0xfb010113#32, 0x79c002ef#32, 0x01c0006f#32, 0x2590006f#32, 0x00337313#32, 0x00135d13#32, 0x90dff06f#32, 0x0023bd13#32, 0x1e00006f#32, 0x00c00293#32,
  0x02560333#32, 0x406686b3#32, 0x0056e463#32, 0x00028693#32, 0x00070993#32, 0x00669293#32, 0x005702b3#32, 0x32573023#32, 0x02028a13#32, 0x00c51313#32,
  0x00001537#32, 0x01061393#32, 0x00736333#32, 0x00136313#32, 0x00b53423#32, 0x7e00006f#32, 0xd49ff0ef#32, 0x005c1293#32, 0x005c82b3#32, 0x00a2b023#32,
  0x00b2b423#32, 0x00c2b823#32, 0x001c0c13#32, 0x008c3293#32, 0x18029063#32, 0xd00d08e3#32, 0x1380006f#32, 0x00004937#32, 0x00090613#32, 0x00653023#32,
  0x00000073#32, 0x00730333#32, 0x02060613#32, 0xff860493#32, 0xfff68693#32, 0xfe06d4e3#32, 0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00100693#32,
  0x02069693#32, 0x00000793#32, 0x00000813#32, 0x00448a93#32, 0x000ae703#32, 0xe5dff0ef#32, 0x011aa023#32, 0xffca8a93#32, 0xff2af8e3#32, 0x00a9b023#32,
  0x00b9b423#32, 0x00c9b823#32, 0x02098993#32, 0xfb49eee3#32, 0x094002ef#32, 0x04013b83#32, 0x05010113#32, 0x00008067#32, 0x007a7293#32, 0x01029293#32,
  0x00556533#32, 0x003a5293#32, 0x006c1313#32, 0x1a10006f#32, 0x00000a13#32, 0x2200006f#32, 0x00c2b293#32, 0x16028ee3#32, 0xfa010113#32, 0xa70ff06f#32
]

def treeSeedCode : List (BitVec 32) := [
  0x01003383#32, 0x00753823#32, 0x01803383#32, 0x00753c23#32, 0x02053023#32, 0x02053423#32, 0x02053823#32, 0x02053c23#32, 0x04000593#32, 0x00000293#32,
  0x100003b7#32, 0x82a662e3#32
]

/-- Field routines (`field.s`). Ours: golfed native `coefs` (`nativeCoefs` at 0x1fd8) with its spill/reload/seed blocks. -/
structure FieldAt (image : Image) (b : BitVec 64) : Prop where
  mulmod : CodeAt image b mulmodC
  coefs : CodeAt image (b + FIELD_coefs) nativeCoefs
  addr : b + FIELD_coefs = 0x1fd8#64
  spill : CodeAt image 0x2778#64 treeSaveCode
  reload : CodeAt image 0x216c#64 ((leafStartCode.drop 3).take 10)
  seedInit : CodeAt image 0x281c#64 treeSeedCode
  poly_at : CodeAt image (b + FIELD_poly_at) CODE_poly_at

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

/-- What `ht_leaf` uses of the new routines (lane R proves it from their code). -/
structure FoldRuns (image : Image) (E : TreeEnt) : Prop where
  low : RunFoldLow image E.run_fold
  high : RunFoldHigh image E.run_fold
  buf : FoldBuf image E.fold_buf

/-- A `jal zero` at `pc` that goes to `target`. -/
def LeafJmpAt (image : Image) (pc target : BitVec 64) : Prop :=
  ∃ w off, CodeAt image pc [w] ∧ decodeInstruction w = some (.base (.JAL .x0 off)) ∧ pc + RiscvZkvm.Rv64.signExtend21 off = target

/-- Code of `ht_leaf` and `ht_tree` (`tree.s`) with everything they call but `ms_search`: segments `_s` and calls `_c`. -/
structure TreeLayout (image : Image) (E : TreeEnt) (fullChain : BitVec 64) : Prop where
  run_chain : CodeAt image E.run_chain CODE_run_chain
  fold : FoldRuns image E
  hout_nodem : CodeAt image E.hout_nodem CODE_hout_nodem
  field : FieldAt image E.field
  leaf_pos : CodeAt image E.leaf_pos CODE_leaf_pos
  ht_leaf_s0 : CodeAt image (E.ht_leaf + 0x0#64) (CODE_ht_leaf.take 33)
  ht_leaf_c0 : CallAt image (E.ht_leaf + 0x84#64) (E.field + FIELD_poly_at)  -- poly_at
  ht_leaf_s1 : CodeAt image (E.ht_leaf + 0x88#64) (CODE_ht_leaf_s1.take 6)
  -- The nonzero-output path at words 40–64 belongs to the signer alone.
  ht_leaf_s3 : CodeAt image (E.ht_leaf + 0x104#64) (CODE_ht_leaf_s3.drop 1)
  ht_leaf_c3 : CallAt image (E.ht_leaf + 0x114#64) fullChain
  ht_leaf_s4 : CodeAt image (E.ht_leaf + 0x118#64) leafC4
  ht_leaf_c5 : CallAt image (E.ht_leaf + 0x144#64) E.fold_buf
  ht_leaf_s6 : CodeAt image (E.ht_leaf + 0x148#64) leafC5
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

/-- The direct-call layout used by key generation. The signer instead dispatches at word 69. -/
abbrev TreeAt (image : Image) (E : TreeEnt) : Prop := TreeLayout image E E.run_fold

abbrev coefBufA : BitVec 64 := 0x5c00#64
abbrev coefBufB : BitVec 64 := 0x6000#64

/-- The three places for coefficients. The third is for the sibling leaf of the layer above, which `ht_sign` computes first. -/
abbrev CBuf (b : Word) : Prop := b = coefBufA ∨ b = coefBufB ∨ b = 0x6400#64
theorem cbuf {b : Word} (h : b = coefBufA ∨ b = coefBufB) : CBuf b := h.imp_right Or.inl

/-- Polynomial coefficients as `coefs` leaves them: 32 bytes each, address of the last one at offset 800. -/
structure CoefAt (s : MachineState) (a : Word) (cs : List Nat) : Prop where
  pos : 1 ≤ cs.length
  len : cs.length ≤ 25
  lt : ∀ x ∈ cs, x < P_F
  mem : ∀ i < cs.length, S2795.Machine.MemPreds.NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 (cs.getD i 0))
  last : s.getMem (a + 800#64) = a + BitVec.ofNat 64 (32 * (cs.length - 1))

theorem polyAt_lt (x : Nat) (cs : List Nat) : polyAt x cs < P_F := by
  cases cs with
  | nil => exact (by norm_num [P_F] : 0 < P_F)
  | cons c cs => exact Nat.mod_lt _ (by norm_num [P_F])

end ShrincsGolfCandidate.S2769.Machine
