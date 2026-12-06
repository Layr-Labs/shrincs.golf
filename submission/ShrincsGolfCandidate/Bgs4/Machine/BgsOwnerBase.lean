import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerEdge

/-!
# `S = 2,883 B` `bgs_build_owner`: code slice, footprint, blocks, base specs (`BgsOwnerBase.lean`)

`bgs_build_owner` (`SG_PC_bgs_build_owner = 0x1d44`, `235` insns of `signImage`, words `849..1084`) ported
onto the `9L5` (`S = 2,883 B`, `A = 21,464 B`, `BGS_L = 5`, `BGS_T = 32`, `BGS_O_MID = 128`,
`bgsCap = [5, 6, 7, 6, 5, 8]`) image:
- `T = 32` leaves (`li s7, 32`), leaf-guard depth `5`, butterfly `R_next[leaf + 32 * (owner % 4)]`
  combine (`bboBlkLfNext` `13` insns, `idx 84..96`), pushing word indices after `idx 83` by `+4`.
- `bgs_edge_guard` derives `thr = [depth = 5]` from the header (`step1NodeOf` on leaf-guard step `0`,
  `chainNodeOf` after).

Exports:
- `bboCodeLit`, `bboCode_len`, `codeAt_bgsBuildOwner_sign`, `bboSub`
- Footprint & bounds: `bgsBuildOwnerClob`, `bgsBuildOwnerScratchMem`, `bgsBuildOwnerMem`, `bboSubtreeMem`,
  `BgsDigitsAt`, `SkSeedAt`, `TStackSlot`, `CCapAt`, `RootArrayAt`, `ownerRed`, `ownerSlot`, `ownerNarr`,
  `bboMergeMaxSteps`, `bboMergeMaxCycles`, `bboMergeQueries`, `bboSubtreeSteps`, `bboSubtreeCycles`,
  `bboSubtreeQueries` (per-leaf `wireBgsLeaf` blocks `lb`), `bgsBuildOwnerMaxSteps`, `bgsBuildOwnerMaxCycles`
- All symbolic basic blocks (`allPcIndep` + `regFilePreserved` + `memNil`)
- `packHdr0` lemmas, `NarrAt` frame lemma `narrAt_keep`
- Base specs: `bboPrologue_spec`, `bboEpi_spec`, `bboPush_spec`, `bboEvenPrf_spec`, `bboOddSeed_spec`,
  `bboLfRed_spec` (`idx 104..108`, `hout_red(57)`), `bboLfBot_spec` (`idx 70 → 106 → 108`, bottom layer),
  `bboNodeRed_spec` (`idx 212..217 → 108`, `hout_red(56/57)`)
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerEdge

set_option maxRecDepth 4000

/-! ============================================================================
    SECTION 1: Literal Code Slice, Footprint, Cycle Bounds, and Helpers
    ============================================================================ -/

/-- Exact 235 RV64IM instructions of `bgs_build_owner` in `signImage` (`0x1d44..0x20ec`, words `849..1084`). -/
def bboCodeLit : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x01613423#32, 0x01713823#32, 0x01813c23#32, 0x03913023#32,
  0x03a13423#32, 0x03b13823#32, 0x00000b13#32, 0x02000b93#32, 0x001b7293#32, 0x06029863#32,
  0x00001337#32, 0x10100293#32, 0x00c41393#32, 0x0072e2b3#32, 0x001b5393#32, 0x01039393#32,
  0x0072e2b3#32, 0x00533023#32, 0x00933423#32, 0x01003383#32, 0x01803e03#32, 0x00733823#32,
  0x01c33c23#32, 0x02033023#32, 0x02033423#32, 0xe25fff6f#32, 0x00001337#32, 0x20030313#32,
  0x00033703#32, 0x00833783#32, 0x01033383#32, 0x01833e03#32, 0x00003337#32, 0xa0030313#32,
  0x00733023#32, 0x01c33423#32, 0x0140006f#32, 0x00003337#32, 0xa0030313#32, 0x00033703#32,
  0x00833783#32, 0x00000813#32, 0x30000513#32, 0x00c41393#32, 0x00756533#32, 0x010b1393#32,
  0x00756533#32, 0x00500393#32, 0x01c39393#32, 0x00756533#32, 0x00048593#32, 0x000012b7#32,
  0x32028293#32, 0x0052c603#32, 0xfff00693#32, 0x013b1a63#32, 0x000012b7#32, 0x30028293#32,
  0x0052c683#32, 0x00040893#32, 0xe85ff0ef#32, 0x06090863#32, 0x00001337#32, 0x40000293#32,
  0x00c41393#32, 0x0072e2b3#32, 0x010b1393#32, 0x0072e2b3#32, 0x02881393#32, 0x0072e2b3#32,
  0x00933423#32, 0x00e33823#32, 0x00f33c23#32, 0x0304de13#32, 0x003e7e13#32, 0x005e1e13#32,
  0x01cb03b3#32, 0x00539393#32, 0x007903b3#32, 0x0003be03#32, 0x0083be83#32, 0x0103bf03#32,
  0x03c33023#32, 0x03d33423#32, 0x029f1f13#32, 0x01e2e2b3#32, 0x00533023#32, 0x03900693#32,
  0xd4dff0ef#32, 0x00000c13#32, 0x000b0c93#32, 0x001cf293#32, 0x0e028c63#32, 0x02e13c23#32,
  0x04f13023#32, 0x05013423#32, 0x00400293#32, 0x41828d33#32, 0xfff00d93#32, 0x0009c663#32,
  0x0189ddb3#32, 0x001dcd93#32, 0x000012b7#32, 0x60028293#32, 0x005c1313#32, 0x006282b3#32,
  0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0xfffc8393#32, 0xd71ff0ef#32, 0x000012b7#32,
  0x60028293#32, 0x005c1313#32, 0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32, 0x0102b823#32,
  0x03813703#32, 0x04013783#32, 0x04813803#32, 0x000c8393#32, 0xd41ff0ef#32, 0x000013b7#32,
  0x60038393#32, 0x005c1313#32, 0x006383b3#32, 0x0003be03#32, 0x0083be83#32, 0x0103bf03#32,
  0x001cdc93#32, 0x00001337#32, 0x50000293#32, 0x00c41393#32, 0x0072e2b3#32, 0x010c9393#32,
  0x0072e2b3#32, 0x01cd1393#32, 0x0072e2b3#32, 0x028f1f13#32, 0x01e2e2b3#32, 0x02981f13#32,
  0x01e2e2b3#32, 0x00533023#32, 0x00933423#32, 0x01c33823#32, 0x01d33c23#32, 0x02e33023#32,
  0x02f33423#32, 0x01a036b3#32, 0x03868693#32, 0xc51ff0ef#32, 0x001c0c13#32, 0xf09ff06f#32,
  0x000012b7#32, 0x60028293#32, 0x005c1313#32, 0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32,
  0x0102b823#32, 0x001b0b13#32, 0xd97b4ce3#32, 0x00013083#32, 0x00813b03#32, 0x01013b83#32,
  0x01813c03#32, 0x02013c83#32, 0x02813d03#32, 0x03013d83#32, 0x05010113#32, 0x00008067#32
]

theorem bboCode_len : bboCodeLit.length = 174 := rfl

set_option maxRecDepth 8000 in
private theorem bboCode_take_eq :
    (signImage.code.drop ((SG_PC_bgs_build_owner.toNat - 0x1000) / 4)).take bboCodeLit.length =
      bboCodeLit := by
  change (signCode.drop 695).take 174 = bboCodeLit
  rfl

theorem codeAt_bgsBuildOwner_sign : CodeAt signImage SG_PC_bgs_build_owner bboCodeLit :=
  CodeAt.of_take (by decide) (by decide) (by rw [bboCode_len]; decide) bboCode_take_eq

theorem bboSub (i len : Nat) (h : i + len ≤ 174) :
    CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * i)) ((bboCodeLit.drop i).take len) :=
  CodeAt.sub codeAt_bgsBuildOwner_sign i len (by rw [bboCode_len]; exact h)

/-- Registers clobbered by `bgs_build_owner` (preserves `ra`, `sp`, `gp`, `tp`, `s0..s11`). -/
def bgsBuildOwnerClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Scratch memory touched by `bgs_build_owner` (excluding stack and `NARR`):
    `HBUF [0x1000, 0x1040)`, `HOUT [0x1200, 0x1220)`, `TSTACK [0x1600, 0x1700)`, `ODD_SEED [0x2a00, 0x2a10)`. -/
def bgsBuildOwnerScratchMem : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1600, 0x1700), (0x2a00, 0x2a10)]

/-- Full non-`NARR` memory footprint of `bgs_build_owner` including its 80B frame + 48B callee frame. -/
def bgsBuildOwnerMem (sp : Word) : List (Nat × Nat) :=
  (sp.toNat - 128, sp.toNat) :: bgsBuildOwnerScratchMem

/-- Internal subtree memory footprint touching only `TSTACK[0..k]`, `[sp1 - 48, sp1)` (callee stack),
    and `[sp1 + 56, sp1 + 80)` (spill slot). -/
def bboSubtreeMem (sp1 : Word) (k : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1600, 0x1600 + 32 * (k + 1)), (0x2a00, 0x2a10),
   (sp1.toNat - 48, sp1.toNat), (sp1.toNat + 56, sp1.toNat + 80)]

/-- `ADDR_DIGITS[0..5]` holds the 6 BGS digits of `d`. -/
def BgsDigitsAt (s : MachineState) (d : BgsDigits) : Prop :=
  ∀ j (hj : j < 6), s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = BitVec.ofNat 8 (d ⟨j, hj⟩).val

/-- Secret seed `skSeed` sits at `[16, 32)`. -/
def SkSeedAt (s : MachineState) (skSeed : BitVec 128) : Prop :=
  s.getMem 16#64 = skSeed.extractLsb' 0 64 ∧ s.getMem 24#64 = skSeed.extractLsb' 64 64

/-- One 32B-strided `ADDR_TSTACK` slot at `slot`. -/
def TStackSlot (s : MachineState) (slot : Nat) (nd : Node) : Prop :=
  s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot)) = nodeLo0 nd ∧
  s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + 8)) = nodeLo1 nd ∧
  s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + 16)) = BitVec.ofNat 64 (nodeHiBit nd)

/-- `ADDR_CCAP[0..5]` holds `bgsCap j` (`[5, 6, 7, 6, 5, 8]`); same as `TablesAndCtrs.CCapTableAt`. -/
def CCapAt (s : MachineState) : Prop :=
  ∀ j < 6, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- A 32-byte-strided array at `ptr` holds the `merkleNodeOf` reductions of the raw owner roots `rs`
    (the layout `bgs_build_owner` reads as `R_next[leaf + 32 * (owner % 4)]`). -/
def RootArrayAt (s : MachineState) (ptr : Word) (rs : List (BitVec 256)) : Prop :=
  ∀ i < rs.length,
    s.getMem (ptr + BitVec.ofNat 64 (32 * i)) = nodeLo0 (merkleNodeOf (rs.getD i 0)) ∧
    s.getMem (ptr + BitVec.ofNat 64 (32 * i + 8)) = nodeLo1 (merkleNodeOf (rs.getD i 0)) ∧
    s.getMem (ptr + BitVec.ofNat 64 (32 * i + 16)) =
      BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (rs.getD i 0)))

/-- Register reduction the machine applies to a height-`h` owner-subtree answer: the merge at depth
    `j = 4 - h` uses `hout_red(56 + [j ≠ 0])`, i.e. `merkleNodeOf` at the owner root (`h = 4`). -/
def ownerRed (h : Nat) (a : BitVec 256) : Node := if h = 4 then merkleNodeOf a else chainNodeOf a

/-- `NARR` slot of the saved node at depth `d ∈ 0..5` of owner layer `layer`
    (`d < 5`: edge guard `14 + 5 layer + d`; `d = 5`: leaf guard `layer`). -/
def ownerSlot (layer d : Nat) : Nat := if d < 5 then narrEdge layer d else narrLeafGuard layer

/-- The two `NARR` ranges an open owner of `layer` writes (leaf guard, and the 5 contiguous edge guards). -/
def ownerNarr (layer : Nat) : List (Nat × Nat) :=
  [narrRange (narrLeafGuard layer), (0x3000 + 32 * narrEdge layer 0, 0x3000 + 32 * narrEdge layer 4 + 24)]

/-- Registers clobbered by the `hout_red` call sequences (`bboLfRed_spec`, `bboNodeRed_spec`). -/
def bboRedClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30]

/-- Step/cycle/query bounds for `bgs_build_owner` (`run_chain` `26/158` per step, `ecall_hash_red`). -/
def bboMergeMaxSteps (h : Nat) : Nat := 252 + 52 * bgsCap (4 - h)
def bboMergeMaxCycles (h : Nat) : Nat := 384 + 316 * bgsCap (4 - h)
def bboMergeQueries (h : Nat) : Nat := 2 * bgsCap (4 - h) + 1

def bboSubtreeSteps : Nat → Nat
  | 0 => 747 + bboMergeMaxSteps 0
  | k + 1 => 2 * bboSubtreeSteps k + 11 + bboMergeMaxSteps (k + 1)

def bboSubtreeCycles : Nat → Nat
  | 0 => 3252 + bboMergeMaxCycles 0
  | k + 1 => 2 * bboSubtreeCycles k + 11 + bboMergeMaxCycles (k + 1)

/-- Exact queries of a height-`k + 1` subtree; `lb` = `wireBgsLeaf` blocks per leaf (`Scheme.leafHashBlocks`). -/
def bboSubtreeQueries (lb : Nat) : Nat → Nat
  | 0 => 1 + 2 * (8 + lb) + bboMergeQueries 0
  | k + 1 => 2 * bboSubtreeQueries lb k + bboMergeQueries (k + 1)

def bgsBuildOwnerMaxSteps : Nat := 10 + bboSubtreeSteps 4 + 11 + 9
def bgsBuildOwnerMaxCycles : Nat := 10 + bboSubtreeCycles 4 + 11 + 9

theorem bboSubtreeQueries_four : bboSubtreeQueries 1 4 = BGS_OWNER_BLOCKS := by decide
theorem bboSubtreeQueries_four_bot : bboSubtreeQueries 0 4 = BGS_OWNER7_BLOCKS := by decide
/-- The machine's query count equals the scheme's (`Scheme.ownerBlocks`: `681`, bottom layer `649`). -/
theorem bboSubtreeQueries_ownerBlocks (rNext : Option (List (BitVec 256))) :
    bboSubtreeQueries (leafHashBlocks rNext) 4 = ownerBlocks rNext := by
  cases rNext <;> simp only [leafHashBlocks, ownerBlocks, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, ↓reduceIte] <;> decide
theorem bgsBuildOwnerMaxSteps_eq : bgsBuildOwnerMaxSteps = 28955 := by decide
theorem bgsBuildOwnerMaxCycles_eq : bgsBuildOwnerMaxCycles = 118799 := by decide
theorem bgsBuildOwnerMaxSteps_le : bgsBuildOwnerMaxSteps ≤ 30000 := by decide
theorem bgsBuildOwnerMaxCycles_le : bgsBuildOwnerMaxCycles ≤ 150000 := by decide

theorem bgsBuildOwnerMem_aligned {sp : Word} (hal : sp.toNat % 8 = 0) (hlo : 128 ≤ sp.toNat) :
    ∀ rng ∈ bgsBuildOwnerMem sp, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng
  simp only [bgsBuildOwnerMem, bgsBuildOwnerScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> omega

theorem bboSubtreeMem_aligned {sp1 : Word} (hal : sp1.toNat % 8 = 0) (hlo : 48 ≤ sp1.toNat) (k : Nat) :
    ∀ rng ∈ bboSubtreeMem sp1 k, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng
  simp only [bboSubtreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> omega


/-- `NarrAt` survives any run whose memory frame avoids the `NARR[j]` dwords. -/
theorem narrAt_keep {ranges : List (Nat × Nat)} {s t : MachineState} {j : Nat} {nd : Node}
    (hj : j < N_NARR) (hm : MemEqOutside ranges s t)
    (hr : ∀ r ∈ ranges, r.2 ≤ 0x3000 + 32 * j ∨ 0x3000 + 32 * j + 24 ≤ r.1)
    (h : NarrAt s j nd) : NarrAt t j nd := by
  have key : ∀ k, k ≤ 16 → t.getMem (narrW j k) = s.getMem (narrW j k) := fun k hk =>
    hm _ (fun r hrr => by
      have := hr r hrr; rw [narrW_toNat hj (by omega)]; omega)
  exact ⟨by rw [key 0 (by decide)]; exact h.1, by rw [key 8 (by decide)]; exact h.2.1,
    by rw [key 16 (by decide)]; exact h.2.2⟩

/-! ### Arithmetic, Bit-Vector, and Wire Helpers (Zero Kernel Blowup) -/

theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

theorem bv_ofNat_shr_small {a k : Nat} (ha : a < 0x10000000) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) :=
  bv_ofNat_shr (lt_trans ha (by decide))

theorem bv_ofNat_slt_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) :=
  bv_ofNat_slt (lt_trans ha (by decide)) (lt_trans hb (by decide))

theorem bv_ofNat_sub1_small {n : Nat} (h1 : 1 ≤ n) (hhi : n < 0x10000000) :
    BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_small hhi,
      show (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 from rfl,
      bv_ofNat_toNat_small (by omega)]
  omega

theorem bv_sub_small {a b : Nat} (hba : b ≤ a) (ha : a < 0x10000000) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) :=
  bv_ofNat_sub hba (lt_trans ha (by decide))

theorem bv_and1_eq_mod2 {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n &&& 1#64) = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_small hn,
      show (1#64 : Word).toNat = 1 from rfl,
      bv_ofNat_toNat_small (by omega), Nat.and_one_is_mod]

theorem bv_xor1_eq_sib {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n ^^^ 1#64) = BitVec.ofNat 64 (if n % 2 = 0 then n + 1 else n - 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Nat.testBit_zero, show (1 : Nat) % 2 = 1 from rfl, decide_true, Bool.bne_true]
    split_ifs with he
    · rw [show (n + 1) % 2 = 1 by omega, he]; decide
    · rw [show (n - 1) % 2 = 0 by omega, show n % 2 = 1 by omega]; decide
  · have hdiv : (if n % 2 = 0 then n + 1 else n - 1) / 2 = n / 2 := by split_ifs <;> omega
    have hi1 : i = (i - 1) + 1 := by omega
    rw [hi1, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit, hdiv]
    simp

theorem bv_ofNat_ne_neg1 {n : Nat} (hn : n < 0x10000000) :
    BitVec.ofNat 64 n ≠ 0xffffffffffffffff#64 := by
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [bv_ofNat_toNat_small hn] at h
  have hc : (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 := rfl
  rw [hc] at h; omega

theorem bv_and_not1_even {w : Word} (h : w.toNat % 2 = 0) : w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0
    rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false (by omega)]; rfl
  · simp [hi0]

theorem bv_reloc_idx (base : Word) (i k : Nat) :
    (0x1000#64 + BitVec.ofNat 64 (4 * k)) + ((base + BitVec.ofNat 64 (4 * i)) - 0x1000#64) =
      base + BitVec.ofNat 64 (4 * (i + k)) := by
  rw [bv_reloc_pc, bv_ofNat_add]; congr 2; omega

theorem bv_add_neg80_toNat {sp : Word} (h : 80 ≤ sp.toNat) :
    (sp + 0xffffffffffffffb0#64).toNat = sp.toNat - 80 := by
  have hsp := sp.isLt
  have hc : (0xffffffffffffffb0#64 : Word).toNat = 18446744073709551536 := rfl
  rw [BitVec.toNat_add, hc]; omega

theorem bv_neg80_add80 (sp : Word) :
    (sp + 0xffffffffffffffb0#64) + 80#64 = sp := by
  rw [BitVec.add_assoc, show (0xffffffffffffffb0#64 : Word) + 80#64 = 0#64 by decide, BitVec.add_zero]

theorem bv_add_small_toNat {w : Word} {k : Nat} (hk : w.toNat + k < 2 ^ 64) :
    (w + BitVec.ofNat 64 k).toNat = w.toNat + k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt hk

theorem mem_bytes_val : MEMORY_BYTES = 0x1000000 := rfl

theorem stack80_accessValid {sp1 : Word} (hal : sp1.toNat % 8 = 0)
    (hhi : sp1.toNat + 80 ≤ MEMORY_BYTES) {off : Nat} (hoff8 : off % 8 = 0) (hoff : off ≤ 72) :
    accessValid (sp1 + BitVec.ofNat 64 off) 8 = true := by
  have hmem := mem_bytes_val
  apply accessValid_of_nat _ 8
  · rw [bv_add_small_toNat (by omega)]; omega
  · rw [bv_add_small_toNat (by omega)]; omega

theorem stack80_rel_accessValid {sp0 : Word} (hal : sp0.toNat % 8 = 0)
    (hlo : 80 ≤ sp0.toNat) (hhi : sp0.toNat ≤ MEMORY_BYTES)
    {off : Nat} (hoff8 : off % 8 = 0) (hoff : off ≤ 72) :
    accessValid (sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 off)) 8 = true := by
  rw [← BitVec.add_assoc]
  have hsp1_nat := bv_add_neg80_toNat hlo
  exact stack80_accessValid (by omega) (by omega) hoff8 hoff

theorem tstack_accessValid {slot off : Nat} (hslot : slot < 8)
    (hoff8 : off % 8 = 0) (hoff : off ≤ 16) :
    accessValid (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot) + BitVec.ofNat 64 off) 8 = true := by
  have hmem := mem_bytes_val
  have hts : ADDR_TSTACK.toNat = 0x1600 := rfl
  rw [BitVec.add_assoc, bv_ofNat_add]
  apply accessValid_of_nat _ 8
  · rw [bv_add_small_toNat (by omega)]; omega
  · rw [bv_add_small_toNat (by omega)]; omega

theorem rnext_accessValid {ptr : Word} {leaf off : Nat}
    (hal : ptr.toNat % 8 = 0) (hhi : ptr.toNat + 2048 ≤ 0x2800)
    (hlf : leaf < 64) (hoff8 : off % 8 = 0) (hoff : off ≤ 16) :
    accessValid (ptr + BitVec.ofNat 64 (32 * leaf) + BitVec.ofNat 64 off) 8 = true := by
  have hmem := mem_bytes_val
  rw [BitVec.add_assoc, bv_ofNat_add]
  apply accessValid_of_nat _ 8
  · rw [bv_add_small_toNat (by omega)]; omega
  · rw [bv_add_small_toNat (by omega)]; omega

theorem zeroExtend_ofNat8 (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hn]

theorem nodeLo0_seedNode_lo (a : BitVec 256) :
    nodeLo0 (seedNode (a.extractLsb' 0 128)) = a.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo0, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi, decide_true, Bool.true_and, Nat.zero_add, show i < 128 by omega, ↓reduceIte]

theorem nodeLo1_seedNode_lo (a : BitVec 256) :
    nodeLo1 (seedNode (a.extractLsb' 0 128)) = a.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo1, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi, decide_true, Bool.true_and, Nat.zero_add, show 64 + i < 128 by omega, ↓reduceIte]

theorem nodeLo0_seedNode_hi (a : BitVec 256) :
    nodeLo0 (seedNode (a.extractLsb' 128 128)) = a.extractLsb' 128 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo0, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi, decide_true, Bool.true_and, Nat.zero_add, show i < 128 by omega, ↓reduceIte]

theorem nodeLo1_seedNode_hi (a : BitVec 256) :
    nodeLo1 (seedNode (a.extractLsb' 128 128)) = a.extractLsb' 192 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo1, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi, decide_true, Bool.true_and, show 64 + i < 128 by omega, ↓reduceIte,
    show 128 + (64 + i) = 192 + i by omega]

theorem nodeHiBit_seedNode (lo : BitVec 128) : nodeHiBit (seedNode lo) = 0 := by
  simp [nodeHiBit, seedNode, nodeHi_mkNode]

theorem hiMaskOf_singleton (a : Node) : hiMaskOf [a] = nodeHiBit a := by
  simp [hiMaskOf]

theorem hiMaskOf_pair (a b : Node) : hiMaskOf [a, b] = nodeHiBit a + nodeHiBit b * 2 := by
  simp [hiMaskOf]

/-! ### `packHdr0` Lemmas (100% explicit `rw`, zero kernel blowup) -/

theorem packHdr0_bgsPrf (layer pair : Nat) (hl : layer < 16) (hp : pair < 4096) :
    ((257#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 pair <<< 16)) =
    packHdr0 TAG_PRF 1 layer pair 0 0 0 := by
  rw [show (257#64 : Word) = BitVec.ofNat 64 257 by rfl]
  have ha1 : 257 < 2 ^ 12 := by decide
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : 257 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 257 + layer * 2 ^ 12 ≤ 257 + 15 * 2 ^ 12 := by gcongr; omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : pair * 2 ^ 16 < 2 ^ 64 := by
    calc pair * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  unfold packHdr0
  rw [show TAG_PRF % 256 + 1 % 16 * 2 ^ 8 = 257 from rfl,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hp,
      show (0 % 32) * 2 ^ 28 = 0 from rfl, show (0 % 128) * 2 ^ 33 = 0 from rfl,
      show (0 % 2 ^ 24) * 2 ^ 40 = 0 from rfl]
  rfl

theorem packHdr0_bgsGuard (layer nodeIdx depth : Nat)
    (hl : layer < 16) (hni : nodeIdx < 4096) (hd : depth < 32) :
    (((768#64 ||| (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 nodeIdx <<< 16)) |||
      (BitVec.ofNat 64 depth <<< 28)) =
    packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer nodeIdx depth 0 0 := by
  rw [show (768#64 : Word) = BitVec.ofNat 64 768 by rfl]
  have ha1 : 768 < 2 ^ 12 := by decide
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : 768 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 768 + layer * 2 ^ 12 ≤ 768 + 15 * 2 ^ 12 := by gcongr; omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : nodeIdx * 2 ^ 16 < 2 ^ 64 := by
    calc nodeIdx * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : 768 + layer * 2 ^ 12 + nodeIdx * 2 ^ 16 < 2 ^ 28 := by
    calc 768 + layer * 2 ^ 12 + nodeIdx * 2 ^ 16
        ≤ 768 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 28 := by norm_num
  have hb3 : depth * 2 ^ 28 < 2 ^ 64 := by
    calc depth * 2 ^ 28 ≤ 31 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 + KIND_BGS_GUARD % 16 * 2 ^ 8 = 768 from rfl,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hni, Nat.mod_eq_of_lt hd,
      show (0 % 128) * 2 ^ 33 = 0 from rfl, show (0 % 2 ^ 24) * 2 ^ 40 = 0 from rfl]
  apply congrArg (BitVec.ofNat 64); omega

theorem packHdr0_bgsLeaf_none (layer leaf : Nat) (gEnd : Node)
    (hl : layer < 16) (hlf : leaf < 4096) :
    (((1024#64 ||| (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 (nodeHiBit gEnd) <<< 40)) =
    packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0 (hiMaskOf [gEnd]) := by
  have hbg : nodeHiBit gEnd < 2 := by unfold nodeHiBit; split <;> decide
  have hbg24 : nodeHiBit gEnd < 2 ^ 24 := lt_trans hbg (by decide)
  rw [show (1024#64 : Word) = BitVec.ofNat 64 1024 by rfl]
  have ha1 : 1024 < 2 ^ 12 := by decide
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : 1024 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 1024 + layer * 2 ^ 12 ≤ 1024 + 15 * 2 ^ 12 := by gcongr; omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : leaf * 2 ^ 16 < 2 ^ 64 := by
    calc leaf * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : 1024 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 40 := by
    calc 1024 + layer * 2 ^ 12 + leaf * 2 ^ 16
        ≤ 1024 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 40 := by norm_num
  have hb3 : nodeHiBit gEnd * 2 ^ 40 < 2 ^ 64 := by
    calc nodeHiBit gEnd * 2 ^ 40 ≤ 1 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  unfold packHdr0
  rw [hiMaskOf_singleton, show TAG_CIRCUIT % 256 + KIND_BGS_LEAF % 16 * 2 ^ 8 = 1024 from rfl,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero,
      Nat.mod_eq_of_lt hbg24]

theorem packHdr0_bgsLeaf_some (layer leaf : Nat) (gEnd nextNd : Node)
    (hl : layer < 16) (hlf : leaf < 4096) :
    ((((1024#64 ||| (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 (nodeHiBit gEnd) <<< 40)) |||
      (BitVec.ofNat 64 (nodeHiBit nextNd) <<< 41)) =
    packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0 (hiMaskOf [gEnd, nextNd]) := by
  have hbg : nodeHiBit gEnd < 2 := by unfold nodeHiBit; split <;> decide
  have hbn : nodeHiBit nextNd < 2 := by unfold nodeHiBit; split <;> decide
  have hhm : hiMaskOf [gEnd, nextNd] < 4 := by rw [hiMaskOf_pair]; omega
  have hhm24 : hiMaskOf [gEnd, nextNd] < 2 ^ 24 := lt_trans hhm (by decide)
  rw [show (1024#64 : Word) = BitVec.ofNat 64 1024 by rfl]
  have ha1 : 1024 < 2 ^ 12 := by decide
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : 1024 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 1024 + layer * 2 ^ 12 ≤ 1024 + 15 * 2 ^ 12 := by gcongr; omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : leaf * 2 ^ 16 < 2 ^ 64 := by
    calc leaf * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : 1024 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 40 := by
    calc 1024 + layer * 2 ^ 12 + leaf * 2 ^ 16
        ≤ 1024 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 40 := by norm_num
  have hb3 : nodeHiBit gEnd * 2 ^ 40 < 2 ^ 64 := by
    calc nodeHiBit gEnd * 2 ^ 40 ≤ 1 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  have ha4 : 1024 + layer * 2 ^ 12 + leaf * 2 ^ 16 + nodeHiBit gEnd * 2 ^ 40 < 2 ^ 41 := by
    calc 1024 + layer * 2 ^ 12 + leaf * 2 ^ 16 + nodeHiBit gEnd * 2 ^ 40
        ≤ 1024 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 1 * 2 ^ 40 := by gcongr <;> omega
      _ < 2 ^ 41 := by norm_num
  have hb4 : nodeHiBit nextNd * 2 ^ 41 < 2 ^ 64 := by
    calc nodeHiBit nextNd * 2 ^ 41 ≤ 1 * 2 ^ 41 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha4 (by decide) hb4]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 + KIND_BGS_LEAF % 16 * 2 ^ 8 = 1024 from rfl,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero,
      Nat.mod_eq_of_lt hhm24, hiMaskOf_pair]
  congr 1; ring

theorem packHdr0_bgsNode (layer nidx depth : Nat) (gL gR : Node)
    (hl : layer < 16) (hn : nidx < 4096) (hd : depth < 32) :
    (((((1280#64 ||| (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 nidx <<< 16)) |||
      (BitVec.ofNat 64 depth <<< 28)) |||
      (BitVec.ofNat 64 (nodeHiBit gL) <<< 40)) |||
      (BitVec.ofNat 64 (nodeHiBit gR) <<< 41)) =
    packHdr0 TAG_CIRCUIT KIND_BGS_NODE layer nidx depth 0 (hiMaskOf [gL, gR]) := by
  have hbl : nodeHiBit gL < 2 := by unfold nodeHiBit; split <;> decide
  have hbr : nodeHiBit gR < 2 := by unfold nodeHiBit; split <;> decide
  have hhm : hiMaskOf [gL, gR] < 4 := by rw [hiMaskOf_pair]; omega
  have hhm24 : hiMaskOf [gL, gR] < 2 ^ 24 := lt_trans hhm (by decide)
  rw [show (1280#64 : Word) = BitVec.ofNat 64 1280 by rfl]
  have ha1 : 1280 < 2 ^ 12 := by decide
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : 1280 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 1280 + layer * 2 ^ 12 ≤ 1280 + 15 * 2 ^ 12 := by gcongr; omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : nidx * 2 ^ 16 < 2 ^ 64 := by
    calc nidx * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : 1280 + layer * 2 ^ 12 + nidx * 2 ^ 16 < 2 ^ 28 := by
    calc 1280 + layer * 2 ^ 12 + nidx * 2 ^ 16
        ≤ 1280 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 28 := by norm_num
  have hb3 : depth * 2 ^ 28 < 2 ^ 64 := by
    calc depth * 2 ^ 28 ≤ 31 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  have ha4 : 1280 + layer * 2 ^ 12 + nidx * 2 ^ 16 + depth * 2 ^ 28 < 2 ^ 40 := by
    calc 1280 + layer * 2 ^ 12 + nidx * 2 ^ 16 + depth * 2 ^ 28
        ≤ 1280 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 := by gcongr <;> omega
      _ < 2 ^ 40 := by norm_num
  have hb4 : nodeHiBit gL * 2 ^ 40 < 2 ^ 64 := by
    calc nodeHiBit gL * 2 ^ 40 ≤ 1 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha4 (by decide) hb4]
  have ha5 : 1280 + layer * 2 ^ 12 + nidx * 2 ^ 16 + depth * 2 ^ 28 + nodeHiBit gL * 2 ^ 40 < 2 ^ 41 := by
    calc 1280 + layer * 2 ^ 12 + nidx * 2 ^ 16 + depth * 2 ^ 28 + nodeHiBit gL * 2 ^ 40
        ≤ 1280 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 + 1 * 2 ^ 40 := by gcongr <;> omega
      _ < 2 ^ 41 := by norm_num
  have hb5 : nodeHiBit gR * 2 ^ 41 < 2 ^ 64 := by
    calc nodeHiBit gR * 2 ^ 41 ≤ 1 * 2 ^ 41 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha5 (by decide) hb5]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 + KIND_BGS_NODE % 16 * 2 ^ 8 = 1280 from rfl,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hd,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero,
      Nat.mod_eq_of_lt hhm24, hiMaskOf_pair]
  congr 1; ring


/-! ============================================================================
    SECTION 2: Symbolic Basic Blocks of `bgs_build_owner`, `ecall_hash_*`, `bbo_call_edge`
    ============================================================================ -/

def ehzCode : List (BitVec 32) := AutoLayout.SG_CODE_ecall_hash_zero
def bceCode : List (BitVec 32) := AutoLayout.SG_CODE_bbo_call_edge

def ehzBlkZero : List (BitVec 32) := (ehzCode.drop 0).take 2
def ehzBlkRegs : List (BitVec 32) := (ehzCode.drop 2).take 5
def ehzBlkRedMove : List (BitVec 32) := (ehzCode.drop 10).take 1
def bceBlkPre : List (BitVec 32) := (bceCode.drop 0).take 11
def bceBlkChk : List (BitVec 32) := (bceCode.drop 12).take 2
def bceBlkSvPre : List (BitVec 32) := (bceCode.drop 14).take 3
def bceBlkSvPost : List (BitVec 32) := (bceCode.drop 18).take 1

shrincs_block ehzSymZero := symRun {} ehzBlkZero 0x1000#64 4
shrincs_block ehzSymRegs := symRun {} ehzBlkRegs 0x1000#64 8
shrincs_block ehzSymRedMove := symRun {} ehzBlkRedMove 0x1000#64 4
shrincs_block bceSymPre := symRun {} bceBlkPre 0x1000#64 16
shrincs_block bceSymChk := symRun {} bceBlkChk 0x1000#64 4
shrincs_block bceSymSvPre := symRun {} bceBlkSvPre 0x1000#64 6
shrincs_block bceSymSvPost := symRun {} bceBlkSvPost 0x1000#64 4

theorem ehzIndepZero : allPcIndep ehzBlkZero = true := rfl
theorem ehzIndepRegs : allPcIndep ehzBlkRegs = true := rfl
theorem ehzIndepRedMove : allPcIndep ehzBlkRedMove = true := rfl
theorem bceIndepPre : allPcIndep bceBlkPre = true := rfl
theorem bceIndepChk : allPcIndep bceBlkChk = true := rfl
theorem bceIndepSvPre : allPcIndep bceBlkSvPre = true := rfl
theorem bceIndepSvPost : allPcIndep bceBlkSvPost = true := rfl

theorem ehzPresZero : regFilePreserved [] ehzSymZero.res.st.regs = true := rfl
theorem ehzPresRegs : regFilePreserved [.x5, .x10, .x11, .x12] ehzSymRegs.res.st.regs = true := rfl
theorem ehzPresRedMove : regFilePreserved [.x10] ehzSymRedMove.res.st.regs = true := rfl
theorem bcePresPre : regFilePreserved [.x5, .x10, .x11, .x28] bceSymPre.res.st.regs = true := rfl
theorem bcePresChk : regFilePreserved [.x13] bceSymChk.res.st.regs = true := rfl
theorem bcePresSvPre : regFilePreserved [.x5] bceSymSvPre.res.st.regs = true := rfl
theorem bcePresSvPost : regFilePreserved [.x17] bceSymSvPost.res.st.regs = true := rfl

theorem ehzMemNilRegs : ehzSymRegs.res.st.mem = [] := rfl
theorem ehzMemNilRedMove : ehzSymRedMove.res.st.mem = [] := rfl
theorem bceMemNilPre : bceSymPre.res.st.mem = [] := rfl
theorem bceMemNilChk : bceSymChk.res.st.mem = [] := rfl
theorem bceMemNilSvPre : bceSymSvPre.res.st.mem = [] := rfl
theorem bceMemNilSvPost : bceSymSvPost.res.st.mem = [] := rfl

def bboBlkPrologue : List (BitVec 32) := (bboCodeLit.drop 0).take 10
def bboBlkParity : List (BitVec 32) := (bboCodeLit.drop 10).take 2
def bboBlkPrfA : List (BitVec 32) := (bboCodeLit.drop 12).take 13
def bboBlkPrfB : List (BitVec 32) := (bboCodeLit.drop 25).take 2
def bboBlkPrfPost : List (BitVec 32) := (bboCodeLit.drop 28).take 11
def bboBlkOdd : List (BitVec 32) := (bboCodeLit.drop 39).take 4
def bboBlkLgPre : List (BitVec 32) := (bboCodeLit.drop 43).take 12
def bboBlkLgChk : List (BitVec 32) := (bboCodeLit.drop 56).take 2
def bboBlkLgSvPre : List (BitVec 32) := (bboCodeLit.drop 58).take 2
def bboBlkLgSvPost : List (BitVec 32) := (bboCodeLit.drop 61).take 1
def bboBlkLfChk : List (BitVec 32) := (bboCodeLit.drop 63).take 1
def bboBlkLfPre : List (BitVec 32) := (bboCodeLit.drop 64).take 11
def bboBlkLfNext : List (BitVec 32) := (bboCodeLit.drop 75).take 14
def bboBlkLfRedPre : List (BitVec 32) := (bboCodeLit.drop 89).take 1
def bboBlkLfRedPost : List (BitVec 32) := (bboCodeLit.drop 91).take 2
def bboBlkClimbChk : List (BitVec 32) := (bboCodeLit.drop 93).take 2
def bboBlkClimbHdr : List (BitVec 32) := (bboCodeLit.drop 95).take 7
def bboBlkClimbSt : List (BitVec 32) := (bboCodeLit.drop 102).take 2
def bboBlkGlPreA : List (BitVec 32) := (bboCodeLit.drop 104).take 7
def bboBlkGlCall : List (BitVec 32) := (bboCodeLit.drop 111).take 1
def bboBlkGrStore : List (BitVec 32) := (bboCodeLit.drop 113).take 7
def bboBlkGrLoad : List (BitVec 32) := (bboCodeLit.drop 120).take 3
def bboBlkGrCall : List (BitVec 32) := (bboCodeLit.drop 123).take 1
def bboBlkNodeA : List (BitVec 32) := (bboCodeLit.drop 125).take 8
def bboBlkNodeB : List (BitVec 32) := (bboCodeLit.drop 133).take 12
def bboBlkNodeC : List (BitVec 32) := (bboCodeLit.drop 145).take 6
def bboBlkNodeRedPre : List (BitVec 32) := (bboCodeLit.drop 151).take 2
def bboBlkNodeRedPost : List (BitVec 32) := (bboCodeLit.drop 154).take 2
def bboBlkPush : List (BitVec 32) := (bboCodeLit.drop 156).take 9
def bboBlkEpi : List (BitVec 32) := (bboCodeLit.drop 165).take 8

shrincs_block bboSymPrologue := symRun {} bboBlkPrologue 0x1000#64 16
shrincs_block bboSymParity := symRun {} bboBlkParity 0x1000#64 4
shrincs_block bboSymPrfA := symRun {} bboBlkPrfA 0x1000#64 16
shrincs_block bboSymPrfB := symRun {} bboBlkPrfB 0x1000#64 4
shrincs_block bboSymPrfPost := symRun {} bboBlkPrfPost 0x1000#64 16
shrincs_block bboSymOdd := symRun {} bboBlkOdd 0x1000#64 8
shrincs_block bboSymLgPre := symRun {} bboBlkLgPre 0x1000#64 16
shrincs_block bboSymLgChk := symRun {} bboBlkLgChk 0x1000#64 8
shrincs_block bboSymLgSvPre := symRun {} bboBlkLgSvPre 0x1000#64 8
shrincs_block bboSymLgSvPost := symRun {} bboBlkLgSvPost 0x1000#64 8
shrincs_block bboSymLfChk := symRun {} bboBlkLfChk 0x1000#64 4
shrincs_block bboSymLfPre := symRun {} bboBlkLfPre 0x1000#64 16
shrincs_block bboSymLfNext := symRun {} bboBlkLfNext 0x1000#64 20
shrincs_block bboSymLfRedPre := symRun {} bboBlkLfRedPre 0x1000#64 4
shrincs_block bboSymLfRedPost := symRun {} bboBlkLfRedPost 0x1000#64 4
shrincs_block bboSymClimbChk := symRun {} bboBlkClimbChk 0x1000#64 8
shrincs_block bboSymClimbHdr := symRun {} bboBlkClimbHdr 0x1000#64 12
shrincs_block bboSymClimbSt := symRun {} bboBlkClimbSt 0x1000#64 8
shrincs_block bboSymGlPreA := symRun {} bboBlkGlPreA 0x1000#64 12
shrincs_block bboSymGlCall := symRun {} bboBlkGlCall 0x1000#64 4
shrincs_block bboSymGrStore := symRun {} bboBlkGrStore 0x1000#64 12
shrincs_block bboSymGrLoad := symRun {} bboBlkGrLoad 0x1000#64 8
shrincs_block bboSymGrCall := symRun {} bboBlkGrCall 0x1000#64 4
shrincs_block bboSymNodeA := symRun {} bboBlkNodeA 0x1000#64 12
shrincs_block bboSymNodeB := symRun {} bboBlkNodeB 0x1000#64 16
shrincs_block bboSymNodeC := symRun {} bboBlkNodeC 0x1000#64 10
shrincs_block bboSymNodeRedPre := symRun {} bboBlkNodeRedPre 0x1000#64 4
shrincs_block bboSymNodeRedPost := symRun {} bboBlkNodeRedPost 0x1000#64 4
shrincs_block bboSymPush := symRun {} bboBlkPush 0x1000#64 12
shrincs_block bboSymEpi := symRun {} bboBlkEpi 0x1000#64 12

theorem bboIndepPrologue : allPcIndep bboBlkPrologue = true := rfl
theorem bboIndepParity : allPcIndep bboBlkParity = true := rfl
theorem bboIndepPrfA : allPcIndep bboBlkPrfA = true := rfl
theorem bboIndepPrfB : allPcIndep bboBlkPrfB = true := rfl
theorem bboIndepPrfPost : allPcIndep bboBlkPrfPost = true := rfl
theorem bboIndepOdd : allPcIndep bboBlkOdd = true := rfl
theorem bboIndepLgPre : allPcIndep bboBlkLgPre = true := rfl
theorem bboIndepLgChk : allPcIndep bboBlkLgChk = true := rfl
theorem bboIndepLgSvPre : allPcIndep bboBlkLgSvPre = true := rfl
theorem bboIndepLgSvPost : allPcIndep bboBlkLgSvPost = true := rfl
theorem bboIndepLfChk : allPcIndep bboBlkLfChk = true := rfl
theorem bboIndepLfPre : allPcIndep bboBlkLfPre = true := rfl
theorem bboIndepLfNext : allPcIndep bboBlkLfNext = true := rfl
theorem bboIndepLfRedPre : allPcIndep bboBlkLfRedPre = true := rfl
theorem bboIndepLfRedPost : allPcIndep bboBlkLfRedPost = true := rfl
theorem bboIndepClimbChk : allPcIndep bboBlkClimbChk = true := rfl
theorem bboIndepClimbHdr : allPcIndep bboBlkClimbHdr = true := rfl
theorem bboIndepClimbSt : allPcIndep bboBlkClimbSt = true := rfl
theorem bboIndepGlPreA : allPcIndep bboBlkGlPreA = true := rfl
theorem bboIndepGlCall : allPcIndep bboBlkGlCall = true := rfl
theorem bboIndepGrStore : allPcIndep bboBlkGrStore = true := rfl
theorem bboIndepGrLoad : allPcIndep bboBlkGrLoad = true := rfl
theorem bboIndepGrCall : allPcIndep bboBlkGrCall = true := rfl
theorem bboIndepNodeA : allPcIndep bboBlkNodeA = true := rfl
theorem bboIndepNodeB : allPcIndep bboBlkNodeB = true := rfl
theorem bboIndepNodeC : allPcIndep bboBlkNodeC = true := rfl
theorem bboIndepNodeRedPre : allPcIndep bboBlkNodeRedPre = true := rfl
theorem bboIndepNodeRedPost : allPcIndep bboBlkNodeRedPost = true := rfl
theorem bboIndepPush : allPcIndep bboBlkPush = true := rfl
theorem bboIndepEpi : allPcIndep bboBlkEpi = true := rfl

theorem bboPresPrologue : regFilePreserved [.x2, .x22, .x23] bboSymPrologue.res.st.regs = true := rfl
theorem bboPresParity : regFilePreserved [.x5] bboSymParity.res.st.regs = true := rfl
theorem bboPresPrfA : regFilePreserved [.x5, .x6, .x7, .x28] bboSymPrfA.res.st.regs = true := rfl
theorem bboPresPrfB : regFilePreserved [] bboSymPrfB.res.st.regs = true := rfl
theorem bboPresPrfPost : regFilePreserved [.x6, .x7, .x14, .x15, .x28] bboSymPrfPost.res.st.regs = true := rfl
theorem bboPresOdd : regFilePreserved [.x6, .x14, .x15] bboSymOdd.res.st.regs = true := rfl
theorem bboPresLgPre : regFilePreserved [.x5, .x7, .x10, .x11, .x16] bboSymLgPre.res.st.regs = true := rfl
theorem bboPresLgChk : regFilePreserved [.x13] bboSymLgChk.res.st.regs = true := rfl
theorem bboPresLgSvPre : regFilePreserved [.x5] bboSymLgSvPre.res.st.regs = true := rfl
theorem bboPresLgSvPost : regFilePreserved [.x17] bboSymLgSvPost.res.st.regs = true := rfl
theorem bboPresLfChk : regFilePreserved [] bboSymLfChk.res.st.regs = true := rfl
theorem bboPresLfPre : regFilePreserved [.x5, .x6, .x7] bboSymLfPre.res.st.regs = true := rfl
theorem bboPresLfNext : regFilePreserved [.x5, .x7, .x28, .x29, .x30] bboSymLfNext.res.st.regs = true := rfl
theorem bboPresLfRedPre : regFilePreserved [.x13] bboSymLfRedPre.res.st.regs = true := rfl
theorem bboPresLfRedPost : regFilePreserved [.x24, .x25] bboSymLfRedPost.res.st.regs = true := rfl
theorem bboPresClimbChk : regFilePreserved [.x5] bboSymClimbChk.res.st.regs = true := rfl
theorem bboPresClimbHdr : regFilePreserved [.x5, .x26, .x27] bboSymClimbHdr.res.st.regs = true := rfl
theorem bboPresClimbSt : regFilePreserved [.x27] bboSymClimbSt.res.st.regs = true := rfl
theorem bboPresGlPreA : regFilePreserved [.x5, .x6, .x14, .x15, .x16] bboSymGlPreA.res.st.regs = true := rfl
theorem bboPresGlCall : regFilePreserved [.x7] bboSymGlCall.res.st.regs = true := rfl
theorem bboPresGrStore : regFilePreserved [.x5, .x6] bboSymGrStore.res.st.regs = true := rfl
theorem bboPresGrLoad : regFilePreserved [.x14, .x15, .x16] bboSymGrLoad.res.st.regs = true := rfl
theorem bboPresGrCall : regFilePreserved [.x7] bboSymGrCall.res.st.regs = true := rfl
theorem bboPresNodeA : regFilePreserved [.x6, .x7, .x25, .x28, .x29, .x30] bboSymNodeA.res.st.regs = true := rfl
theorem bboPresNodeB : regFilePreserved [.x5, .x6, .x7, .x30] bboSymNodeB.res.st.regs = true := rfl
theorem bboPresNodeC : regFilePreserved [] bboSymNodeC.res.st.regs = true := rfl
theorem bboPresNodeRedPre : regFilePreserved [.x13] bboSymNodeRedPre.res.st.regs = true := rfl
theorem bboPresNodeRedPost : regFilePreserved [.x24] bboSymNodeRedPost.res.st.regs = true := rfl
theorem bboPresPush : regFilePreserved [.x5, .x6, .x22] bboSymPush.res.st.regs = true := rfl
theorem bboPresEpi : regFilePreserved [.x1, .x2, .x22, .x23, .x24, .x25, .x26, .x27] bboSymEpi.res.st.regs = true := rfl

theorem bboMemNilParity : bboSymParity.res.st.mem = [] := rfl
theorem bboMemNilOdd : bboSymOdd.res.st.mem = [] := rfl
theorem bboMemNilLgPre : bboSymLgPre.res.st.mem = [] := rfl
theorem bboMemNilLgChk : bboSymLgChk.res.st.mem = [] := rfl
theorem bboMemNilLgSvPre : bboSymLgSvPre.res.st.mem = [] := rfl
theorem bboMemNilLgSvPost : bboSymLgSvPost.res.st.mem = [] := rfl
theorem bboMemNilLfChk : bboSymLfChk.res.st.mem = [] := rfl
theorem bboMemNilLfRedPre : bboSymLfRedPre.res.st.mem = [] := rfl
theorem bboMemNilLfRedPost : bboSymLfRedPost.res.st.mem = [] := rfl
theorem bboMemNilClimbChk : bboSymClimbChk.res.st.mem = [] := rfl
theorem bboMemNilClimbSt : bboSymClimbSt.res.st.mem = [] := rfl
theorem bboMemNilGlPreA : bboSymGlPreA.res.st.mem = [] := rfl
theorem bboMemNilGlCall : bboSymGlCall.res.st.mem = [] := rfl
theorem bboMemNilGrLoad : bboSymGrLoad.res.st.mem = [] := rfl
theorem bboMemNilGrCall : bboSymGrCall.res.st.mem = [] := rfl
theorem bboMemNilNodeA : bboSymNodeA.res.st.mem = [] := rfl
theorem bboMemNilNodeB : bboSymNodeB.res.st.mem = [] := rfl
theorem bboMemNilNodeRedPre : bboSymNodeRedPre.res.st.mem = [] := rfl
theorem bboMemNilNodeRedPost : bboSymNodeRedPost.res.st.mem = [] := rfl
theorem bboMemNilEpi : bboSymEpi.res.st.mem = [] := rfl

theorem ehzEcall   : ehzCode[7]? = some 0x00000073#32 := rfl
theorem bboRetCode : bboCodeLit[173]? = some 0x00008067#32 := rfl

theorem bboCallBegLeaf : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 62) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 63))).setPC
      AutoLayout.SG_PC_bgs_edge_guard) :=
  Steps.of_jal_ra_code codeAt_bgsBuildOwner_sign 62 0xe85ff0ef#32 _ rfl rfl _ _ rfl (by decide)

theorem bboCallBceLeft : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 112) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 113))).setPC
      AutoLayout.SG_PC_bbo_call_edge) :=
  Steps.of_jal_ra_code codeAt_bgsBuildOwner_sign 112 0xd71ff0ef#32 _ rfl rfl _ _ rfl (by decide)

theorem bboCallBceRight : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 124) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 125))).setPC
      AutoLayout.SG_PC_bbo_call_edge) :=
  Steps.of_jal_ra_code codeAt_bgsBuildOwner_sign 124 0xd41ff0ef#32 _ rfl rfl _ _ rfl (by decide)

theorem bboCallRedLeaf : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 90) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 91))).setPC
      AutoLayout.SG_PC_ecall_hash_red) :=
  Steps.of_jal_ra_code codeAt_bgsBuildOwner_sign 90 0xd4dff0ef#32 _ rfl rfl _ _ rfl (by decide)

theorem bboCallRedNode : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 153) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 154))).setPC
      AutoLayout.SG_PC_ecall_hash_red) :=
  Steps.of_jal_ra_code codeAt_bgsBuildOwner_sign 153 0xc51ff0ef#32 _ rfl rfl _ _ rfl (by decide)

theorem Steps.of_jal_reg {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (rd : Reg) (off : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL rd off)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hf : fetch image s = some (.base (.JAL rd off)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, hdec]
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_jalr0 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (rs1 : Reg)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JALR .x0 rs1 0#12)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 rs1 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, hdec]
  have hs : ordinaryStep s (.base (.JALR .x0 rs1 0#12)) =
      some (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private theorem getByte_eq_of_forall_mem {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  simp only [MachineState.getByte, h (alignToDword a)]

/-- `ecall_hash_nozero` (`SG_PC_ecall_hash_nozero`, `7` steps): executes `ecall` on `HBUF[0..64)`
    with `q.blocks = 1` and returns via `t5` (`x30`). -/
theorem ecallHashNozero_spec (q : Query) (hqb : q.blocks = 1) (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_ecall_hash_nozero)
    (hr30 : (s.getReg .x30).toNat % 2 = 0)
    (hq : mkQuery 1 le_rfl (fun j => s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j))) = q) :
    SimRun signImage s (hQuery q) 7
      (fun t ans cost =>
        t.pc = s.getReg .x30 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved [.x5, .x10, .x11, .x12] s t ∧
        MemEqOutside [(0x1200, 0x1220)] s t ∧
        cost = ⟨7, 6 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hcode : CodeAt signImage AutoLayout.SG_PC_ecall_hash_zero ehzCode :=
    AutoLayout.codeAt_SG_ecall_hash_zero
  have hsub : CodeAt signImage AutoLayout.SG_PC_ecall_hash_nozero ehzBlkRegs := by
    have h := CodeAt.sub hcode 2 5 (by decide)
    change CodeAt signImage (AutoLayout.SG_PC_ecall_hash_zero + BitVec.ofNat 64 (4 * 2)) ehzBlkRegs at h
    simpa [AutoLayout.SG_PC_ecall_hash_zero, AutoLayout.SG_PC_ecall_hash_nozero] using h
  have hst0 : Steps signImage s 5 5 (ehzSymRegs.res.st.toState s
      (ehzSymRegs.res.pc.eval s + (AutoLayout.SG_PC_ecall_hash_nozero - 0x1000#64))) :=
    Steps.of_eq (symRun_reloc ehzSymRegs ehzIndepRegs hsub s hpc
      (by simp only [Result.obligs, ehzSymRegs.res, Oblig.all])) rfl rfl
  set s1 := ehzSymRegs.res.st.toState s
    (ehzSymRegs.res.pc.eval s + (AutoLayout.SG_PC_ecall_hash_nozero - 0x1000#64))
  have hpc1 : s1.pc = AutoLayout.SG_PC_ecall_hash_zero + BitVec.ofNat 64 (4 * 7) := by
    simp only [s1, SymState.toState_pc, ehzSymRegs.res, E.eval]; decide
  have hr0 : RegsPreserved [.x5, .x10, .x11, .x12] s s1 := SymState.regsPreserved ehzPresRegs s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil ehzMemNilRegs s _
  have hx5  : s1.getReg .x5  = 0#64 := by simp [s1, ehzSymRegs.res, RegFile.get, E.eval]
  have hx10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, ehzSymRegs.res, RegFile.get, E.eval, ADDR_HBUF]
  have hx11 : s1.getReg .x11 = 64#64 := by simp [s1, ehzSymRegs.res, RegFile.get, E.eval]
  have hx12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, ehzSymRegs.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEcall : fetch signImage s1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 7 _ ehzEcall s1 hpc1, decode_ecall]
  have hvalid : hashArgumentsValid s1 = true :=
    hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hx10 hx11 hx12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s1 = q := by
    rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hx10 hx11 (by decide) (by decide), ← hq]
    apply mkQuery_congr; intro j _; rw [hm0]
  have hPre := SimRun.steps_then hst0 (SimRun.of_hash hfEcall hx5 hvalid hquery)
  have hPost : ∀ (u : MachineState) (ans : BitVec 256) (c1 : ExecCost),
      (∃ c', (u = writeHash s1 ans ∧
              c' = ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩) ∧
            c'.steps ≤ 1 ∧ c1 = (ExecCost.mk 5 5 0 0).add c') →
      c1.steps ≤ 5 + 1 →
      Steps signImage u 1 1 (u.setPC (u.getReg .x30 &&& ~~~1#64)) := by
    intro u ans c1 ⟨c', ⟨hu, _⟩, _, _⟩ _
    have hupc : u.pc = AutoLayout.SG_PC_ecall_hash_zero + BitVec.ofNat 64 (4 * 8) := by
      rw [hu, writeHash_pc, hpc1]; decide
    exact Steps.of_jalr0 hcode 8 0x000f0067#32 .x30 rfl rfl u hupc
  refine (SimRun.then_steps hPre hPost).conseq (m₂ := 7) (by omega) ?_
  rintro t ans cost ⟨u, c1, ⟨c', ⟨hu, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words s1 ans
  rw [hx12] at hw
  have hu30 : u.getReg .x30 = s.getReg .x30 := by
    rw [hu, writeHash_regsPreserved [] s1 ans .x30 (by simp), hr0 .x30 (by decide)]
  have hmem_wh : MemEqOutside [(0x1200, 0x1220)] s1 u := by
    rw [hu]; apply writeHash_memEqOutside
    intro k hk addr haddr heq
    have hout := haddr (0x1200, 0x1220) (by simp)
    rw [heq, hx12] at hout
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [ADDR_HOUT] at hout
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x30 &&& ~~~1#64 = _; rw [hu30]; exact bv_and_not1_even hr30
  · change u.getMem ADDR_HOUT = _; rw [hu]; exact hw.1
  · change u.getMem (ADDR_HOUT + 8#64) = _; rw [hu]; exact hw.2.1
  · change u.getMem (ADDR_HOUT + 16#64) = _; rw [hu]; exact hw.2.2.1
  · change u.getMem (ADDR_HOUT + 24#64) = _; rw [hu]; exact hw.2.2.2
  · have hru : RegsPreserved [.x5, .x10, .x11, .x12] s u :=
      hr0.trans (c := [.x5, .x10, .x11, .x12]) (by rw [hu]; exact writeHash_regsPreserved [] s1 ans)
        (fun _ h => h) (by simp)
    exact hru.trans (c := [.x5, .x10, .x11, .x12]) (setPC_regsPreserved [] u _) (fun _ h => h) (by simp)
  · intro a ha; change u.getMem a = _; rw [hmem_wh a ha, hm0]
  · simp only [ExecCost.add, hqb, Nat.mul_one, ORACLE_QUERY_RISCV_CYCLES]

/-- `ecall_hash_zero` (`SG_PC_ecall_hash_zero`, `9` steps): zeroes `48(t1), 56(t1)` (`t1 = ADDR_HBUF`)
    and executes `ecall_hash_nozero`, returning via `t5` (`x30`). -/
theorem ecallHashZero_spec (q : Query) (hqb : q.blocks = 1) (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_ecall_hash_zero)
    (hx6 : s.getReg .x6 = ADDR_HBUF)
    (hr30 : (s.getReg .x30).toNat % 2 = 0)
    (hq : mkQuery 1 le_rfl (fun j => if j < 6 then s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) else 0#64) = q) :
    SimRun signImage s (hQuery q) 9
      (fun t ans cost =>
        t.pc = s.getReg .x30 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved [.x5, .x10, .x11, .x12] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        cost = ⟨9, 8 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hcode : CodeAt signImage AutoLayout.SG_PC_ecall_hash_zero ehzCode :=
    AutoLayout.codeAt_SG_ecall_hash_zero
  have hsub : CodeAt signImage AutoLayout.SG_PC_ecall_hash_zero ehzBlkZero := by
    have h := CodeAt.sub hcode 0 2 (by decide)
    change CodeAt signImage (AutoLayout.SG_PC_ecall_hash_zero + BitVec.ofNat 64 (4 * 0)) ehzBlkZero at h
    simpa using h
  have hobl : ehzSymZero.res.obligs s := by
    simp only [Result.obligs, ehzSymZero.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx6, ADDR_HBUF]
    decide
  have hst0 : Steps signImage s 2 2 (ehzSymZero.res.st.toState s
      (ehzSymZero.res.pc.eval s + (AutoLayout.SG_PC_ecall_hash_zero - 0x1000#64))) :=
    Steps.of_eq (symRun_reloc ehzSymZero ehzIndepZero hsub s hpc hobl) rfl rfl
  set s1 := ehzSymZero.res.st.toState s
    (ehzSymZero.res.pc.eval s + (AutoLayout.SG_PC_ecall_hash_zero - 0x1000#64))
  have hpc1 : s1.pc = AutoLayout.SG_PC_ecall_hash_nozero := by
    simp only [s1, SymState.toState_pc, ehzSymZero.res, E.eval]; decide
  have hr0 : RegsPreserved [] s s1 := SymState.regsPreserved ehzPresZero s _
  have hs1_30 : (s1.getReg .x30).toNat % 2 = 0 := by rw [hr0 .x30 (by decide)]; exact hr30
  have hmem0 : MemEqOutside [(0x1000, 0x1040)] s s1 := by
    intro a ha
    have hout := ha (0x1000, 0x1040) (by simp)
    have h48 : a ≠ ADDR_HBUF + 48#64 := by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout
    have h56 : a ≠ ADDR_HBUF + 56#64 := by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout
    simp only [s1, SymState.toState_getMem, ehzSymZero.res, memEval, Addr.eval, E.eval, hx6]
    rw [if_neg h56, if_neg h48]
  have hq1 : mkQuery 1 le_rfl (fun j => s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j))) = q := by
    rw [← hq]; apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [s1, SymState.toState_getMem, ehzSymZero.res, memEval, Addr.eval, E.eval, hx6, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide)]; rfl
    · simp only [s1, SymState.toState_getMem, ehzSymZero.res, memEval, Addr.eval, E.eval, hx6, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide)]; rfl
    · simp only [s1, SymState.toState_getMem, ehzSymZero.res, memEval, Addr.eval, E.eval, hx6, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide)]; rfl
    · simp only [s1, SymState.toState_getMem, ehzSymZero.res, memEval, Addr.eval, E.eval, hx6, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide)]; rfl
    · simp only [s1, SymState.toState_getMem, ehzSymZero.res, memEval, Addr.eval, E.eval, hx6, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide)]; rfl
    · simp only [s1, SymState.toState_getMem, ehzSymZero.res, memEval, Addr.eval, E.eval, hx6, ADDR_HBUF]
      rw [if_neg (by decide), if_neg (by decide)]; rfl
    · simp only [s1, SymState.toState_getMem, ehzSymZero.res, memEval, Addr.eval, E.eval, hx6, ADDR_HBUF]
      rw [if_neg (by decide), if_pos (by decide)]; rfl
    · simp only [s1, SymState.toState_getMem, ehzSymZero.res, memEval, Addr.eval, E.eval, hx6, ADDR_HBUF]
      rw [if_pos (by decide)]; rfl
  refine (SimRun.steps_then hst0 (ecallHashNozero_spec q hqb s1 hpc1 hs1_30 hq1)).conseq (m₂ := 9)
    (by omega) ?_
  rintro t ans cost ⟨c', ⟨htpc, hw0, hw8, hw16, hw24, hrt, hmt, rfl⟩, _, rfl⟩ _
  refine ⟨by rw [htpc, hr0 .x30 (by decide)], hw0, hw8, hw16, hw24,
    hr0.trans (c := [.x5, .x10, .x11, .x12]) hrt (by simp) (fun _ h => h),
    fun a ha => by
      rw [hmt a (fun r hr => by simp at hr; subst hr; exact ha (0x1200, 0x1220) (by simp)),
          hmem0 a (fun r hr => by simp at hr; subst hr; exact ha (0x1000, 0x1040) (by simp))], ?_⟩
  simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]

theorem bboLbuAt (idx : Nat) (w : BitVec 32) (rd rs1 : Reg) (off : BitVec 12)
    (hw : bboCodeLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.LBU rd rs1 off)))
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * idx))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps signImage s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC
        (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * (idx + 1)))) := by
  have hf : fetch signImage s = some (.base (.LBU rd rs1 off)) := by
    rw [CodeAt.fetch_at codeAt_bgsBuildOwner_sign idx w hw s hpc, hdec]
  have hst := Steps.of_lbu hf hv
  have hpc' : s.pc + 4#64 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * idx) + 4#64 = BitVec.ofNat 64 (4 * (idx + 1)) by
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, bv_ofNat_add]; congr 1]
  rwa [hpc'] at hst


/-! ============================================================================
    SECTION 3: Prologue, Epilogue, Push, Even PRF, and Odd Seed Specs
    ============================================================================ -/

theorem bboPrologue_spec (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x8080 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ t : MachineState,
      Steps signImage s 10 10 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10) ∧
      t.getReg .x2 = s.getReg .x2 + 0xffffffffffffffb0#64 ∧
      t.getReg .x22 = 0#64 ∧
      t.getReg .x23 = 32#64 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64) = s.getReg .x1 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64 + 8#64) = s.getReg .x22 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64 + 16#64) = s.getReg .x23 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64 + 24#64) = s.getReg .x24 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64 + 32#64) = s.getReg .x25 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64 + 40#64) = s.getReg .x26 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64 + 48#64) = s.getReg .x27 ∧
      RegsPreserved [.x2, .x22, .x23] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 80, (s.getReg .x2).toNat)] s t := by
  set sp0 := s.getReg .x2
  set sp1 := sp0 + 0xffffffffffffffb0#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 80 := bv_add_neg80_toNat (by omega)
  have hmem := mem_bytes_val
  have hsub : CodeAt signImage SG_PC_bgs_build_owner bboBlkPrologue := by
    simpa [bboBlkPrologue] using CodeAt.sub codeAt_bgsBuildOwner_sign 0 10 (by rw [bboCode_len]; omega)
  have hobl : bboSymPrologue.res.obligs s := by
    dsimp only [Result.obligs, bboSymPrologue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 48) rfl (by omega)
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 40) rfl (by omega)
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 32) rfl (by omega)
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 24) rfl (by omega)
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 16) rfl (by omega)
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 8)  rfl (by omega)
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 0)  rfl (by omega)
  have hst := symRun_reloc bboSymPrologue bboIndepPrologue hsub s hpc hobl
  set t := bboSymPrologue.res.st.toState s
    (bboSymPrologue.res.pc.eval s + (SG_PC_bgs_build_owner - 0x1000#64))
  have hadd_ne : ∀ c1 c2 : Word, c1 ≠ c2 → sp0 + c1 ≠ sp0 + c2 := by
    intro c1 c2 hne heq
    have h := congrArg (fun x => x - sp0) heq
    rw [BitVec.add_comm sp0 c1, BitVec.add_comm sp0 c2, BitVec.add_sub_cancel, BitVec.add_sub_cancel] at h
    exact hne h
  have hslot_eq : ∀ off : Nat, sp0 + 0xffffffffffffffb0#64 + BitVec.ofNat 64 off =
      sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 off) := fun _ => BitVec.add_assoc _ _ _
  refine ⟨t, hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved bboPresPrologue s _, ?_⟩
  · dsimp only [t]; rw [SymState.toState_pc]; dsimp only [bboSymPrologue.res, E.eval]; decide
  · dsimp only [t]; rw [SymState.toState_getReg]; dsimp only [bboSymPrologue.res, RegFile.get, E.eval, BinOp.eval]
  · dsimp only [t]; rw [SymState.toState_getReg]; dsimp only [bboSymPrologue.res, RegFile.get, E.eval]
  · dsimp only [t]; rw [SymState.toState_getReg]; dsimp only [bboSymPrologue.res, RegFile.get, E.eval]
  · dsimp only [t]; rw [SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change sp0 + 0xffffffffffffffb0#64 ≠ sp0 + 0xffffffffffffffe0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + 0xffffffffffffffb0#64 ≠ sp0 + 0xffffffffffffffd8#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + 0xffffffffffffffb0#64 ≠ sp0 + 0xffffffffffffffd0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + 0xffffffffffffffb0#64 ≠ sp0 + 0xffffffffffffffc8#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + 0xffffffffffffffb0#64 ≠ sp0 + 0xffffffffffffffc0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + 0xffffffffffffffb0#64 ≠ sp0 + 0xffffffffffffffb8#64; exact hadd_ne _ _ (by decide)),
        if_pos (by change sp0 + 0xffffffffffffffb0#64 = sp0 + 0xffffffffffffffb0#64; rfl)]; rfl
  · dsimp only [t]; rw [hslot_eq 8, SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change sp0 + (0xffffffffffffffb0#64 + 8#64) ≠ sp0 + 0xffffffffffffffe0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 8#64) ≠ sp0 + 0xffffffffffffffd8#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 8#64) ≠ sp0 + 0xffffffffffffffd0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 8#64) ≠ sp0 + 0xffffffffffffffc8#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 8#64) ≠ sp0 + 0xffffffffffffffc0#64; exact hadd_ne _ _ (by decide)),
        if_pos (by change sp0 + (0xffffffffffffffb0#64 + 8#64) = sp0 + 0xffffffffffffffb8#64; rfl)]; rfl
  · dsimp only [t]; rw [hslot_eq 16, SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change sp0 + (0xffffffffffffffb0#64 + 16#64) ≠ sp0 + 0xffffffffffffffe0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 16#64) ≠ sp0 + 0xffffffffffffffd8#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 16#64) ≠ sp0 + 0xffffffffffffffd0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 16#64) ≠ sp0 + 0xffffffffffffffc8#64; exact hadd_ne _ _ (by decide)),
        if_pos (by change sp0 + (0xffffffffffffffb0#64 + 16#64) = sp0 + 0xffffffffffffffc0#64; rfl)]; rfl
  · dsimp only [t]; rw [hslot_eq 24, SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change sp0 + (0xffffffffffffffb0#64 + 24#64) ≠ sp0 + 0xffffffffffffffe0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 24#64) ≠ sp0 + 0xffffffffffffffd8#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 24#64) ≠ sp0 + 0xffffffffffffffd0#64; exact hadd_ne _ _ (by decide)),
        if_pos (by change sp0 + (0xffffffffffffffb0#64 + 24#64) = sp0 + 0xffffffffffffffc8#64; rfl)]; rfl
  · dsimp only [t]; rw [hslot_eq 32, SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change sp0 + (0xffffffffffffffb0#64 + 32#64) ≠ sp0 + 0xffffffffffffffe0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 32#64) ≠ sp0 + 0xffffffffffffffd8#64; exact hadd_ne _ _ (by decide)),
        if_pos (by change sp0 + (0xffffffffffffffb0#64 + 32#64) = sp0 + 0xffffffffffffffd0#64; rfl)]; rfl
  · dsimp only [t]; rw [hslot_eq 40, SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change sp0 + (0xffffffffffffffb0#64 + 40#64) ≠ sp0 + 0xffffffffffffffe0#64; exact hadd_ne _ _ (by decide)),
        if_pos (by change sp0 + (0xffffffffffffffb0#64 + 40#64) = sp0 + 0xffffffffffffffd8#64; rfl)]; rfl
  · dsimp only [t]; rw [hslot_eq 48, SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_pos (by change sp0 + (0xffffffffffffffb0#64 + 48#64) = sp0 + 0xffffffffffffffe0#64; rfl)]; rfl
  · intro a ha
    have hout := ha (sp0.toNat - 80, sp0.toNat) (by simp)
    have hne_a : ∀ off : Nat, off ≤ 48 → a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 off) := by
      intro off hoff heq
      rw [← BitVec.add_assoc] at heq
      have h := congrArg BitVec.toNat heq
      change a.toNat = (sp1 + BitVec.ofNat 64 off).toNat at h
      rw [bv_add_small_toNat (by omega)] at h; omega
    dsimp only [t]; rw [SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 48); exact hne_a 48 (by omega)),
        if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 40); exact hne_a 40 (by omega)),
        if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 32); exact hne_a 32 (by omega)),
        if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 24); exact hne_a 24 (by omega)),
        if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 16); exact hne_a 16 (by omega)),
        if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 8);  exact hne_a 8  (by omega)),
        if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 0);  exact hne_a 0  (by omega))]


theorem bboEpi_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x8080 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 165))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffb0#64) :
    ∃ t : MachineState,
      Steps signImage s 9 9 t ∧
      t.pc = s.getMem (sp0 + 0xffffffffffffffb0#64) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (sp0 + 0xffffffffffffffb0#64) ∧
      t.getReg .x2 = sp0 ∧
      t.getReg .x22 = s.getMem (sp0 + 0xffffffffffffffb0#64 + 8#64) ∧
      t.getReg .x23 = s.getMem (sp0 + 0xffffffffffffffb0#64 + 16#64) ∧
      t.getReg .x24 = s.getMem (sp0 + 0xffffffffffffffb0#64 + 24#64) ∧
      t.getReg .x25 = s.getMem (sp0 + 0xffffffffffffffb0#64 + 32#64) ∧
      t.getReg .x26 = s.getMem (sp0 + 0xffffffffffffffb0#64 + 40#64) ∧
      t.getReg .x27 = s.getMem (sp0 + 0xffffffffffffffb0#64 + 48#64) ∧
      RegsPreserved [.x1, .x2, .x22, .x23, .x24, .x25, .x26, .x27] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  set sp1 := sp0 + 0xffffffffffffffb0#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 80 := bv_add_neg80_toNat (by omega)
  have hsp1_al : sp1.toNat % 8 = 0 := by omega
  have hsp1_hi : sp1.toNat + 80 ≤ MEMORY_BYTES := by omega
  have hsub : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 165)) bboBlkEpi :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 165 8 (by rw [bboCode_len]; omega)
  have hobl : bboSymEpi.res.obligs s := by
    dsimp only [Result.obligs, bboSymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    rw [hsp]
    refine ⟨stack80_accessValid hsp1_al hsp1_hi (off := 48) rfl (by omega),
      stack80_accessValid hsp1_al hsp1_hi (off := 40) rfl (by omega),
      stack80_accessValid hsp1_al hsp1_hi (off := 32) rfl (by omega),
      stack80_accessValid hsp1_al hsp1_hi (off := 24) rfl (by omega),
      stack80_accessValid hsp1_al hsp1_hi (off := 16) rfl (by omega),
      stack80_accessValid hsp1_al hsp1_hi (off := 8)  rfl (by omega),
      by simpa using stack80_accessValid hsp1_al hsp1_hi (off := 0) rfl (by omega)⟩
  have hst0 := symRun_reloc bboSymEpi bboIndepEpi hsub s hpc hobl
  set s1 := bboSymEpi.res.st.toState s
    (bboSymEpi.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 165) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 173) := by
    dsimp only [s1]; rw [SymState.toState_pc]; dsimp only [bboSymEpi.res, E.eval]; decide
  have hst1 := Steps.of_ret codeAt_bgsBuildOwner_sign 173 bboRetCode s1 hpc1
  have hr0 : RegsPreserved [.x1, .x2, .x22, .x23, .x24, .x25, .x26, .x27] s s1 :=
    SymState.regsPreserved bboPresEpi s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilEpi s _
  have hs1_1 : s1.getReg .x1 = s.getMem sp1 := by
    dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval]; rw [hsp]
  have hs1_2 : s1.getReg .x2 = sp0 := by
    dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]
    rw [hsp]; exact bv_neg80_add80 sp0
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hs1_1],
    by rw [MachineState.getReg_setPC, hs1_1],
    by rw [MachineState.getReg_setPC, hs1_2],
    by rw [MachineState.getReg_setPC]; dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp],
    by rw [MachineState.getReg_setPC]; dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp],
    by rw [MachineState.getReg_setPC]; dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp],
    by rw [MachineState.getReg_setPC]; dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp],
    by rw [MachineState.getReg_setPC]; dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp],
    by rw [MachineState.getReg_setPC]; dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp],
    hr0.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp),
    fun a => by rw [MachineState.getMem_setPC, hm0 a]⟩

/-- When at `bbo_climb` (`[93]`) with even `s9` (`idx % 2 = 0`), branches to `bbo_push` (`[156]`),
    stores `(a4, a5, a6)` to `TSTACK[s8]`, increments `s6`, and branches to `[10]` if `s6 + 1 < 32`
    or falls through to `[165]` if `s6 + 1 = 32`. -/
theorem bboPush_spec (slot leaf nidx : Nat) (nd : Node)
    (hslot : slot < 8) (hlf : leaf < 32) (hn : nidx < 32) (heven : nidx % 2 = 0)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs7 : s.getReg .x23 = 32#64)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 slot)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 nidx)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ t : MachineState,
      Steps signImage s 11 11 t ∧
      t.pc = (if leaf + 1 < 32
              then SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10)
              else SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 165)) ∧
      t.getReg .x22 = BitVec.ofNat 64 (leaf + 1) ∧
      TStackSlot t slot nd ∧
      RegsPreserved [.x5, .x6, .x22] s t ∧
      MemEqOutside [(0x1600 + 32 * slot, 0x1600 + 32 * slot + 24)] s t := by
  have hsubChk : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93)) bboBlkClimbChk :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 93 2 (by rw [bboCode_len]; omega)
  have hsubPush : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 156)) bboBlkPush :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 156 9 (by rw [bboCode_len]; omega)
  have hoblChk : bboSymClimbChk.res.obligs s := by
    simp only [Result.obligs, bboSymClimbChk.res, Oblig.all]
  have hst0 := symRun_reloc bboSymClimbChk bboIndepClimbChk hsubChk s hpc hoblChk
  set s1 := bboSymClimbChk.res.st.toState s
    (bboSymClimbChk.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 156) := by
    simp only [s1, SymState.toState_pc, bboSymClimbChk.res, E.eval, CmpOp.eval, BinOp.eval, hs9]
    rw [bv_and1_eq_mod2 (by omega), heven]; decide
  have hr0 : RegsPreserved [.x5] s s1 := SymState.regsPreserved bboPresClimbChk s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilClimbChk s _
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hr0 .x22 (by decide), hs6]
  have hs1_23 : s1.getReg .x23 = 32#64 := by rw [hr0 .x23 (by decide), hs7]
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 slot := by rw [hr0 .x24 (by decide), hs8]
  have hs1_14 : s1.getReg .x14 = nodeLo0 nd := by rw [hr0 .x14 (by decide), ha4]
  have hs1_15 : s1.getReg .x15 = nodeLo1 nd := by rw [hr0 .x15 (by decide), ha5]
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) := by rw [hr0 .x16 (by decide), ha6]
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hts_slot_eq : ∀ off : Nat,
      (BitVec.ofNat 64 slot <<< 5) + (ADDR_TSTACK + BitVec.ofNat 64 off) =
      ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + off) := by
    intro off
    rw [bv_ofNat_shl, BitVec.add_comm, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), bv_ofNat_add]
    congr 2; omega
  have hts0 : (BitVec.ofNat 64 slot <<< 5) + 5632#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * slot) := by
    simpa [ADDR_TSTACK] using hts_slot_eq 0
  have hts8 : (BitVec.ofNat 64 slot <<< 5) + 5640#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + 8) := by
    simpa [ADDR_TSTACK] using hts_slot_eq 8
  have hts16 : (BitVec.ofNat 64 slot <<< 5) + 5648#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + 16) := by
    simpa [ADDR_TSTACK] using hts_slot_eq 16
  have hts_toNat : ADDR_TSTACK.toNat = 0x1600 := rfl
  have hoblPush : bboSymPush.res.obligs s1 := by
    simp only [Result.obligs, bboSymPush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs1_24, hsh5, hts0, hts8, hts16]
    refine ⟨?_, ?_, ?_⟩
    · simpa [BitVec.add_assoc, bv_ofNat_add] using tstack_accessValid hslot (off := 16) rfl (by omega)
    · simpa [BitVec.add_assoc, bv_ofNat_add] using tstack_accessValid hslot (off := 8)  rfl (by omega)
    · simpa [BitVec.add_assoc, bv_ofNat_add] using tstack_accessValid hslot (off := 0)  rfl (by omega)
  have hst1 := symRun_reloc bboSymPush bboIndepPush hsubPush s1 hpc1 hoblPush
  set t := bboSymPush.res.st.toState s1
    (bboSymPush.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 156) - 0x1000#64))
  have hr1 : RegsPreserved [.x5, .x6, .x22] s1 t := SymState.regsPreserved bboPresPush s1 _
  have hlt_slt : BitVec.slt (BitVec.ofNat 64 leaf + 1#64) 32#64 = decide (leaf + 1 < 32) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, show (32#64 : Word) = BitVec.ofNat 64 32 by rfl,
        bv_ofNat_add, bv_ofNat_slt_small (by omega) (by omega)]
  have hne_off : ∀ o1 o2 : Nat, o1 ≤ 16 → o2 ≤ 16 → o1 ≠ o2 →
      ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + o1) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + o2) := by
    intro o1 o2 h1 h2 hne heq
    have h := congrArg BitVec.toNat heq
    rw [bv_add_small_toNat (by omega), bv_add_small_toNat (by omega)] at h; omega
  refine ⟨t, Steps.of_eq (hst0.trans hst1) rfl rfl, ?_, ?_, ?_,
    hr0.trans hr1 (by decide) (fun _ h => h), ?_⟩
  · simp only [t, SymState.toState_pc, bboSymPush.res, E.eval, CmpOp.eval, BinOp.eval,
      hs1_22, hs1_23, hlt_slt]
    by_cases hlt : leaf + 1 < 32
    · simp only [hlt, decide_true, ↓reduceIte]; decide
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [t, SymState.toState_getReg, bboSymPush.res, RegFile.get, E.eval, BinOp.eval, hs1_22]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
  · refine ⟨?_, ?_, ?_⟩
    · simp only [t, SymState.toState_getMem, bboSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1_24, hs1_14, hsh5, hts0, hts8, hts16]
      rw [if_neg (by simpa using hne_off 0 16 (by omega) (by omega) (by omega)),
          if_neg (by simpa using hne_off 0 8  (by omega) (by omega) (by omega)), if_pos trivial]
    · simp only [t, SymState.toState_getMem, bboSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1_24, hs1_15, hsh5, hts8, hts16]
      rw [if_neg (hne_off 8 16 (by omega) (by omega) (by omega)), if_pos trivial]
    · simp only [t, SymState.toState_getMem, bboSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1_24, hs1_16, hsh5, hts16]
      rw [if_pos trivial]
  · intro a ha
    have hout := ha (0x1600 + 32 * slot, 0x1600 + 32 * slot + 24) (by simp)
    have hne_a : ∀ off : Nat, off ≤ 16 → a ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + off) := by
      intro off hoff heq
      have h := congrArg BitVec.toNat heq
      rw [bv_add_small_toNat (by omega)] at h; omega
    rw [← hm0 a]
    simp only [t, SymState.toState_getMem, bboSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs1_24, hsh5, hts0, hts8, hts16]
    rw [if_neg (hne_a 16 (by omega)), if_neg (hne_a 8 (by omega)), if_neg (by simpa using hne_a 0 (by omega))]

/-- Even leaf (`s6 = 2 * pair`): queries `wireBgsPrf pos 0 layer owner pair skSeed`,
    puts `s0 = seedNode (ans[0..127])` in `(a4, a5)`, stores `s1 = seedNode (ans[128..255])` in `ODD_SEED`,
    and jumps to `bbo_seed_ok` (`[50]`). -/
theorem bboEvenPrf_spec (skSeed : BitVec 128) (pos layer owner pair : Nat)
    (hl : layer < 16) (hp : pair < 32)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 (2 * pair))
    (hsk : SkSeedAt s skSeed) :
    SimRun signImage s (hQuery (wireBgsPrf pos 0 layer owner pair skSeed)) 38
      (fun t ans cost =>
        let s0 := seedNode (ans.extractLsb' 0 128)
        let s1 := seedNode (ans.extractLsb' 128 128)
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 43) ∧
        t.getReg .x14 = nodeLo0 s0 ∧
        t.getReg .x15 = nodeLo1 s0 ∧
        t.getMem ADDR_ODD_SEED = nodeLo0 s1 ∧
        t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 s1 ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28, .x30] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
        cost = ⟨38, 167, 1, 1⟩) := by
  have hsubPar : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10)) bboBlkParity :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 10 2 (by rw [bboCode_len]; omega)
  have hsubA : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 12)) bboBlkPrfA :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 12 13 (by rw [bboCode_len]; omega)
  have hsubB : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 25)) bboBlkPrfB :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 25 2 (by rw [bboCode_len]; omega)
  have hsubPost : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 28)) bboBlkPrfPost :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 28 11 (by rw [bboCode_len]; omega)
  -- 1. [10..11] parity check (even -> fall through to [12])
  have hst0 : Steps signImage s 2 2 (bboSymParity.res.st.toState s
      (bboSymParity.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10) - 0x1000#64))) :=
    Steps.of_eq (symRun_reloc bboSymParity bboIndepParity hsubPar s hpc
      (by simp only [Result.obligs, bboSymParity.res, Oblig.all])) rfl rfl
  set s1 := bboSymParity.res.st.toState s
    (bboSymParity.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 12) := by
    simp only [s1, SymState.toState_pc, bboSymParity.res, E.eval, CmpOp.eval, BinOp.eval, hs6]
    rw [bv_and1_eq_mod2 (by omega), show (2 * pair) % 2 = 0 by omega]; decide
  have hr0 : RegsPreserved [.x5] s s1 := SymState.regsPreserved bboPresParity s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilParity s _
  have hs1_8  : s1.getReg .x8  = BitVec.ofNat 64 layer := by rw [hr0 .x8 (by decide), hs0]
  have hs1_9  : s1.getReg .x9  = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hr0 .x9 (by decide), hs1]
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 (2 * pair) := by rw [hr0 .x22 (by decide), hs6]
  -- 2. [12..24] PrfA: HBUF[0..24]
  have hstA : Steps signImage s1 13 13 (bboSymPrfA.res.st.toState s1
      (bboSymPrfA.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 12) - 0x1000#64))) :=
    Steps.of_eq (symRun_reloc bboSymPrfA bboIndepPrfA hsubA s1 hpc1
      (by simp only [Result.obligs, bboSymPrfA.res, Oblig.all])) rfl rfl
  set s2 := bboSymPrfA.res.st.toState s1
    (bboSymPrfA.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
  have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 25) := by
    dsimp only [s2]; rw [SymState.toState_pc]; dsimp only [bboSymPrfA.res, E.eval]; decide
  have hrA : RegsPreserved [.x5, .x6, .x7, .x28] s1 s2 := SymState.regsPreserved bboPresPrfA s1 _
  have hs2_x6 : s2.getReg .x6 = ADDR_HBUF := by
    dsimp only [s2]; rw [SymState.toState_getReg]; dsimp only [bboSymPrfA.res, RegFile.get, E.eval]; rfl
  have h1  : (1#64 : Word).toNat % 64 = 1 := rfl
  have h12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have h16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have hs2_m0 : s2.getMem ADDR_HBUF = packHdr0 TAG_PRF 1 layer pair 0 0 0 := by
    dsimp only [s2]; rw [SymState.toState_getMem]; simp only [bboSymPrfA.res, memEval, Addr.eval, ADDR_HBUF, BitVec.reduceEq, ↓reduceIte]
    dsimp only [E.eval, BinOp.eval]
    rw [hs1_8, hs1_22, h1, h12, h16, bv_ofNat_shr_small (by omega), show (2 * pair) / 2 ^ 1 = pair by omega]
    exact packHdr0_bgsPrf layer pair hl (by omega)
  have hs2_m8 : s2.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    dsimp only [s2]; rw [SymState.toState_getMem]; simp only [bboSymPrfA.res, memEval, Addr.eval, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
    dsimp only [E.eval]; exact hs1_9
  have hs2_m16 : s2.getMem (ADDR_HBUF + 16#64) = skSeed.extractLsb' 0 64 := by
    dsimp only [s2]; rw [SymState.toState_getMem]; simp only [bboSymPrfA.res, memEval, Addr.eval, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
    dsimp only [E.eval]; rw [hm0]; exact hsk.1
  have hs2_m24 : s2.getMem (ADDR_HBUF + 24#64) = skSeed.extractLsb' 64 64 := by
    dsimp only [s2]; rw [SymState.toState_getMem]; simp only [bboSymPrfA.res, memEval, Addr.eval, ADDR_HBUF, BitVec.reduceAdd, ↓reduceIte]
    dsimp only [E.eval]; rw [hm0]; exact hsk.2
  have hmemA : MemEqOutside [(0x1000, 0x1040)] s1 s2 := by
    intro a ha
    have hout := ha (0x1000, 0x1040) (by simp)
    have h0   : a ≠ 0x1000#64 := by intro h; rw [h] at hout; simp at hout
    have h8   : a ≠ 0x1008#64 := by intro h; rw [h] at hout; simp at hout
    have h16' : a ≠ 0x1010#64 := by intro h; rw [h] at hout; simp at hout
    have h24  : a ≠ 0x1018#64 := by intro h; rw [h] at hout; simp at hout
    dsimp only [s2]; rw [SymState.toState_getMem]; simp only [bboSymPrfA.res, memEval, Addr.eval, h24, h16', h8, h0, ↓reduceIte]
  -- 3. [25..26] PrfB: HBUF[32..48] = 0
  have hstB : Steps signImage s2 2 2 (bboSymPrfB.res.st.toState s2
      (bboSymPrfB.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 25) - 0x1000#64))) :=
    Steps.of_eq (symRun_reloc bboSymPrfB bboIndepPrfB hsubB s2 hpc2
      (by simp only [Result.obligs, bboSymPrfB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_x6, ADDR_HBUF]
          decide)) rfl rfl
  set s3 := bboSymPrfB.res.st.toState s2
    (bboSymPrfB.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
  have hpc3 : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 27) := by
    dsimp only [s3]; rw [SymState.toState_pc]; dsimp only [bboSymPrfB.res, E.eval]; decide
  have hrB : RegsPreserved [] s2 s3 := SymState.regsPreserved bboPresPrfB s2 _
  have hs3_x6 : s3.getReg .x6 = ADDR_HBUF := by rw [hrB .x6 (by simp), hs2_x6]
  have hmemB : MemEqOutside [(0x1000, 0x1040)] s2 s3 := by
    intro a ha
    have hout := ha (0x1000, 0x1040) (by simp)
    have h32 : a ≠ ADDR_HBUF + 32#64 := by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout
    have h40 : a ≠ ADDR_HBUF + 40#64 := by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout
    simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
    rw [if_neg h40, if_neg h32]
  -- 4. [27] `jal t5, ecall_hash_zero` + `ecallHashZero_spec`
  have hstJ := Steps.of_jal_reg codeAt_bgsBuildOwner_sign 27 0xe25fff6f#32 .x30 0x1fffe24#21 rfl rfl s3 hpc3
  set s4 := (s3.setReg .x30 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x1fffe24#21) with hs4def
  have hpc4 : s4.pc = AutoLayout.SG_PC_ecall_hash_zero := by
    change (s3.pc + signExtend21 0x1fffe24#21) = _; rw [hpc3]; decide
  have hrJ : RegsPreserved [.x30] s3 s4 :=
    (setReg_regsPreserved (by decide) s3 _).trans (c := [.x30]) (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hmJ : ∀ a, s4.getMem a = s3.getMem a := fun a => by
    rw [hs4def, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs4_x6 : s4.getReg .x6 = ADDR_HBUF := by rw [hrJ .x6 (by decide), hs3_x6]
  have hs4_30 : s4.getReg .x30 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 28) := by
    rw [hs4def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc3]; decide
  have hs4_30_even : (s4.getReg .x30).toNat % 2 = 0 := by rw [hs4_30]; decide
  have hq : mkQuery 1 le_rfl (fun j => if j < 6 then s4.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) else 0#64) =
      wireBgsPrf pos 0 layer owner pair skSeed := by
    unfold wireBgsPrf wirePrf
    apply mkQuery_congr; intro w hw
    have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.reduceLT, ↓reduceIte, Nat.mul_zero, BitVec.add_zero, hmJ]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide)]; exact hs2_m0
    · simp only [Nat.reduceLT, ↓reduceIte, Nat.mul_one, hmJ]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide)]; exact hs2_m8
    · simp only [Nat.reduceLT, ↓reduceIte, hmJ]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide)]; exact hs2_m16
    · simp only [Nat.reduceLT, ↓reduceIte, hmJ]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide)]; exact hs2_m24
    · simp only [Nat.reduceLT, ↓reduceIte, hmJ]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_pos (by decide)]; rfl
    · simp only [Nat.reduceLT, ↓reduceIte, hmJ]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_pos (by decide)]; rfl
    · simp
    · simp
  have hPre := SimRun.steps_then (Steps.of_eq (((hst0.trans hstA).trans hstB).trans hstJ) rfl rfl)
    (ecallHashZero_spec (wireBgsPrf pos 0 layer owner pair skSeed) rfl s4 hpc4 hs4_x6 hs4_30_even hq)
  -- 5. [28..38] PrfPost: load HOUT[0..24], store ODD_SEED[0..8], j [43]
  have hPost : ∀ (u : MachineState) (ans : BitVec 256) (c1 : ExecCost),
      (∃ c', (u.pc = s4.getReg .x30 ∧
              u.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
              u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
              u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
              u.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
              RegsPreserved [.x5, .x10, .x11, .x12] s4 u ∧
              MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s4 u ∧
              c' = ⟨9, 8 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) ∧
            c'.steps ≤ 9 ∧ c1 = (ExecCost.mk 18 18 0 0).add c') →
      c1.steps ≤ 18 + 9 →
      Steps signImage u 11 11
        (bboSymPrfPost.res.st.toState u
          (bboSymPrfPost.res.pc.eval u + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 28) - 0x1000#64))) := by
    intro u ans c1 ⟨c', ⟨hupc', _⟩, _, _⟩ _
    have hupc : u.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 28) := by rw [hupc', hs4_30]
    exact symRun_reloc bboSymPrfPost bboIndepPrfPost hsubPost u hupc
      (by simp only [Result.obligs, bboSymPrfPost.res, Oblig.all])
  have hAll := SimRun.then_steps hPre hPost
  refine hAll.conseq (m₂ := 38) (by decide) ?_
  rintro t ans cost ⟨u, c1, ⟨c', ⟨_, hw0, hw8, hw16, hw24, hru, hmu, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  let pcT := bboSymPrfPost.res.pc.eval u + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 28) - 0x1000#64)
  have hrP : RegsPreserved [.x6, .x7, .x14, .x15, .x28] u (bboSymPrfPost.res.st.toState u pcT) :=
    SymState.regsPreserved bboPresPrfPost u pcT
  have hmemP : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] u
      (bboSymPrfPost.res.st.toState u pcT) := by
    intro a ha
    have hout := ha (0x2a00, 0x2a10) (by simp)
    have h0 : a ≠ 0x2a00#64 := by intro h; rw [h] at hout; simp at hout
    have h8 : a ≠ 0x2a08#64 := by intro h; rw [h] at hout; simp at hout
    rw [SymState.toState_getMem]; simp only [bboSymPrfPost.res, memEval, Addr.eval, h8, h0, ↓reduceIte]
  have hmem_s_s4 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s s4 := by
    intro a ha
    have h1000 : ∀ rng ∈ [(0x1000, 0x1040)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat :=
      fun rng hrng => by simp at hrng; subst hrng; exact ha (0x1000, 0x1040) (by simp)
    rw [hmJ a, hmemB a h1000, hmemA a h1000, hm0 a]
  have hregs_s_s4 : RegsPreserved [.x5, .x6, .x7, .x28, .x30] s s4 :=
    ((hr0.trans (c := [.x5, .x6, .x7, .x28]) hrA (by decide) (fun _ h => h)).trans
      (c := [.x5, .x6, .x7, .x28]) hrB (by decide) (by simp)).trans
      (c := [.x5, .x6, .x7, .x28, .x30]) hrJ (by decide) (by decide)
  have hregs_s_u : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x30] s u :=
    hregs_s_s4.trans (c := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x30]) hru (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [pcT, bboSymPrfPost.res, E.eval]; decide
  · rw [SymState.toState_getReg]; dsimp only [bboSymPrfPost.res, RegFile.get, E.eval]
    rw [show (0x1200#64 : Word) = ADDR_HOUT by rfl, hw0, nodeLo0_seedNode_lo]
  · rw [SymState.toState_getReg]; dsimp only [bboSymPrfPost.res, RegFile.get, E.eval]
    rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hw8, nodeLo1_seedNode_lo]
  · rw [SymState.toState_getMem]; simp only [bboSymPrfPost.res, memEval, Addr.eval, ADDR_ODD_SEED, BitVec.reduceEq, ↓reduceIte]
    dsimp only [E.eval]; rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by rfl, hw16, nodeLo0_seedNode_hi]
  · rw [SymState.toState_getMem]; simp only [bboSymPrfPost.res, memEval, Addr.eval, ADDR_ODD_SEED, BitVec.reduceAdd, ↓reduceIte]
    dsimp only [E.eval]; rw [show (0x1218#64 : Word) = ADDR_HOUT + 24#64 by rfl, hw24, nodeLo1_seedNode_hi]
  · exact hregs_s_u.trans (c := [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28, .x30]) hrP (by decide) (by decide)
  · intro a ha
    rw [hmemP a ha, hmu a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> [exact ha (0x1000, 0x1040) (by simp); exact ha (0x1200, 0x1220) (by simp)]),
      hmem_s_s4 a ha]
  · simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]

/-- Odd leaf (`s6 = 2 * pair + 1`): branches to `bbo_odd` (`[39]`), loads `(a4, a5)` from `ODD_SEED`,
    and falls through to `bbo_seed_ok` (`[43]`). -/
theorem bboOddSeed_spec (pair : Nat) (s1Nd : Node) (hp : pair < 32)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 (2 * pair + 1))
    (hodd0 : s.getMem ADDR_ODD_SEED = nodeLo0 s1Nd)
    (hodd1 : s.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 s1Nd) :
    ∃ t : MachineState,
      Steps signImage s 6 6 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 43) ∧
      t.getReg .x14 = nodeLo0 s1Nd ∧
      t.getReg .x15 = nodeLo1 s1Nd ∧
      RegsPreserved [.x5, .x6, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubPar : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10)) bboBlkParity :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 10 2 (by rw [bboCode_len]; omega)
  have hsubOdd : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 39)) bboBlkOdd :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 39 4 (by rw [bboCode_len]; omega)
  have hst0 := symRun_reloc bboSymParity bboIndepParity hsubPar s hpc
    (by simp only [Result.obligs, bboSymParity.res, Oblig.all])
  set s1 := bboSymParity.res.st.toState s
    (bboSymParity.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 39) := by
    simp only [s1, SymState.toState_pc, bboSymParity.res, E.eval, CmpOp.eval, BinOp.eval, hs6]
    rw [bv_and1_eq_mod2 (by omega), show (2 * pair + 1) % 2 = 1 by omega]; decide
  have hr0 : RegsPreserved [.x5] s s1 := SymState.regsPreserved bboPresParity s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilParity s _
  have hst1 := symRun_reloc bboSymOdd bboIndepOdd hsubOdd s1 hpc1
    (by simp only [Result.obligs, bboSymOdd.res, Oblig.all])
  set t := bboSymOdd.res.st.toState s1
    (bboSymOdd.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 39) - 0x1000#64))
  have hr1 : RegsPreserved [.x6, .x14, .x15] s1 t := SymState.regsPreserved bboPresOdd s1 _
  have hm1 : ∀ a, t.getMem a = s1.getMem a := SymState.memEq_of_nil bboMemNilOdd s1 _
  refine ⟨t, Steps.of_eq (hst0.trans hst1) rfl rfl, ?_, ?_, ?_,
    hr0.trans hr1 (by decide) (by decide), fun a => (hm1 a).trans (hm0 a)⟩
  · dsimp only [t]; rw [SymState.toState_pc]; dsimp only [bboSymOdd.res, E.eval]; decide
  · dsimp only [t]; rw [SymState.toState_getReg]; dsimp only [bboSymOdd.res, RegFile.get, E.eval]
    rw [hm0]; exact hodd0
  · dsimp only [t]; rw [SymState.toState_getReg]; dsimp only [bboSymOdd.res, RegFile.get, E.eval]
    rw [hm0]; exact hodd1


/-! ============================================================================
    SECTION 3b: Shared Leaf/Merge Helpers (access validity, addresses, guard wrapper)
    ============================================================================ -/

theorem bv_zeroExtend8_ofNat {n : Nat} (hn : n < 256) :
    (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n := zeroExtend_ofNat8 n hn

theorem bv_ofNat_eq_iff_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rwa [bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb] at this
  · intro h; subst h; rfl

theorem bne_true_of_ne {a b : Word} (h : a ≠ b) : (a != b) = true := by simpa using h

theorem bgsCap_le_9 (j : Nat) : bgsCap j ≤ 9 := by
  unfold bgsCap; split <;> omega

theorem bbo_tstack_addr (h off : Nat) :
    (BitVec.ofNat 64 h <<< 5) + BitVec.ofNat 64 (5632 + off) =
    ADDR_TSTACK + BitVec.ofNat 64 (32 * h + off) := by
  rw [bv_ofNat_shl, bv_ofNat_add, show (ADDR_TSTACK : Word) = BitVec.ofNat 64 5632 from rfl, bv_ofNat_add]
  congr 1; omega

theorem bbo_tstack_0 (h : Nat) :
    (BitVec.ofNat 64 h <<< 5) + 5632#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h) := by
  simpa using bbo_tstack_addr h 0

theorem bbo_tstack_8 (h : Nat) :
    (BitVec.ofNat 64 h <<< 5) + 5640#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) :=
  bbo_tstack_addr h 8

theorem bbo_tstack_16 (h : Nat) :
    (BitVec.ofNat 64 h <<< 5) + 5648#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) :=
  bbo_tstack_addr h 16

theorem tstack_accessValid_off {slot off : Nat} (hslot : slot < 8) (hoff8 : off % 8 = 0) (hoff : off ≤ 16) :
    accessValid (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + off)) 8 = true := by
  have ha : (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + off)).toNat = 0x1600 + 32 * slot + off := by
    rw [bv_add_small_toNat (by simp [ADDR_TSTACK]; omega)]; simp [ADDR_TSTACK]; omega
  exact accessValid_of_nat _ 8 (by rw [ha]; simp [MEMORY_BYTES]; omega) (by rw [ha]; omega)

theorem bbo_ccap_addr (j : Nat) :
    BitVec.ofNat 64 j + 4896#64 = ADDR_CCAP + BitVec.ofNat 64 j := by
  rw [BitVec.add_comm]; rfl

theorem bbo_digits_addr (j : Nat) :
    BitVec.ofNat 64 j + 4864#64 = ADDR_DIGITS + BitVec.ofNat 64 j := by
  rw [BitVec.add_comm]; rfl

theorem spill_accessValid {sp1 : Word} (hal : sp1.toNat % 8 = 0)
    (hhi : sp1.toNat + 80 ≤ MEMORY_BYTES) {off : Nat} (hoff8 : off % 8 = 0) (hoff : off ≤ 72) :
    accessValid (sp1 + BitVec.ofNat 64 off) 8 = true := by
  have hmem : MEMORY_BYTES = 0x1000000 := rfl
  have ha : (sp1 + BitVec.ofNat 64 off).toNat = sp1.toNat + off := bv_add_small_toNat (by omega)
  exact accessValid_of_nat _ 8 (by rw [ha]; omega) (by rw [ha]; omega)

theorem nodeArray_accessValid {ptr : Word} {i off : Nat}
    (hal : ptr.toNat % 8 = 0) (hhi : ptr.toNat + 4096 ≤ MEMORY_BYTES)
    (hi : i < 128) (hoff8 : off % 8 = 0) (hoff : off ≤ 16) :
    accessValid (ptr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 off) 8 = true := by
  have hmem : MEMORY_BYTES = 0x1000000 := rfl
  have ha : (ptr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 off).toNat = ptr.toNat + 32 * i + off := by
    rw [BitVec.add_assoc, bv_ofNat_add, bv_add_small_toNat (by omega)]; omega
  exact accessValid_of_nat _ 8 (by rw [ha]; omega) (by rw [ha]; omega)

theorem accessValid_ccap_add (j : Nat) (hj : j < 6) :
    accessValid (ADDR_CCAP + BitVec.ofNat 64 j + signExtend12 0#12) 1 = true := by
  have ha : (ADDR_CCAP + BitVec.ofNat 64 j + signExtend12 0#12).toNat = 0x1320 + j := by
    rw [show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero,
        bv_add_small_toNat (by simp [ADDR_CCAP]; omega)]
    simp [ADDR_CCAP]
  exact accessValid_of_nat _ 1 (by rw [ha]; simp [MEMORY_BYTES]; omega) (by omega)

theorem accessValid_digits_add (j : Nat) (hj : j < 6) :
    accessValid (ADDR_DIGITS + BitVec.ofNat 64 j + signExtend12 0#12) 1 = true := by
  have ha : (ADDR_DIGITS + BitVec.ofNat 64 j + signExtend12 0#12).toNat = 0x1300 + j := by
    rw [show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero,
        bv_add_small_toNat (by simp [ADDR_DIGITS]; omega)]
    simp [ADDR_DIGITS]
  exact accessValid_of_nat _ 1 (by rw [ha]; simp [MEMORY_BYTES]; omega) (by omega)

/-- Non-dependent wrapper around `BgsOwnerEdge.bgsEdgeGuard_spec` (so `rw`/`cases` on `saveE` never hits a
    dependent match motive); drops the redundant per-slot `NarrAt` clause (implied by the memory frame). -/
theorem bgsEdgeGuard_clean
    (pos layer owner depth nodeIdx cap sigIdx : Nat)
    (saveE : Option Nat) (nd : Node)
    (hl : layer < 16) (hni : nodeIdx < 4096) (hd : depth < 32) (hcap : cap ≤ 64)
    (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_bgs_edge_guard)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer nodeIdx depth 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 cap)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (hsave : match (generalizing := false) saveE with
      | none => s.getReg .x13 = 0xffffffffffffffff#64
      | some v => v ≤ cap ∧ s.getReg .x13 = BitVec.ofNat 64 v ∧
          s.getReg .x17 = BitVec.ofNat 64 sigIdx ∧ sigIdx < N_NARR) :
    SimRun signImage s (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd) (62 + 26 * cap)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved bgsEdgeGuardClob s t ∧
        (match (generalizing := false) saveE with
          | none => res.2 = none ∧ MemEqOutside (bgsEdgeGuardMem (s.getReg .x2)) s t
          | some _ => ∃ mid, res.2 = some mid ∧ NarrAt t sigIdx mid ∧
              MemEqOutside (narrRange sigIdx :: bgsEdgeGuardMem (s.getReg .x2)) s t) ∧
        cost.steps ≤ 62 + 26 * cap ∧ cost.cycles ≤ 62 + 158 * cap ∧
        cost.blocks = cap ∧ cost.calls = cap) := by
  cases saveE with
  | none =>
    exact (bgsEdgeGuard_spec pos layer owner depth nodeIdx cap sigIdx none nd
      hl hni hd hcap s hpc hsp_al hsp_lo hsp_hi ha0 ha1 ha2 ha4 ha5 ha6 hsave).conseq le_rfl
      (fun _ _ _ h _ => h)
  | some v =>
    refine (bgsEdgeGuard_spec pos layer owner depth nodeIdx cap sigIdx (some v) nd
      hl hni hd hcap s hpc hsp_al hsp_lo hsp_hi ha0 ha1 ha2 ha4 ha5 ha6 hsave).conseq le_rfl ?_
    rintro t r c ⟨a1, a2, a3, a4, a5, ⟨mid, hm, hn, _, hme⟩, a7⟩ _
    exact ⟨a1, a2, a3, a4, a5, ⟨mid, hm, hn, hme⟩, a7⟩

theorem memEq_sub {r1 r2 : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r1 s t) (hsub : ∀ x ∈ r1, ∃ y ∈ r2, y.1 ≤ x.1 ∧ x.2 ≤ y.2) :
    MemEqOutside r2 s t :=
  fun a ha => h a (fun x hx => by
    obtain ⟨y, hy, h1, h2⟩ := hsub x hx
    have := ha y hy; omega)

theorem memEq_all {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) : MemEqOutside ranges s t := fun a _ => h a

theorem memEq_cons {r : Nat × Nat} {rs : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside rs s t) : MemEqOutside (r :: rs) s t :=
  fun a ha => h a (fun x hx => ha x (List.mem_cons_of_mem _ hx))

/-! ============================================================================
    SECTION 4: `hout_red` Call Sequences (leaf `idx 104..108`, bottom leaf `idx 70 → 106 → 108`, node merge `idx 212..217 → 108`)
    ============================================================================ -/

theorem rpApp {c₁ c₂ : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c₁ s t) (h₂ : RegsPreserved c₂ t u) : RegsPreserved (c₁ ++ c₂) s u :=
  h₁.trans h₂ (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)

/-- `ecall_hash_red` (`SG_PC_ecall_hash_red`, `26` steps): calls `ecall_hash_zero`, moves
    `a0 ← a3` (`57` if `isChain` else `56`), and falls through into `hout_red`, returning
    reduced node `(a4, a5, a6)` to `ra`. -/
theorem ecallHashRed_spec (q : Query) (isChain : Bool) (hqb : q.blocks = 1) (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_ecall_hash_red)
    (hx6 : s.getReg .x6 = ADDR_HBUF)
    (hx13 : s.getReg .x13 = if isChain then 57#64 else 56#64)
    (hret : (s.getReg .x1).toNat % 2 = 0)
    (hq : mkQuery 1 le_rfl (fun j => if j < 6 then s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) else 0#64) = q) :
    SimRun signImage s (hQuery q) 26
      (fun t ans cost =>
        let nd := if isChain then chainNodeOf ans else merkleNodeOf ans
        t.pc = s.getReg .x1 ∧
        t.getReg .x14 = nodeLo0 nd ∧
        t.getReg .x15 = nodeLo1 nd ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        cost.steps = 26 ∧ cost.cycles ≤ 28 + ORACLE_QUERY_RISCV_CYCLES ∧
        cost.blocks = 1 ∧ cost.calls = 1) := by
  have hcode : CodeAt signImage AutoLayout.SG_PC_ecall_hash_zero ehzCode :=
    AutoLayout.codeAt_SG_ecall_hash_zero
  have hpc9 : s.pc = AutoLayout.SG_PC_ecall_hash_zero + BitVec.ofNat 64 (4 * 9) := by
    rw [hpc]; decide
  have hstep0 := Steps.of_jal_reg hcode 9 0xfddfff6f#32 .x30 0x1ffffdc#21 rfl rfl s hpc9
  set u1 := (s.setReg .x30 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1ffffdc#21) with hu1def
  have hu1_pc : u1.pc = AutoLayout.SG_PC_ecall_hash_zero := by
    change s.pc + signExtend21 0x1ffffdc#21 = _; rw [hpc]; decide
  have hr0 : RegsPreserved [.x30] s u1 :=
    (setReg_regsPreserved (by decide) s _).trans (c := [.x30]) (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hu1_x6 : u1.getReg .x6 = ADDR_HBUF := by rw [hr0 .x6 (by decide), hx6]
  have hu1_30 : u1.getReg .x30 = AutoLayout.SG_PC_ecall_hash_zero + BitVec.ofNat 64 (4 * 10) := by
    rw [hu1def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
  have hu1_30_even : (u1.getReg .x30).toNat % 2 = 0 := by rw [hu1_30]; decide
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => by
    rw [hu1def, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hq1 : mkQuery 1 le_rfl (fun j => if j < 6 then u1.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) else 0#64) = q := by
    rw [← hq]; apply mkQuery_congr; intro j _
    split_ifs <;> simp [hu1_mem]
  have hSim1 := SimRun.steps_then hstep0 (ecallHashZero_spec q hqb u1 hu1_pc hu1_x6 hu1_30_even hq1)
  have hbind := hSim1
  rw [← bind_pure (hQuery q)]
  refine (SimRun.bind
    (ideal₂ := fun a => pure a)
    (m₂ := 16)
    (P₂ := fun _ ans _ t ans' c₂ =>
      let nd := if isChain then chainNodeOf ans else merkleNodeOf ans
      ans' = ans ∧
      t.pc = s.getReg .x1 ∧
      t.getReg .x14 = nodeLo0 nd ∧
      t.getReg .x15 = nodeLo1 nd ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
      c₂.steps = 16 ∧ c₂.cycles ≤ 19 ∧ c₂.blocks = 0 ∧ c₂.calls = 0)
    hbind ?_).conseq (by omega) ?_
  · intro u2 ans c1 ⟨c', ⟨h2pc, h2m0, h2m8, h2m16, _, h2r, h2m, _⟩, _, _⟩ _
    have hu2pc : u2.pc = AutoLayout.SG_PC_ecall_hash_zero + BitVec.ofNat 64 (4 * 10) := by
      rw [h2pc, hu1_30]
    have hsub10 : CodeAt signImage (AutoLayout.SG_PC_ecall_hash_zero + BitVec.ofNat 64 (4 * 10)) ehzBlkRedMove :=
      CodeAt.sub hcode 10 1 (by decide)
    have hstep10 : Steps signImage u2 1 1 (ehzSymRedMove.res.st.toState u2
        (ehzSymRedMove.res.pc.eval u2 + ((AutoLayout.SG_PC_ecall_hash_zero + BitVec.ofNat 64 (4 * 10)) - 0x1000#64))) :=
      Steps.of_eq (symRun_reloc ehzSymRedMove ehzIndepRedMove hsub10 u2 hu2pc
        (by simp only [Result.obligs, ehzSymRedMove.res, Oblig.all])) rfl rfl
    set u3 := ehzSymRedMove.res.st.toState u2
      (ehzSymRedMove.res.pc.eval u2 + ((AutoLayout.SG_PC_ecall_hash_zero + BitVec.ofNat 64 (4 * 10)) - 0x1000#64))
    have hu3pc : u3.pc = AutoLayout.SG_PC_hout_red := by
      simp only [u3, SymState.toState_pc, ehzSymRedMove.res, E.eval]; decide
    have hr23 : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved ehzPresRedMove u2 _
    have hm23 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil ehzMemNilRedMove u2 _
    have hu3_13 : u2.getReg .x13 = if isChain then 57#64 else 56#64 := by
      rw [h2r .x13 (by decide), hr0 .x13 (by decide), hx13]
    have hu3_10 : u3.getReg .x10 = if isChain then 57#64 else 56#64 := by
      simp only [u3, SymState.toState_getReg, ehzSymRedMove.res, RegFile.get, E.eval, hu3_13]
    have hu3_1 : u3.getReg .x1 = s.getReg .x1 := by
      rw [hr23 .x1 (by decide), h2r .x1 (by decide), hr0 .x1 (by decide)]
    have hred : ∃ t : MachineState,
        Steps signImage u3 15 18 t ∧
        let nd := if isChain then chainNodeOf ans else merkleNodeOf ans
        t.pc = u3.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 nd ∧
        t.getReg .x15 = nodeLo1 nd ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) ∧
        RegsPreserved houtRedClob u3 t ∧
        (∀ a, t.getMem a = u3.getMem a) := by
      cases isChain
      · simp only [Bool.false_eq_true, ↓reduceIte] at hu3_10 ⊢
        exact houtRed_merkle_spec codeAt_houtRed_sign u3 hu3pc ans
          (by rw [hm23]; exact h2m0) (by rw [hm23]; exact h2m8) (by rw [hm23]; exact h2m16) hu3_10
      · simp only [↓reduceIte] at hu3_10 ⊢
        exact houtRed_chain_spec codeAt_houtRed_sign u3 hu3pc ans
          (by rw [hm23]; exact h2m0) (by rw [hm23]; exact h2m8) (by rw [hm23]; exact h2m16) hu3_10
    obtain ⟨t, hstRed, htpc, h14, h15, h16, hrt, hmt⟩ := hred
    have hrt_all : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x28, .x29, .x30] s t := by
      have h02 := hr0.trans (c := [.x5, .x10, .x11, .x12, .x30]) h2r (by decide) (by decide)
      have h03 := h02.trans (c := [.x5, .x10, .x11, .x12, .x30]) hr23 (by decide) (by decide)
      exact h03.trans hrt (by decide) (by decide)
    have hmt_all : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t := by
      intro a ha; rw [hmt a, hm23 a, h2m a ha, hu1_mem a]
    exact (SimRun.of_steps_val ans (Steps.of_eq (hstep10.trans hstRed) rfl rfl)).conseq le_rfl
      (fun t' ans' c₂ ⟨h1, h2, h3⟩ _ => by
        subst h1; subst h2; subst h3
        refine ⟨rfl, by rw [htpc, hu3_1, bv_and_not1_even hret], h14, h15, h16, hrt_all, hmt_all,
          rfl, by decide, rfl, rfl⟩)
  · rintro t ans' cost ⟨u2, ans, c1, c2, hP1, _, ⟨rfl, htpc, h14, h15, h16, hrt, hmt, hst2, hcy2, hbl2, hca2⟩, _, rfl⟩ _
    obtain ⟨c', ⟨_, _, _, _, _, _, _, rfl⟩, _, rfl⟩ := hP1
    refine ⟨htpc, h14, h15, h16, hrt, hmt, ?_, ?_, ?_, ?_⟩
    · simp [ExecCost.add, hst2]
    · simp only [ExecCost.add]; omega
    · simp [ExecCost.add, hbl2]
    · simp [ExecCost.add, hca2]

/-- `bbo_call_edge` (`SG_PC_bbo_call_edge`, `14` or `19` steps) falling directly through into
    `bgs_edge_guard` (`SG_PC_bgs_edge_guard`), simulating `bgsGuardWithSave` end-to-end from `x7` (`nodeIdx`)
    and returning to `ra`. -/
theorem bboCallEdge_spec
    (pos layer owner depth nodeIdx cap sigIdx : Nat)
    (saveE : Option Nat) (nd : Node)
    (hl : layer < 16) (hni : nodeIdx < 4096) (hd : depth < 5) (hcap : cap ≤ 64)
    (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_bbo_call_edge)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 nodeIdx)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (narrEdge layer 0))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 depth)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (hcc : s.getByte (ADDR_CCAP + BitVec.ofNat 64 depth) = BitVec.ofNat 8 cap)
    (hsave : match (generalizing := false) saveE with
      | none => s.getReg .x27 ≠ BitVec.ofNat 64 nodeIdx
      | some v => v ≤ cap ∧ s.getReg .x27 = BitVec.ofNat 64 nodeIdx ∧
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 depth) = BitVec.ofNat 8 v ∧
          sigIdx = narrEdge layer depth) :
    SimRun signImage s (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd) (81 + 26 * cap)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧
        (match (generalizing := false) saveE with
          | none => res.2 = none ∧ MemEqOutside (bgsEdgeGuardMem (s.getReg .x2)) s t
          | some _ => ∃ mid, res.2 = some mid ∧ NarrAt t sigIdx mid ∧
              MemEqOutside (narrRange sigIdx :: bgsEdgeGuardMem (s.getReg .x2)) s t) ∧
        cost.steps ≤ 81 + 26 * cap ∧ cost.cycles ≤ 81 + 158 * cap ∧
        cost.blocks = cap ∧ cost.calls = cap) := by
  have hcode : CodeAt signImage AutoLayout.SG_PC_bbo_call_edge bceCode :=
    AutoLayout.codeAt_SG_bbo_call_edge
  have hsubPre : CodeAt signImage AutoLayout.SG_PC_bbo_call_edge bceBlkPre :=
    CodeAt.sub hcode 0 11 (by decide)
  have hsubChk : CodeAt signImage (AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 12)) bceBlkChk :=
    CodeAt.sub hcode 12 2 (by decide)
  have hsubSvPre : CodeAt signImage (AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 14)) bceBlkSvPre :=
    CodeAt.sub hcode 14 3 (by decide)
  have hsubSvPost : CodeAt signImage (AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 18)) bceBlkSvPost :=
    CodeAt.sub hcode 18 1 (by decide)
  have hst0 : Steps signImage s 11 11 (bceSymPre.res.st.toState s
      (bceSymPre.res.pc.eval s + (AutoLayout.SG_PC_bbo_call_edge - 0x1000#64))) :=
    Steps.of_eq (symRun_reloc bceSymPre bceIndepPre hsubPre s hpc
      (by simp only [Result.obligs, bceSymPre.res, Oblig.all])) rfl rfl
  set s1 := bceSymPre.res.st.toState s
    (bceSymPre.res.pc.eval s + (AutoLayout.SG_PC_bbo_call_edge - 0x1000#64))
  have hpc1 : s1.pc = AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 11) := by
    simp only [s1, SymState.toState_pc, bceSymPre.res, E.eval]; decide
  have hr0 : RegsPreserved [.x5, .x10, .x11, .x28] s s1 := SymState.regsPreserved bcePresPre s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bceMemNilPre s _
  have hs1_5 : s1.getReg .x5 = ADDR_CCAP + BitVec.ofNat 64 depth := by
    simp only [s1, SymState.toState_getReg, bceSymPre.res, RegFile.get, E.eval, BinOp.eval, hx26]
    exact bbo_ccap_addr depth
  have hs1_10 : s1.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer nodeIdx depth 0 0 := by
    simp only [s1, SymState.toState_getReg, bceSymPre.res, RegFile.get, E.eval, BinOp.eval, hx8, hx7, hx26]
    exact packHdr0_bgsGuard layer nodeIdx depth hl hni (by omega)
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    simp only [s1, SymState.toState_getReg, bceSymPre.res, RegFile.get, E.eval, hx9]
  have hv1 : accessValid (s1.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [hs1_5]; exact accessValid_ccap_add depth (by omega)
  have hf11 : fetch signImage s1 = some (.base (.LBU .x12 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 11 _ rfl s1 hpc1]; rfl
  have hst1 := Steps.of_lbu hf11 hv1
  set s2 := (s1.setReg .x12 ((s1.getByte (s1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
    (s1.pc + 4#64) with hs2def
  have hpc2 : s2.pc = AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 12) := by
    change s1.pc + 4#64 = _; rw [hpc1]; decide
  have hr1 : RegsPreserved [.x12] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (c := [.x12]) (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm1 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    rw [hs2def, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 cap := by
    rw [hs2def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      hs1_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, getByte_eq_of_forall_mem hm0, hcc]
    exact zeroExtend_ofNat8 cap (by omega)
  have hst2 : Steps signImage s2 2 2 (bceSymChk.res.st.toState s2
      (bceSymChk.res.pc.eval s2 + (AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 12) - 0x1000#64))) :=
    Steps.of_eq (symRun_reloc bceSymChk bceIndepChk hsubChk s2 hpc2
      (by simp only [Result.obligs, bceSymChk.res, Oblig.all])) rfl rfl
  set s3 := bceSymChk.res.st.toState s2
    (bceSymChk.res.pc.eval s2 + (AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
  have hr2 : RegsPreserved [.x13] s2 s3 := SymState.regsPreserved bcePresChk s2 _
  have hm2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil bceMemNilChk s2 _
  have hr01 : RegsPreserved [.x5, .x10, .x11, .x12, .x28] s s2 :=
    hr0.trans (c := [.x5, .x10, .x11, .x12, .x28]) hr1 (by decide) (by decide)
  have hr02 : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x28] s s3 :=
    hr01.trans (c := [.x5, .x10, .x11, .x12, .x13, .x28]) hr2 (by decide) (by decide)
  have hm02 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hm2, hm1, hm0]
  have hs2_7 : s2.getReg .x7 = BitVec.ofNat 64 nodeIdx := by rw [hr01 .x7 (by decide), hx7]
  have hs2_27 : s2.getReg .x27 = s.getReg .x27 := by rw [hr01 .x27 (by decide)]
  cases saveE with
  | none =>
    have hne : s.getReg .x27 ≠ BitVec.ofNat 64 nodeIdx := hsave
    have hpc3 : s3.pc = AutoLayout.SG_PC_bgs_edge_guard := by
      simp only [s3, SymState.toState_pc, bceSymChk.res, E.eval, CmpOp.eval, hs2_7, hs2_27,
        bne_true_of_ne hne.symm, ↓reduceIte]; decide
    have hpre : Steps signImage s 14 14 s3 := Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl
    have hguard := bgsEdgeGuard_clean pos layer owner depth nodeIdx cap sigIdx none nd
      hl hni (by omega) hcap s3 hpc3
      (by rw [hr02 .x2 (by decide)]; exact hsp_al)
      (by rw [hr02 .x2 (by decide)]; exact hsp_lo)
      (by rw [hr02 .x2 (by decide)]; exact hsp_hi)
      (by rw [hr2 .x10 (by decide), hr1 .x10 (by decide), hs1_10])
      (by rw [hr2 .x11 (by decide), hr1 .x11 (by decide), hs1_11])
      (by rw [hr2 .x12 (by decide), hs2_12])
      (by rw [hr02 .x14 (by decide), ha4])
      (by rw [hr02 .x15 (by decide), ha5])
      (by rw [hr02 .x16 (by decide), ha6])
      (by simp only [s3, SymState.toState_getReg, bceSymChk.res, RegFile.get, E.eval])
    refine (SimRun.steps_then hpre hguard).conseq (by omega) ?_
    rintro t res cost ⟨c', ⟨htpc, h14, h15, h16, hrt, ⟨hrn, hmt⟩, hst, hcy, hbl, hca⟩, _, rfl⟩ _
    refine ⟨by rw [htpc, hr02 .x1 (by decide)], h14, h15, h16,
      (hr02.trans (c := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31])
        hrt (by decide) (by decide)).mono (by decide),
      ⟨hrn, by rw [hr02 .x2 (by decide)] at hmt; exact fun a ha => by rw [hmt a ha, hm02]⟩,
      ?_, ?_, by simp [ExecCost.add, hbl], by simp [ExecCost.add, hca]⟩
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add]; omega
  | some v =>
    obtain ⟨hv_le, hx27, hdig, rfl⟩ := hsave
    have hpc3 : s3.pc = AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 14) := by
      simp only [s3, SymState.toState_pc, bceSymChk.res, E.eval, CmpOp.eval, hs2_7, hs2_27, hx27,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
    have hst3 : Steps signImage s3 3 3 (bceSymSvPre.res.st.toState s3
        (bceSymSvPre.res.pc.eval s3 + (AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 14) - 0x1000#64))) :=
      Steps.of_eq (symRun_reloc bceSymSvPre bceIndepSvPre hsubSvPre s3 hpc3
        (by simp only [Result.obligs, bceSymSvPre.res, Oblig.all])) rfl rfl
    set s4 := bceSymSvPre.res.st.toState s3
      (bceSymSvPre.res.pc.eval s3 + (AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
    have hpc4 : s4.pc = AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 17) := by
      simp only [s4, SymState.toState_pc, bceSymSvPre.res, E.eval]; decide
    have hr3 : RegsPreserved [.x5] s3 s4 := SymState.regsPreserved bcePresSvPre s3 _
    have hm3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil bceMemNilSvPre s3 _
    have hs4_5 : s4.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 depth := by
      simp only [s4, SymState.toState_getReg, bceSymSvPre.res, RegFile.get, E.eval, BinOp.eval]
      rw [hr02 .x26 (by decide), hx26]
      exact bbo_digits_addr depth
    have hv4 : accessValid (s4.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [hs4_5]; exact accessValid_digits_add depth (by omega)
    have hf17 : fetch signImage s4 = some (.base (.LBU .x13 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 17 _ rfl s4 hpc4]; rfl
    have hst4 := Steps.of_lbu hf17 hv4
    set s5 := (s4.setReg .x13 ((s4.getByte (s4.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
      (s4.pc + 4#64) with hs5def
    have hpc5 : s5.pc = AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 18) := by
      change s4.pc + 4#64 = _; rw [hpc4]; decide
    have hr4 : RegsPreserved [.x13] s4 s5 :=
      (setReg_regsPreserved (by decide) s4 _).trans (c := [.x13]) (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hm4 : ∀ a, s5.getMem a = s4.getMem a := fun a => by
      rw [hs5def, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hst5 : Steps signImage s5 1 1 (bceSymSvPost.res.st.toState s5
        (bceSymSvPost.res.pc.eval s5 + (AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 18) - 0x1000#64))) :=
      Steps.of_eq (symRun_reloc bceSymSvPost bceIndepSvPost hsubSvPost s5 hpc5
        (by simp only [Result.obligs, bceSymSvPost.res, Oblig.all])) rfl rfl
    set s6 := bceSymSvPost.res.st.toState s5
      (bceSymSvPost.res.pc.eval s5 + (AutoLayout.SG_PC_bbo_call_edge + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
    have hpc6 : s6.pc = AutoLayout.SG_PC_bgs_edge_guard := by
      simp only [s6, SymState.toState_pc, bceSymSvPost.res, E.eval]; decide
    have hr5 : RegsPreserved [.x17] s5 s6 := SymState.regsPreserved bcePresSvPost s5 _
    have hm5 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil bceMemNilSvPost s5 _
    have hr03 : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x28] s s4 :=
      hr02.trans (c := [.x5, .x10, .x11, .x12, .x13, .x28]) hr3 (by decide) (by decide)
    have hr04 : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x28] s s5 :=
      hr03.trans (c := [.x5, .x10, .x11, .x12, .x13, .x28]) hr4 (by decide) (by decide)
    have hr06 : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x17, .x28] s s6 :=
      hr04.trans (c := [.x5, .x10, .x11, .x12, .x13, .x17, .x28]) hr5 (by decide) (by decide)
    have hm06 : ∀ a, s6.getMem a = s.getMem a := fun a => by rw [hm5, hm4, hm3, hm02]
    have hm04 : ∀ a, s4.getMem a = s.getMem a := fun a => (hm3 a).trans (hm02 a)
    have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 v := by
      rw [hs5def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hs4_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
        getByte_eq_of_forall_mem hm04, hdig]
      exact zeroExtend_ofNat8 v (by omega)
    have hs6_17 : s6.getReg .x17 = BitVec.ofNat 64 (narrEdge layer depth) := by
      simp only [s6, SymState.toState_getReg, bceSymSvPost.res, RegFile.get, E.eval, BinOp.eval]
      rw [hr4 .x20 (by decide), hr3 .x20 (by decide), hr02 .x20 (by decide), hx20,
          hr4 .x26 (by decide), hr3 .x26 (by decide), hr02 .x26 (by decide), hx26, bv_ofNat_add]
      simp [narrEdge]
    have hpre : Steps signImage s 19 19 s6 :=
      Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5) rfl rfl
    have hguard := bgsEdgeGuard_clean pos layer owner depth nodeIdx cap (narrEdge layer depth) (some v) nd
      hl hni (by omega) hcap s6 hpc6
      (by rw [hr06 .x2 (by decide)]; exact hsp_al)
      (by rw [hr06 .x2 (by decide)]; exact hsp_lo)
      (by rw [hr06 .x2 (by decide)]; exact hsp_hi)
      (by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide),
              hr2 .x10 (by decide), hr1 .x10 (by decide), hs1_10])
      (by rw [hr5 .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide),
              hr2 .x11 (by decide), hr1 .x11 (by decide), hs1_11])
      (by rw [hr5 .x12 (by decide), hr4 .x12 (by decide), hr3 .x12 (by decide),
              hr2 .x12 (by decide), hs2_12])
      (by rw [hr06 .x14 (by decide), ha4])
      (by rw [hr06 .x15 (by decide), ha5])
      (by rw [hr06 .x16 (by decide), ha6])
      ⟨hv_le, by rw [hr5 .x13 (by decide), hs5_13], hs6_17, by simp [narrEdge, N_NARR]; omega⟩
    refine (SimRun.steps_then hpre hguard).conseq (by omega) ?_
    rintro t res cost ⟨c', ⟨htpc, h14, h15, h16, hrt, ⟨mid, hrm, hna, hmt⟩, hst, hcy, hbl, hca⟩, _, rfl⟩ _
    refine ⟨by rw [htpc, hr06 .x1 (by decide)], h14, h15, h16,
      (hr06.trans (c := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31])
        hrt (by decide) (by decide)).mono (by decide),
      ⟨mid, hrm, hna, by rw [hr06 .x2 (by decide)] at hmt; exact fun a ha => by rw [hmt a ha, hm06]⟩,
      ?_, ?_, by simp [ExecCost.add, hbl], by simp [ExecCost.add, hca]⟩
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add]; omega

/-- Bottom layer (`R_next = 0`, bottom-leaf = guard top): `beqz s2, bbo_lf_done` (`idx 63 → 91`), then
    `li s8, 0; mv s9, s6` (`idx 91..93`). The guard top stays in `a4..a6`; no query, no memory write. -/
theorem bboLfBot_spec (leaf : Nat) (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 63))
    (hs2 : s.getReg .x18 = 0#64)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf) :
    ∃ t : MachineState,
      Steps signImage s 3 3 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93) ∧
      t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 leaf ∧
      RegsPreserved [.x24, .x25] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst0 := symRun_reloc bboSymLfChk bboIndepLfChk (bboSub 63 1 (by omega)) s hpc
    (by simp only [Result.obligs, bboSymLfChk.res, Oblig.all])
  set s1 := bboSymLfChk.res.st.toState s
    (bboSymLfChk.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 63) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 91) := by
    simp only [s1, SymState.toState_pc, bboSymLfChk.res, E.eval, CmpOp.eval, hs2, beq_self_eq_true,
      ↓reduceIte]; decide
  have hr1 : RegsPreserved [] s s1 := SymState.regsPreserved bboPresLfChk s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilLfChk s _
  have hst1 := symRun_reloc bboSymLfRedPost bboIndepLfRedPost (bboSub 91 2 (by omega)) s1 hpc1
    (by simp only [Result.obligs, bboSymLfRedPost.res, Oblig.all])
  set t := bboSymLfRedPost.res.st.toState s1
    (bboSymLfRedPost.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 91) - 0x1000#64))
  have hr2 : RegsPreserved [.x24, .x25] s1 t := SymState.regsPreserved bboPresLfRedPost s1 _
  have hm2 : ∀ a, t.getMem a = s1.getMem a := SymState.memEq_of_nil bboMemNilLfRedPost s1 _
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hr1 .x22 (by decide), hs6]
  refine ⟨t, Steps.of_eq (hst0.trans hst1) rfl rfl, ?_, ?_, ?_,
    hr1.trans hr2 (by simp) (fun _ h => h), fun a => by rw [hm2, hm1]⟩
  · simp only [t, SymState.toState_pc, bboSymLfRedPost.res, E.eval]; decide
  · simp only [t, SymState.toState_getReg, bboSymLfRedPost.res, RegFile.get, E.eval]
  · simp only [t, SymState.toState_getReg, bboSymLfRedPost.res, RegFile.get, E.eval, hs1_22]

/-- Leaf combine query + reduction: `li a3, 57; call ecall_hash_red; li s8, 0; mv s9, s6` (`idx 89..93`). -/
theorem bboLfQueryRed_spec (q : Query) (hqb : q.blocks = 1) (leaf : Nat) (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 89))
    (hx6 : s.getReg .x6 = ADDR_HBUF)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hq : mkQuery 1 le_rfl (fun j => if j < 6 then s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) else 0#64) = q) :
    SimRun signImage s (hQuery q) 30
      (fun t ans cost =>
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93) ∧
        t.getReg .x14 = nodeLo0 (chainNodeOf ans) ∧
        t.getReg .x15 = nodeLo1 (chainNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        RegsPreserved bboRedClob s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        cost.steps = 30 ∧ cost.cycles ≤ 32 + ORACLE_QUERY_RISCV_CYCLES ∧
        cost.blocks = 1 ∧ cost.calls = 1) := by
  have hst0 : Steps signImage s 1 1 (bboSymLfRedPre.res.st.toState s
      (bboSymLfRedPre.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 89) - 0x1000#64))) :=
    Steps.of_eq (symRun_reloc bboSymLfRedPre bboIndepLfRedPre (bboSub 89 1 (by omega)) s hpc
      (by simp only [Result.obligs, bboSymLfRedPre.res, Oblig.all])) rfl rfl
  set s1 := bboSymLfRedPre.res.st.toState s
    (bboSymLfRedPre.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 89) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 90) := by
    simp only [s1, SymState.toState_pc, bboSymLfRedPre.res, E.eval]; decide
  have hr1 : RegsPreserved [.x13] s s1 := SymState.regsPreserved bboPresLfRedPre s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilLfRedPre s _
  have hs1_13 : s1.getReg .x13 = 57#64 := by
    simp only [s1, SymState.toState_getReg, bboSymLfRedPre.res, RegFile.get, E.eval]
  have hst1 := bboCallRedLeaf s1 hpc1
  set s2 := (s1.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 91))).setPC
    AutoLayout.SG_PC_ecall_hash_red with hs2def
  have hr2 : RegsPreserved [.x1] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (c := [.x1]) (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm2 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    rw [hs2def, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs2_6 : s2.getReg .x6 = ADDR_HBUF := by rw [hr2 .x6 (by decide), hr1 .x6 (by decide), hx6]
  have hs2_13 : s2.getReg .x13 = 57#64 := by rw [hr2 .x13 (by decide), hs1_13]
  have hs2_1 : s2.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 91) := by
    rw [hs2def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hs2_1_even : (s2.getReg .x1).toNat % 2 = 0 := by rw [hs2_1]; decide
  have hs2_22 : s2.getReg .x22 = BitVec.ofNat 64 leaf := by
    rw [hr2 .x22 (by decide), hr1 .x22 (by decide), hs6]
  have hq2 : mkQuery 1 le_rfl (fun j => if j < 6 then s2.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) else 0#64) = q := by
    rw [← hq]; apply mkQuery_congr; intro j _; split_ifs <;> simp [hm2, hm1]
  have hPre := SimRun.steps_then (hst0.trans hst1)
    (ecallHashRed_spec q true hqb s2 rfl hs2_6 hs2_13 hs2_1_even hq2)
  have hPost : ∀ (u : MachineState) (ans : BitVec 256) (c1 : ExecCost),
      (∃ c', (u.pc = s2.getReg .x1 ∧
              u.getReg .x14 = nodeLo0 (chainNodeOf ans) ∧
              u.getReg .x15 = nodeLo1 (chainNodeOf ans) ∧
              u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
              RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x28, .x29, .x30] s2 u ∧
              MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s2 u ∧
              c'.steps = 26 ∧ c'.cycles ≤ 28 + ORACLE_QUERY_RISCV_CYCLES ∧
              c'.blocks = 1 ∧ c'.calls = 1) ∧
            c'.steps ≤ 26 ∧ c1 = (ExecCost.mk 2 2 0 0).add c') →
      c1.steps ≤ 2 + 26 →
      Steps signImage u 2 2
        (bboSymLfRedPost.res.st.toState u
          (bboSymLfRedPost.res.pc.eval u + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 91) - 0x1000#64))) := by
    intro u ans c1 ⟨c', ⟨hupc', _⟩, _, _⟩ _
    have hupc : u.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 91) := by rw [hupc', hs2_1]
    exact symRun_reloc bboSymLfRedPost bboIndepLfRedPost (bboSub 91 2 (by omega)) u hupc
      (by simp only [Result.obligs, bboSymLfRedPost.res, Oblig.all])
  refine (SimRun.then_steps hPre hPost).conseq (m₂ := 30) (by decide) ?_
  rintro t ans cost ⟨u, c1, ⟨c', ⟨_, h14, h15, h16, hru, hmu, hst', hcy', hbl', hca'⟩, _, rfl⟩, _, rfl, rfl⟩ _
  let pcT := bboSymLfRedPost.res.pc.eval u + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 91) - 0x1000#64)
  have hr4 : RegsPreserved [.x24, .x25] u (bboSymLfRedPost.res.st.toState u pcT) :=
    SymState.regsPreserved bboPresLfRedPost u pcT
  have hm4 : ∀ a, (bboSymLfRedPost.res.st.toState u pcT).getMem a = u.getMem a :=
    SymState.memEq_of_nil bboMemNilLfRedPost u pcT
  have hu22 : u.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hru .x22 (by decide), hs2_22]
  have hr12 : RegsPreserved [.x1, .x13] s s2 := hr1.trans (c := [.x1, .x13]) hr2 (by decide) (by decide)
  have hr1u : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30] s u :=
    hr12.trans (c := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30])
      hru (by decide) (by decide)
  refine ⟨?_, by rw [hr4 .x14 (by decide)]; exact h14, by rw [hr4 .x15 (by decide)]; exact h15,
    by rw [hr4 .x16 (by decide)]; exact h16, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [pcT, bboSymLfRedPost.res, E.eval]; decide
  · rw [SymState.toState_getReg]; dsimp only [bboSymLfRedPost.res, RegFile.get, E.eval]
  · rw [SymState.toState_getReg]; dsimp only [bboSymLfRedPost.res, RegFile.get, E.eval]; rw [hu22]
  · exact (hr1u.trans (c := bboRedClob) hr4 (by decide) (by decide)).mono (by decide)
  · intro a ha; rw [hm4 a, hmu a ha, hm2, hm1]
  · simp [ExecCost.add, hst']
  · simp only [ExecCost.add]; omega
  · simp [ExecCost.add, hbl']
  · simp [ExecCost.add, hca']

/-- Registers clobbered by the node-merge `ecall_hash_red` sequence (`bboNodeRed_spec`; keeps `s9 = x25`). -/
def bboNodeRedClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x28, .x29, .x30]

/-- Node merge query + reduction: `sltu a3, zero, s10; addi a3, a3, 56; call ecall_hash_red;
    addi s8, s8, 1; j bbo_climb` (`idx 151..156 → 93`), giving `ownerRed h ans` (`s10 = j = 4 - h`). -/
theorem bboNodeQueryRed_spec (q : Query) (hqb : q.blocks = 1) (h : Nat) (hh : h ≤ 4) (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151))
    (hx6 : s.getReg .x6 = ADDR_HBUF)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (4 - h))
    (hq : mkQuery 1 le_rfl (fun j => if j < 6 then s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) else 0#64) = q) :
    SimRun signImage s (hQuery q) 31
      (fun t ans cost =>
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93) ∧
        t.getReg .x14 = nodeLo0 (ownerRed h ans) ∧
        t.getReg .x15 = nodeLo1 (ownerRed h ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ownerRed h ans)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
        RegsPreserved bboNodeRedClob s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        cost.steps = 31 ∧ cost.cycles ≤ 33 + ORACLE_QUERY_RISCV_CYCLES ∧
        cost.blocks = 1 ∧ cost.calls = 1) := by
  have hst0 : Steps signImage s 2 2 (bboSymNodeRedPre.res.st.toState s
      (bboSymNodeRedPre.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151) - 0x1000#64))) :=
    Steps.of_eq (symRun_reloc bboSymNodeRedPre bboIndepNodeRedPre (bboSub 151 2 (by omega)) s hpc
      (by simp only [Result.obligs, bboSymNodeRedPre.res, Oblig.all])) rfl rfl
  set s1 := bboSymNodeRedPre.res.st.toState s
    (bboSymNodeRedPre.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 153) := by
    simp only [s1, SymState.toState_pc, bboSymNodeRedPre.res, E.eval]; decide
  have hr1 : RegsPreserved [.x13] s s1 := SymState.regsPreserved bboPresNodeRedPre s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilNodeRedPre s _
  have hs1_13 : s1.getReg .x13 = (if decide (h ≠ 4) then 57#64 else 56#64) := by
    simp only [s1, SymState.toState_getReg, bboSymNodeRedPre.res, RegFile.get, E.eval, hs10]
    interval_cases h <;> first | rfl | decide
  have hst1 := bboCallRedNode s1 hpc1
  set s2 := (s1.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 154))).setPC
    AutoLayout.SG_PC_ecall_hash_red with hs2def
  have hr2 : RegsPreserved [.x1] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (c := [.x1]) (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm2 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    rw [hs2def, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs2_6 : s2.getReg .x6 = ADDR_HBUF := by rw [hr2 .x6 (by decide), hr1 .x6 (by decide), hx6]
  have hs2_13 : s2.getReg .x13 = (if decide (h ≠ 4) then 57#64 else 56#64) := by
    rw [hr2 .x13 (by decide), hs1_13]
  have hs2_1 : s2.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 154) := by
    rw [hs2def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hs2_1_even : (s2.getReg .x1).toNat % 2 = 0 := by rw [hs2_1]; decide
  have hs2_24 : s2.getReg .x24 = BitVec.ofNat 64 h := by
    rw [hr2 .x24 (by decide), hr1 .x24 (by decide), hs8]
  have hq2 : mkQuery 1 le_rfl (fun j => if j < 6 then s2.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) else 0#64) = q := by
    rw [← hq]; apply mkQuery_congr; intro j _; split_ifs <;> simp [hm2, hm1]
  have hPre := SimRun.steps_then (hst0.trans hst1)
    (ecallHashRed_spec q (decide (h ≠ 4)) hqb s2 rfl hs2_6 hs2_13 hs2_1_even hq2)
  have hPost : ∀ (u : MachineState) (ans : BitVec 256) (c1 : ExecCost),
      (∃ c', (u.pc = s2.getReg .x1 ∧
              u.getReg .x14 = nodeLo0 (if decide (h ≠ 4) then chainNodeOf ans else merkleNodeOf ans) ∧
              u.getReg .x15 = nodeLo1 (if decide (h ≠ 4) then chainNodeOf ans else merkleNodeOf ans) ∧
              u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (if decide (h ≠ 4) then chainNodeOf ans else merkleNodeOf ans)) ∧
              RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x28, .x29, .x30] s2 u ∧
              MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s2 u ∧
              c'.steps = 26 ∧ c'.cycles ≤ 28 + ORACLE_QUERY_RISCV_CYCLES ∧
              c'.blocks = 1 ∧ c'.calls = 1) ∧
            c'.steps ≤ 26 ∧ c1 = (ExecCost.mk 3 3 0 0).add c') →
      c1.steps ≤ 3 + 26 →
      Steps signImage u 2 2
        (bboSymNodeRedPost.res.st.toState u
          (bboSymNodeRedPost.res.pc.eval u + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 154) - 0x1000#64))) := by
    intro u ans c1 ⟨c', ⟨hupc', _⟩, _, _⟩ _
    have hupc : u.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 154) := by rw [hupc', hs2_1]
    exact symRun_reloc bboSymNodeRedPost bboIndepNodeRedPost (bboSub 154 2 (by omega)) u hupc
      (by simp only [Result.obligs, bboSymNodeRedPost.res, Oblig.all])
  refine (SimRun.then_steps hPre hPost).conseq (m₂ := 31) (by decide) ?_
  rintro t ans cost ⟨u, c1, ⟨c', ⟨_, h14, h15, h16, hru, hmu, hst', hcy', hbl', hca'⟩, _, rfl⟩, _, rfl, rfl⟩ _
  let pcT := bboSymNodeRedPost.res.pc.eval u + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 154) - 0x1000#64)
  have hr4 : RegsPreserved [.x24] u (bboSymNodeRedPost.res.st.toState u pcT) :=
    SymState.regsPreserved bboPresNodeRedPost u pcT
  have hm4 : ∀ a, (bboSymNodeRedPost.res.st.toState u pcT).getMem a = u.getMem a :=
    SymState.memEq_of_nil bboMemNilNodeRedPost u pcT
  have hu24 : u.getReg .x24 = BitVec.ofNat 64 h := by rw [hru .x24 (by decide), hs2_24]
  have hred_eq : (if decide (h ≠ 4) then chainNodeOf ans else merkleNodeOf ans) = ownerRed h ans := by
    by_cases h4 : h = 4 <;> simp [h4, ownerRed]
  have hr12 : RegsPreserved [.x1, .x13] s s2 := hr1.trans (c := [.x1, .x13]) hr2 (by decide) (by decide)
  have hr1u : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30] s u :=
    hr12.trans (c := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30])
      hru (by decide) (by decide)
  refine ⟨?_,
    by rw [hr4 .x14 (by decide), h14, hred_eq],
    by rw [hr4 .x15 (by decide), h15, hred_eq],
    by rw [hr4 .x16 (by decide), h16, hred_eq],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [pcT, bboSymNodeRedPost.res, E.eval]; decide
  · rw [SymState.toState_getReg]; dsimp only [bboSymNodeRedPost.res, RegFile.get, E.eval, BinOp.eval]
    rw [hu24, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · exact (hr1u.trans (c := bboNodeRedClob) hr4 (by decide) (by decide)).mono (by decide)
  · intro a ha; rw [hm4 a, hmu a ha, hm2, hm1]
  · simp [ExecCost.add, hst']
  · simp only [ExecCost.add]; omega
  · simp [ExecCost.add, hbl']
  · simp [ExecCost.add, hca']

end ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase
