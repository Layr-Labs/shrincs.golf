import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerEdge

/-!
# `S = 2,899 B` `bgs_build_owner`: code slice, footprint, blocks, base specs (`BgsOwnerBase.lean`)

`bgs_build_owner` (`SG_PC_bgs_build_owner = 0x1ce0`, `231` insns of `signImage`, words `847..1078`) is Wave D's
routine with one delta, the bottom-leaf = guard-top rule (`CONTRACT_2899.md` §5.3): right after the leaf guard
call (`idx 69`) a new `beqz s2, bbo_lf_done` (`idx 70`) skips the whole `wireBgsLeaf` combine on the bottom layer
(`R_next = 0`), so the leaf node is the guard top itself; Wave D's zero-`R_next` branch (`beqz s2, bbo_lf_bot`, the
`j bbo_lf_hash` and the two `sd zero` words) is gone. Every word from `idx 107` (Wave D) moves to `idx 104`; only
the PC-relative words `69, 101, 143, 173, 210, 221` re-encode. The leaf guard now has `cap = 8` and
`bgs_edge_guard` derives `thr = [depth = 6]` (`step1NodeOf` on leaf-guard step `0`, `chainNodeOf` after).

Exports:
- `bboCodeLit`, `bboCode_len`, `codeAt_bgsBuildOwner_sign`, `bboSub`
- Footprint & bounds: `bgsBuildOwnerClob`, `bgsBuildOwnerScratchMem`, `bgsBuildOwnerMem`, `bboSubtreeMem`,
  `BgsDigitsAt`, `SkSeedAt`, `TStackSlot`, `CCapAt`, `RootArrayAt`, `ownerRed`, `ownerSlot`, `ownerNarr`,
  `bboMergeMaxSteps`, `bboMergeMaxCycles`, `bboMergeQueries`, `bboSubtreeSteps`, `bboSubtreeCycles`,
  `bboSubtreeQueries` (per-leaf `wireBgsLeaf` blocks `lb`), `bgsBuildOwnerMaxSteps`, `bgsBuildOwnerMaxCycles`
- All symbolic basic blocks (`allPcIndep` + `regFilePreserved` + `memNil`)
- `packHdr0` lemmas, `NarrAt` frame lemma `narrAt_keep`
- Base specs: `bboPrologue_spec`, `bboEpi_spec`, `bboPush_spec`, `bboEvenPrf_spec`, `bboOddSeed_spec`,
  `bboLfRed_spec` (`idx 100..104`, `hout_red(57)`), `bboLfBot_spec` (`idx 70 → 102 → 104`, bottom layer),
  `bboNodeRed_spec` (`idx 208..213 → 104`, `hout_red(56/57)`)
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

/-- Exact 231 RV64IM instructions of `bgs_build_owner` in `signImage` (`0x1d3c..0x20d8`, words `847..1078`). -/
def bboCodeLit : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x01613423#32, 0x01713823#32, 0x01813c23#32, 0x03913023#32,
  0x03a13423#32, 0x03b13823#32, 0x00000b13#32, 0x04000b93#32, 0x001b7293#32, 0x08029063#32,
  0x00001337#32, 0x10100293#32, 0x00c41393#32, 0x0072e2b3#32, 0x001b5393#32, 0x01039393#32,
  0x0072e2b3#32, 0x00533023#32, 0x00933423#32, 0x01003383#32, 0x01803e03#32, 0x00733823#32,
  0x01c33c23#32, 0x02033023#32, 0x02033423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32,
  0x00001537#32, 0x04000593#32, 0x20050613#32, 0x00000073#32, 0x00001337#32, 0x20033703#32,
  0x20833783#32, 0x21033383#32, 0x21833e03#32, 0x00003337#32, 0xa0733023#32, 0xa1c33423#32,
  0x0100006f#32, 0x00003337#32, 0xa0033703#32, 0xa0833783#32, 0x00000813#32, 0x30000513#32,
  0x00c41393#32, 0x00756533#32, 0x010b1393#32, 0x00756533#32, 0x00600393#32, 0x01c39393#32,
  0x00756533#32, 0x00048593#32, 0x000012b7#32, 0x3262c603#32, 0xfff00693#32, 0x013b1863#32,
  0x000012b7#32, 0x3062c683#32, 0x00040893#32, 0xe81ff0ef#32, 0x06090e63#32, 0x00001337#32,
  0x40000293#32, 0x00c41393#32, 0x0072e2b3#32, 0x010b1393#32, 0x0072e2b3#32, 0x02881393#32,
  0x0072e2b3#32, 0x00933423#32, 0x00e33823#32, 0x00f33c23#32, 0x02033823#32, 0x02033c23#32,
  0x005b1393#32, 0x007903b3#32, 0x0003be03#32, 0x0083be83#32, 0x0103bf03#32, 0x03c33023#32,
  0x03d33423#32, 0x029f1f13#32, 0x01e2e2b3#32, 0x00533023#32, 0x00000293#32, 0x00001537#32,
  0x04000593#32, 0x20050613#32, 0x00000073#32, 0x03900513#32, 0xd91ff0ef#32, 0x00000c13#32,
  0x000b0c93#32, 0x001cf293#32, 0x18028863#32, 0x02e13c23#32, 0x04f13023#32, 0x05013423#32,
  0x00500293#32, 0x41828d33#32, 0xfff00d93#32, 0x0009c663#32, 0x0189ddb3#32, 0x001dcd93#32,
  0x000012b7#32, 0x005c1313#32, 0x006282b3#32, 0x6002b703#32, 0x6082b783#32, 0x6102b803#32,
  0x30000513#32, 0x00c41393#32, 0x00756533#32, 0xfffc8393#32, 0x01039393#32, 0x00756533#32,
  0x01cd1393#32, 0x00756533#32, 0x00048593#32, 0x000012b7#32, 0x01a282b3#32, 0x3202c603#32,
  0xfff00693#32, 0xfffc8393#32, 0x01b39a63#32, 0x000012b7#32, 0x01a282b3#32, 0x3002c683#32,
  0x01aa08b3#32, 0xd69ff0ef#32, 0x000012b7#32, 0x005c1313#32, 0x006282b3#32, 0x60e2b023#32,
  0x60f2b423#32, 0x6102b823#32, 0x03813703#32, 0x04013783#32, 0x04813803#32, 0x30000513#32,
  0x00c41393#32, 0x00756533#32, 0x010c9393#32, 0x00756533#32, 0x01cd1393#32, 0x00756533#32,
  0x00048593#32, 0x000012b7#32, 0x01a282b3#32, 0x3202c603#32, 0xfff00693#32, 0x01bc9a63#32,
  0x000012b7#32, 0x01a282b3#32, 0x3002c683#32, 0x01aa08b3#32, 0xcfdff0ef#32, 0x000013b7#32,
  0x005c1313#32, 0x006383b3#32, 0x6003be03#32, 0x6083be83#32, 0x6103bf03#32, 0x001cdc93#32,
  0x00001337#32, 0x50000293#32, 0x00c41393#32, 0x0072e2b3#32, 0x010c9393#32, 0x0072e2b3#32,
  0x01cd1393#32, 0x0072e2b3#32, 0x028f1f13#32, 0x01e2e2b3#32, 0x02981f13#32, 0x01e2e2b3#32,
  0x00533023#32, 0x00933423#32, 0x01c33823#32, 0x01d33c23#32, 0x02e33023#32, 0x02f33423#32,
  0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x20050613#32,
  0x00000073#32, 0x01a03533#32, 0x03850513#32, 0xbfdff0ef#32, 0x001c0c13#32, 0xe71ff06f#32,
  0x000012b7#32, 0x005c1313#32, 0x006282b3#32, 0x60e2b023#32, 0x60f2b423#32, 0x6102b823#32,
  0x001b0b13#32, 0xcf7b4ae3#32, 0x00013083#32, 0x00813b03#32, 0x01013b83#32, 0x01813c03#32,
  0x02013c83#32, 0x02813d03#32, 0x03013d83#32, 0x05010113#32, 0x00008067#32]

theorem bboCode_len : bboCodeLit.length = 215 := rfl

set_option maxRecDepth 8000 in
private theorem bboCode_take_eq :
    (signImage.code.drop ((SG_PC_bgs_build_owner.toNat - 0x1000) / 4)).take bboCodeLit.length =
      bboCodeLit := by
  change (signCode.drop 732).take 215 = bboCodeLit
  rfl

theorem codeAt_bgsBuildOwner_sign : CodeAt signImage SG_PC_bgs_build_owner bboCodeLit :=
  CodeAt.of_take (by decide) (by decide) (by rw [bboCode_len]; decide) bboCode_take_eq

theorem bboSub (i len : Nat) (h : i + len ≤ 215) :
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

/-- `ADDR_DIGITS[0..6]` holds the 7 BGS digits of `d`. -/
def BgsDigitsAt (s : MachineState) (d : BgsDigits) : Prop :=
  ∀ j (hj : j < 7), s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = BitVec.ofNat 8 (d ⟨j, hj⟩).val

/-- Secret seed `skSeed` sits at `[16, 32)`. -/
def SkSeedAt (s : MachineState) (skSeed : BitVec 128) : Prop :=
  s.getMem 16#64 = skSeed.extractLsb' 0 64 ∧ s.getMem 24#64 = skSeed.extractLsb' 64 64

/-- One 32B-strided `ADDR_TSTACK` slot at `slot`. -/
def TStackSlot (s : MachineState) (slot : Nat) (nd : Node) : Prop :=
  s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot)) = nodeLo0 nd ∧
  s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + 8)) = nodeLo1 nd ∧
  s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + 16)) = BitVec.ofNat 64 (nodeHiBit nd)

/-- `ADDR_CCAP[0..6]` holds `bgsCap j` (`[3, 4, 5, 6, 7, 7, 8]`); same as `TablesAndCtrs.CCapTableAt`. -/
def CCapAt (s : MachineState) : Prop :=
  ∀ j < 7, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)

/-- A 32-byte-strided array at `ptr` holds the `merkleNodeOf` reductions of the raw owner roots `rs`
    (the layout `bgs_build_owner` reads as `R_next[lf]`). -/
def RootArrayAt (s : MachineState) (ptr : Word) (rs : List (BitVec 256)) : Prop :=
  ∀ i < rs.length,
    s.getMem (ptr + BitVec.ofNat 64 (32 * i)) = nodeLo0 (merkleNodeOf (rs.getD i 0)) ∧
    s.getMem (ptr + BitVec.ofNat 64 (32 * i + 8)) = nodeLo1 (merkleNodeOf (rs.getD i 0)) ∧
    s.getMem (ptr + BitVec.ofNat 64 (32 * i + 16)) =
      BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (rs.getD i 0)))

/-- Register reduction the machine applies to a height-`h` owner-subtree answer: the merge at depth
    `j = 5 - h` uses `hout_red(56 + [j ≠ 0])`, i.e. `merkleNodeOf` at the owner root (`h = 5`). -/
def ownerRed (h : Nat) (a : BitVec 256) : Node := if h = 5 then merkleNodeOf a else chainNodeOf a

/-- `NARR` slot of the saved node at depth `d ∈ 0..6` of owner layer `layer`
    (`d < 6`: edge guard `13 + 6 layer + d`; `d = 6`: leaf guard `layer`). -/
def ownerSlot (layer d : Nat) : Nat := if d < 6 then narrEdge layer d else narrLeafGuard layer

/-- The two `NARR` ranges an open owner of `layer` writes (leaf guard, and the 6 contiguous edge guards). -/
def ownerNarr (layer : Nat) : List (Nat × Nat) :=
  [narrRange (narrLeafGuard layer), (0x3000 + 32 * narrEdge layer 0, 0x3000 + 32 * narrEdge layer 5 + 24)]

/-- Registers clobbered by the `hout_red` call sequences (`bboLfRed_spec`, `bboNodeRed_spec`). -/
def bboRedClob : List Reg := [.x1, .x6, .x7, .x10, .x14, .x15, .x16, .x24, .x25, .x28, .x29]

/-- Step/cycle/query bounds for `bgs_build_owner` (`run_chain` `26/158` per step, `hout_red`). The per-leaf bounds
    are `340` steps / `1528` cycles (`cap = 8` leaf guard), so a 2-leaf pair costs `2·340 + 53` / `2·1528 + 182`. -/
def bboMergeMaxSteps (h : Nat) : Nat := 248 + 52 * bgsCap (5 - h)
def bboMergeMaxCycles (h : Nat) : Nat := 380 + 316 * bgsCap (5 - h)
def bboMergeQueries (h : Nat) : Nat := 2 * bgsCap (5 - h) + 1

def bboSubtreeSteps : Nat → Nat
  | 0 => 733 + bboMergeMaxSteps 0
  | k + 1 => 2 * bboSubtreeSteps k + 10 + bboMergeMaxSteps (k + 1)

def bboSubtreeCycles : Nat → Nat
  | 0 => 3238 + bboMergeMaxCycles 0
  | k + 1 => 2 * bboSubtreeCycles k + 10 + bboMergeMaxCycles (k + 1)

/-- Exact queries of a height-`k + 1` subtree; `lb` = `wireBgsLeaf` blocks per leaf (`Scheme.leafHashBlocks`). -/
def bboSubtreeQueries (lb : Nat) : Nat → Nat
  | 0 => 1 + 2 * (8 + lb) + bboMergeQueries 0
  | k + 1 => 2 * bboSubtreeQueries lb k + bboMergeQueries (k + 1)

def bgsBuildOwnerMaxSteps : Nat := 10 + bboSubtreeSteps 5 + 10 + 9
def bgsBuildOwnerMaxCycles : Nat := 10 + bboSubtreeCycles 5 + 10 + 9

theorem bboSubtreeQueries_five : bboSubtreeQueries 1 5 = BGS_OWNER_BLOCKS := by decide
theorem bboSubtreeQueries_five_bot : bboSubtreeQueries 0 5 = BGS_OWNER7_BLOCKS := by decide
/-- The machine's query count equals the scheme's (`Scheme.ownerBlocks`: `1501`, bottom layer `1437`). -/
theorem bboSubtreeQueries_ownerBlocks (rNext : Option (List (BitVec 256))) :
    bboSubtreeQueries (leafHashBlocks rNext) 5 = ownerBlocks rNext := by
  cases rNext <;> simp only [leafHashBlocks, ownerBlocks, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, ↓reduceIte] <;> decide
theorem bgsBuildOwnerMaxSteps_eq : bgsBuildOwnerMaxSteps = 60999 := by decide
theorem bgsBuildOwnerMaxCycles_eq : bgsBuildOwnerMaxCycles = 259035 := by decide
theorem bgsBuildOwnerMaxSteps_le : bgsBuildOwnerMaxSteps ≤ 70000 := by decide
theorem bgsBuildOwnerMaxCycles_le : bgsBuildOwnerMaxCycles ≤ 300000 := by decide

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
    SECTION 2: Symbolic Basic Blocks of `bgs_build_owner` (all ≤ 14 insns)
    ============================================================================ -/

def bboBlkPrologue : List (BitVec 32) := (bboCodeLit.drop 0).take 10
def bboBlkParity : List (BitVec 32) := (bboCodeLit.drop 10).take 2
def bboBlkPrfA : List (BitVec 32) := (bboCodeLit.drop 12).take 13
def bboBlkPrfB : List (BitVec 32) := (bboCodeLit.drop 25).take 8
def bboBlkPrfPost : List (BitVec 32) := (bboCodeLit.drop 34).take 9
def bboBlkOdd : List (BitVec 32) := (bboCodeLit.drop 43).take 3
def bboBlkLgPre : List (BitVec 32) := (bboCodeLit.drop 46).take 11
def bboBlkLgChk : List (BitVec 32) := (bboCodeLit.drop 58).take 2
def bboBlkLgSvPre : List (BitVec 32) := (bboCodeLit.drop 60).take 1
def bboBlkLgSvPost : List (BitVec 32) := (bboCodeLit.drop 62).take 1
def bboBlkLfChk : List (BitVec 32) := (bboCodeLit.drop 64).take 1
def bboBlkLfPre : List (BitVec 32) := (bboCodeLit.drop 65).take 13
def bboBlkLfNext : List (BitVec 32) := (bboCodeLit.drop 78).take 9
def bboBlkLfHash : List (BitVec 32) := (bboCodeLit.drop 87).take 5
def bboBlkLfRedPre : List (BitVec 32) := (bboCodeLit.drop 93).take 1
def bboBlkLfRedPost : List (BitVec 32) := (bboCodeLit.drop 95).take 2
def bboBlkClimbChk : List (BitVec 32) := (bboCodeLit.drop 97).take 2
def bboBlkClimbHdr : List (BitVec 32) := (bboCodeLit.drop 99).take 7
def bboBlkClimbSt : List (BitVec 32) := (bboCodeLit.drop 106).take 2
def bboBlkGlPreA : List (BitVec 32) := (bboCodeLit.drop 108).take 6
def bboBlkGlPreB : List (BitVec 32) := (bboCodeLit.drop 114).take 11
def bboBlkGlChk : List (BitVec 32) := (bboCodeLit.drop 126).take 3
def bboBlkGlSvPre : List (BitVec 32) := (bboCodeLit.drop 129).take 2
def bboBlkGlSvPost : List (BitVec 32) := (bboCodeLit.drop 132).take 1
def bboBlkGrStore : List (BitVec 32) := (bboCodeLit.drop 134).take 6
def bboBlkGrLoad : List (BitVec 32) := (bboCodeLit.drop 140).take 3
def bboBlkGrPreB : List (BitVec 32) := (bboCodeLit.drop 143).take 10
def bboBlkGrChk : List (BitVec 32) := (bboCodeLit.drop 154).take 2
def bboBlkGrSvPre : List (BitVec 32) := (bboCodeLit.drop 156).take 2
def bboBlkGrSvPost : List (BitVec 32) := (bboCodeLit.drop 159).take 1
def bboBlkNodeA : List (BitVec 32) := (bboCodeLit.drop 161).take 7
def bboBlkNodeB : List (BitVec 32) := (bboCodeLit.drop 168).take 12
def bboBlkNodeC : List (BitVec 32) := (bboCodeLit.drop 180).take 12
def bboBlkNodeRedPre : List (BitVec 32) := (bboCodeLit.drop 193).take 2
def bboBlkNodeRedPost : List (BitVec 32) := (bboCodeLit.drop 196).take 2
def bboBlkPush : List (BitVec 32) := (bboCodeLit.drop 198).take 8
def bboBlkEpi : List (BitVec 32) := (bboCodeLit.drop 206).take 8

shrincs_block bboSymPrologue := symRun {} bboBlkPrologue 0x1000#64 16
shrincs_block bboSymParity := symRun {} bboBlkParity 0x1000#64 4
shrincs_block bboSymPrfA := symRun {} bboBlkPrfA 0x1000#64 16
shrincs_block bboSymPrfB := symRun {} bboBlkPrfB 0x1000#64 12
shrincs_block bboSymPrfPost := symRun {} bboBlkPrfPost 0x1000#64 16
shrincs_block bboSymOdd := symRun {} bboBlkOdd 0x1000#64 8
shrincs_block bboSymLgPre := symRun {} bboBlkLgPre 0x1000#64 16
shrincs_block bboSymLgChk := symRun {} bboBlkLgChk 0x1000#64 8
shrincs_block bboSymLgSvPre := symRun {} bboBlkLgSvPre 0x1000#64 8
shrincs_block bboSymLgSvPost := symRun {} bboBlkLgSvPost 0x1000#64 8
shrincs_block bboSymLfChk := symRun {} bboBlkLfChk 0x1000#64 4
shrincs_block bboSymLfPre := symRun {} bboBlkLfPre 0x1000#64 20
shrincs_block bboSymLfNext := symRun {} bboBlkLfNext 0x1000#64 16
shrincs_block bboSymLfHash := symRun {} bboBlkLfHash 0x1000#64 12
shrincs_block bboSymLfRedPre := symRun {} bboBlkLfRedPre 0x1000#64 4
shrincs_block bboSymLfRedPost := symRun {} bboBlkLfRedPost 0x1000#64 4
shrincs_block bboSymClimbChk := symRun {} bboBlkClimbChk 0x1000#64 8
shrincs_block bboSymClimbHdr := symRun {} bboBlkClimbHdr 0x1000#64 12
shrincs_block bboSymClimbSt := symRun {} bboBlkClimbSt 0x1000#64 8
shrincs_block bboSymGlPreA := symRun {} bboBlkGlPreA 0x1000#64 12
shrincs_block bboSymGlPreB := symRun {} bboBlkGlPreB 0x1000#64 16
shrincs_block bboSymGlChk := symRun {} bboBlkGlChk 0x1000#64 8
shrincs_block bboSymGlSvPre := symRun {} bboBlkGlSvPre 0x1000#64 8
shrincs_block bboSymGlSvPost := symRun {} bboBlkGlSvPost 0x1000#64 8
shrincs_block bboSymGrStore := symRun {} bboBlkGrStore 0x1000#64 12
shrincs_block bboSymGrLoad := symRun {} bboBlkGrLoad 0x1000#64 8
shrincs_block bboSymGrPreB := symRun {} bboBlkGrPreB 0x1000#64 16
shrincs_block bboSymGrChk := symRun {} bboBlkGrChk 0x1000#64 8
shrincs_block bboSymGrSvPre := symRun {} bboBlkGrSvPre 0x1000#64 8
shrincs_block bboSymGrSvPost := symRun {} bboBlkGrSvPost 0x1000#64 8
shrincs_block bboSymNodeA := symRun {} bboBlkNodeA 0x1000#64 12
shrincs_block bboSymNodeB := symRun {} bboBlkNodeB 0x1000#64 16
shrincs_block bboSymNodeC := symRun {} bboBlkNodeC 0x1000#64 20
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
theorem bboIndepLfHash : allPcIndep bboBlkLfHash = true := rfl
theorem bboIndepLfRedPre : allPcIndep bboBlkLfRedPre = true := rfl
theorem bboIndepLfRedPost : allPcIndep bboBlkLfRedPost = true := rfl
theorem bboIndepClimbChk : allPcIndep bboBlkClimbChk = true := rfl
theorem bboIndepClimbHdr : allPcIndep bboBlkClimbHdr = true := rfl
theorem bboIndepClimbSt : allPcIndep bboBlkClimbSt = true := rfl
theorem bboIndepGlPreA : allPcIndep bboBlkGlPreA = true := rfl
theorem bboIndepGlPreB : allPcIndep bboBlkGlPreB = true := rfl
theorem bboIndepGlChk : allPcIndep bboBlkGlChk = true := rfl
theorem bboIndepGlSvPre : allPcIndep bboBlkGlSvPre = true := rfl
theorem bboIndepGlSvPost : allPcIndep bboBlkGlSvPost = true := rfl
theorem bboIndepGrStore : allPcIndep bboBlkGrStore = true := rfl
theorem bboIndepGrLoad : allPcIndep bboBlkGrLoad = true := rfl
theorem bboIndepGrPreB : allPcIndep bboBlkGrPreB = true := rfl
theorem bboIndepGrChk : allPcIndep bboBlkGrChk = true := rfl
theorem bboIndepGrSvPre : allPcIndep bboBlkGrSvPre = true := rfl
theorem bboIndepGrSvPost : allPcIndep bboBlkGrSvPost = true := rfl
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
theorem bboPresPrfB : regFilePreserved [.x5, .x10, .x11, .x12] bboSymPrfB.res.st.regs = true := rfl
theorem bboPresPrfPost : regFilePreserved [.x6, .x7, .x14, .x15, .x28] bboSymPrfPost.res.st.regs = true := rfl
theorem bboPresOdd : regFilePreserved [.x6, .x14, .x15] bboSymOdd.res.st.regs = true := rfl
theorem bboPresLgPre : regFilePreserved [.x5, .x7, .x10, .x11, .x16] bboSymLgPre.res.st.regs = true := rfl
theorem bboPresLgChk : regFilePreserved [.x13] bboSymLgChk.res.st.regs = true := rfl
theorem bboPresLgSvPre : regFilePreserved [.x5] bboSymLgSvPre.res.st.regs = true := rfl
theorem bboPresLgSvPost : regFilePreserved [.x17] bboSymLgSvPost.res.st.regs = true := rfl
theorem bboPresLfChk : regFilePreserved [] bboSymLfChk.res.st.regs = true := rfl
theorem bboPresLfPre : regFilePreserved [.x5, .x6, .x7] bboSymLfPre.res.st.regs = true := rfl
theorem bboPresLfNext : regFilePreserved [.x5, .x7, .x28, .x29, .x30] bboSymLfNext.res.st.regs = true := rfl
theorem bboPresLfHash : regFilePreserved [.x5, .x10, .x11, .x12] bboSymLfHash.res.st.regs = true := rfl
theorem bboPresLfRedPre : regFilePreserved [.x10] bboSymLfRedPre.res.st.regs = true := rfl
theorem bboPresLfRedPost : regFilePreserved [.x24, .x25] bboSymLfRedPost.res.st.regs = true := rfl
theorem bboPresClimbChk : regFilePreserved [.x5] bboSymClimbChk.res.st.regs = true := rfl
theorem bboPresClimbHdr : regFilePreserved [.x5, .x26, .x27] bboSymClimbHdr.res.st.regs = true := rfl
theorem bboPresClimbSt : regFilePreserved [.x27] bboSymClimbSt.res.st.regs = true := rfl
theorem bboPresGlPreA : regFilePreserved [.x5, .x6, .x14, .x15, .x16] bboSymGlPreA.res.st.regs = true := rfl
theorem bboPresGlPreB : regFilePreserved [.x5, .x7, .x10, .x11] bboSymGlPreB.res.st.regs = true := rfl
theorem bboPresGlChk : regFilePreserved [.x7, .x13] bboSymGlChk.res.st.regs = true := rfl
theorem bboPresGlSvPre : regFilePreserved [.x5] bboSymGlSvPre.res.st.regs = true := rfl
theorem bboPresGlSvPost : regFilePreserved [.x17] bboSymGlSvPost.res.st.regs = true := rfl
theorem bboPresGrStore : regFilePreserved [.x5, .x6] bboSymGrStore.res.st.regs = true := rfl
theorem bboPresGrLoad : regFilePreserved [.x14, .x15, .x16] bboSymGrLoad.res.st.regs = true := rfl
theorem bboPresGrPreB : regFilePreserved [.x5, .x7, .x10, .x11] bboSymGrPreB.res.st.regs = true := rfl
theorem bboPresGrChk : regFilePreserved [.x13] bboSymGrChk.res.st.regs = true := rfl
theorem bboPresGrSvPre : regFilePreserved [.x5] bboSymGrSvPre.res.st.regs = true := rfl
theorem bboPresGrSvPost : regFilePreserved [.x17] bboSymGrSvPost.res.st.regs = true := rfl
theorem bboPresNodeA : regFilePreserved [.x6, .x7, .x25, .x28, .x29, .x30] bboSymNodeA.res.st.regs = true := rfl
theorem bboPresNodeB : regFilePreserved [.x5, .x6, .x7, .x30] bboSymNodeB.res.st.regs = true := rfl
theorem bboPresNodeC : regFilePreserved [.x5, .x10, .x11, .x12] bboSymNodeC.res.st.regs = true := rfl
theorem bboPresNodeRedPre : regFilePreserved [.x10] bboSymNodeRedPre.res.st.regs = true := rfl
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
theorem bboMemNilGlPreB : bboSymGlPreB.res.st.mem = [] := rfl
theorem bboMemNilGlChk : bboSymGlChk.res.st.mem = [] := rfl
theorem bboMemNilGlSvPre : bboSymGlSvPre.res.st.mem = [] := rfl
theorem bboMemNilGlSvPost : bboSymGlSvPost.res.st.mem = [] := rfl
theorem bboMemNilGrLoad : bboSymGrLoad.res.st.mem = [] := rfl
theorem bboMemNilGrPreB : bboSymGrPreB.res.st.mem = [] := rfl
theorem bboMemNilGrChk : bboSymGrChk.res.st.mem = [] := rfl
theorem bboMemNilGrSvPre : bboSymGrSvPre.res.st.mem = [] := rfl
theorem bboMemNilGrSvPost : bboSymGrSvPost.res.st.mem = [] := rfl
theorem bboMemNilNodeA : bboSymNodeA.res.st.mem = [] := rfl
theorem bboMemNilNodeB : bboSymNodeB.res.st.mem = [] := rfl
theorem bboMemNilNodeRedPre : bboSymNodeRedPre.res.st.mem = [] := rfl
theorem bboMemNilNodeRedPost : bboSymNodeRedPost.res.st.mem = [] := rfl
theorem bboMemNilEpi : bboSymEpi.res.st.mem = [] := rfl

theorem bboEcallPrf  : bboCodeLit[33]?  = some 0x00000073#32 := rfl
theorem bboEcallLeaf : bboCodeLit[92]? = some 0x00000073#32 := rfl
theorem bboEcallNode : bboCodeLit[192]? = some 0x00000073#32 := rfl
theorem bboRetCode   : bboCodeLit[214]? = some 0x00008067#32 := rfl

theorem bboCallBegLeaf : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 63) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 64))).setPC
      AutoLayout.SG_PC_bgs_edge_guard) :=
  Steps.of_jal_ra_code codeAt_bgsBuildOwner_sign 63 0xe81ff0ef#32 _ rfl rfl _ _ rfl (by decide)

theorem bboCallBegLeft : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 133) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 134))).setPC
      AutoLayout.SG_PC_bgs_edge_guard) :=
  Steps.of_jal_ra_code codeAt_bgsBuildOwner_sign 133 0xd69ff0ef#32 _ rfl rfl _ _ rfl (by decide)

theorem bboCallBegRight : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 160) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 161))).setPC
      AutoLayout.SG_PC_bgs_edge_guard) :=
  Steps.of_jal_ra_code codeAt_bgsBuildOwner_sign 160 0xcfdff0ef#32 _ rfl rfl _ _ rfl (by decide)

theorem bboCallRedLeaf : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 94) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 95))).setPC
      AutoLayout.SG_PC_hout_red) :=
  Steps.of_jal_ra_code codeAt_bgsBuildOwner_sign 94 0xd91ff0ef#32 _ rfl rfl _ _ rfl (by decide)

theorem bboCallRedNode : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 195) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 196))).setPC
      AutoLayout.SG_PC_hout_red) :=
  Steps.of_jal_ra_code codeAt_bgsBuildOwner_sign 195 0xbfdff0ef#32 _ rfl rfl _ _ rfl (by decide)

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
    (hsp_lo : 0x6050 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ t : MachineState,
      Steps signImage s 10 10 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10) ∧
      t.getReg .x2 = s.getReg .x2 + 0xffffffffffffffb0#64 ∧
      t.getReg .x22 = 0#64 ∧
      t.getReg .x23 = 64#64 ∧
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
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x6050 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 206))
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
  have hsub : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 206)) bboBlkEpi :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 206 8 (by rw [bboCode_len]; omega)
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
    (bboSymEpi.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 206) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 214) := by
    dsimp only [s1]; rw [SymState.toState_pc]; dsimp only [bboSymEpi.res, E.eval]; decide
  have hst1 := Steps.of_ret codeAt_bgsBuildOwner_sign 214 bboRetCode s1 hpc1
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

/-- When at `bbo_climb` (`[104]`) with even `s9` (`idx % 2 = 0`), branches to `bbo_push` (`[213]`),
    stores `(a4, a5, a6)` to `TSTACK[s8]`, increments `s6`, and branches to `[10]` if `s6 + 1 < 64`
    or falls through to `[222]` if `s6 + 1 = 64`. -/
theorem bboPush_spec (slot leaf nidx : Nat) (nd : Node)
    (hslot : slot < 8) (hlf : leaf < 64) (hn : nidx < 64) (heven : nidx % 2 = 0)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 97))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs7 : s.getReg .x23 = 64#64)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 slot)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 nidx)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ t : MachineState,
      Steps signImage s 10 10 t ∧
      t.pc = (if leaf + 1 < 64
              then SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10)
              else SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 206)) ∧
      t.getReg .x22 = BitVec.ofNat 64 (leaf + 1) ∧
      TStackSlot t slot nd ∧
      RegsPreserved [.x5, .x6, .x22] s t ∧
      MemEqOutside [(0x1600 + 32 * slot, 0x1600 + 32 * slot + 24)] s t := by
  have hsubChk : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 97)) bboBlkClimbChk :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 97 2 (by rw [bboCode_len]; omega)
  have hsubPush : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 198)) bboBlkPush :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 198 8 (by rw [bboCode_len]; omega)
  have hoblChk : bboSymClimbChk.res.obligs s := by
    simp only [Result.obligs, bboSymClimbChk.res, Oblig.all]
  have hst0 := symRun_reloc bboSymClimbChk bboIndepClimbChk hsubChk s hpc hoblChk
  set s1 := bboSymClimbChk.res.st.toState s
    (bboSymClimbChk.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 97) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 198) := by
    simp only [s1, SymState.toState_pc, bboSymClimbChk.res, E.eval, CmpOp.eval, BinOp.eval, hs9]
    rw [bv_and1_eq_mod2 (by omega), heven]; decide
  have hr0 : RegsPreserved [.x5] s s1 := SymState.regsPreserved bboPresClimbChk s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilClimbChk s _
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hr0 .x22 (by decide), hs6]
  have hs1_23 : s1.getReg .x23 = 64#64 := by rw [hr0 .x23 (by decide), hs7]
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
    (bboSymPush.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 198) - 0x1000#64))
  have hr1 : RegsPreserved [.x5, .x6, .x22] s1 t := SymState.regsPreserved bboPresPush s1 _
  have hlt_slt : BitVec.slt (BitVec.ofNat 64 leaf + 1#64) 64#64 = decide (leaf + 1 < 64) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, show (64#64 : Word) = BitVec.ofNat 64 64 by rfl,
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
    by_cases hlt : leaf + 1 < 64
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
    SimRun signImage s (hQuery (wireBgsPrf pos 0 layer owner pair skSeed)) 33
      (fun t ans cost =>
        let s0 := seedNode (ans.extractLsb' 0 128)
        let s1 := seedNode (ans.extractLsb' 128 128)
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 46) ∧
        t.getReg .x14 = nodeLo0 s0 ∧
        t.getReg .x15 = nodeLo1 s0 ∧
        t.getMem ADDR_ODD_SEED = nodeLo0 s1 ∧
        t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 s1 ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
        cost = ⟨33, 162, 1, 1⟩) := by
  have hsubPar : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10)) bboBlkParity :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 10 2 (by rw [bboCode_len]; omega)
  have hsubA : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 12)) bboBlkPrfA :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 12 13 (by rw [bboCode_len]; omega)
  have hsubB : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 25)) bboBlkPrfB :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 25 8 (by rw [bboCode_len]; omega)
  have hsubPost : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 34)) bboBlkPrfPost :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 34 9 (by rw [bboCode_len]; omega)
  -- 1. [10..11] parity check (even -> fall through to [12])
  have hst0 := symRun_reloc bboSymParity bboIndepParity hsubPar s hpc
    (by simp only [Result.obligs, bboSymParity.res, Oblig.all])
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
  have hstA := symRun_reloc bboSymPrfA bboIndepPrfA hsubA s1 hpc1
    (by simp only [Result.obligs, bboSymPrfA.res, Oblig.all])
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
  -- 3. [25..33] PrfB: HBUF[32..56] = 0 + ecall args
  have hstB := symRun_reloc bboSymPrfB bboIndepPrfB hsubB s2 hpc2
    (by simp only [Result.obligs, bboSymPrfB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_x6, ADDR_HBUF]
        decide)
  set s3 := bboSymPrfB.res.st.toState s2
    (bboSymPrfB.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
  have hpc3 : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 33) := by
    dsimp only [s3]; rw [SymState.toState_pc]; dsimp only [bboSymPrfB.res, E.eval]; decide
  have hrB : RegsPreserved [.x5, .x10, .x11, .x12] s2 s3 := SymState.regsPreserved bboPresPrfB s2 _
  have hs3_x5  : s3.getReg .x5  = 0#64 := by dsimp only [s3]; rw [SymState.toState_getReg]; dsimp only [bboSymPrfB.res, RegFile.get, E.eval]
  have hs3_x10 : s3.getReg .x10 = ADDR_HBUF := by dsimp only [s3]; rw [SymState.toState_getReg]; dsimp only [bboSymPrfB.res, RegFile.get, E.eval]; rfl
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 64 := by dsimp only [s3]; rw [SymState.toState_getReg]; dsimp only [bboSymPrfB.res, RegFile.get, E.eval]
  have hs3_x12 : s3.getReg .x12 = ADDR_HOUT := by dsimp only [s3]; rw [SymState.toState_getReg]; dsimp only [bboSymPrfB.res, RegFile.get, E.eval]; rfl
  have hmemB : MemEqOutside [(0x1000, 0x1040)] s2 s3 := by
    intro a ha
    have hout := ha (0x1000, 0x1040) (by simp)
    have h32 : a ≠ ADDR_HBUF + 32#64 := by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout
    have h40 : a ≠ ADDR_HBUF + 40#64 := by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout
    have h48 : a ≠ ADDR_HBUF + 48#64 := by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout
    have h56 : a ≠ ADDR_HBUF + 56#64 := by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout
    simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
    rw [if_neg h56, if_neg h48, if_neg h40, if_neg h32]
  -- 4. [34] ecall hash (wireBgsPrf)
  have hfEcall : fetch signImage s3 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_bgsBuildOwner_sign 33 _ bboEcallPrf s3 hpc3, decode_ecall]
  have hvalid : hashArgumentsValid s3 = true :=
    hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_x10 hs3_x11 hs3_x12
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s3 = wireBgsPrf pos 0 layer owner pair skSeed := by
    rw [hashInput_eq_mkQuery s3 ADDR_HBUF 1 (by decide) hs3_x10 hs3_x11 (by decide) (by decide)]
    unfold wireBgsPrf wirePrf
    apply mkQuery_congr; intro w hw
    have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero, BitVec.add_zero, ↓reduceIte]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      exact hs2_m0
    · simp only [Nat.mul_one, show ¬ ((1 : Nat) = 0) by decide, ↓reduceIte]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      exact hs2_m8
    · simp only [show ¬ ((2 : Nat) = 0) by decide, show ¬ ((2 : Nat) = 1) by decide, ↓reduceIte]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      exact hs2_m16
    · simp only [show ¬ ((3 : Nat) = 0) by decide, show ¬ ((3 : Nat) = 1) by decide,
        show ¬ ((3 : Nat) = 2) by decide, ↓reduceIte]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      exact hs2_m24
    · simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
    · simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
    · simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_pos (by decide)]; rfl
    · simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_pos (by decide)]; rfl
  have hPre := SimRun.steps_then (Steps.of_eq ((hst0.trans hstA).trans hstB) rfl rfl)
    (SimRun.of_hash hfEcall hs3_x5 hvalid hquery)
  -- 5. [35..45] PrfPost: load HOUT[0..24], store ODD_SEED[0..8], j [50]
  have hPost : ∀ (u : MachineState) (ans : BitVec 256) (c1 : ExecCost),
      (∃ c', (u = writeHash s3 ans ∧
              c' = ⟨1, ORACLE_QUERY_RISCV_CYCLES * (wireBgsPrf pos 0 layer owner pair skSeed).blocks,
                    (wireBgsPrf pos 0 layer owner pair skSeed).blocks, 1⟩) ∧
            c'.steps ≤ 1 ∧ c1 = (ExecCost.mk 23 23 0 0).add c') →
      c1.steps ≤ 23 + 1 →
      Steps signImage u 9 9
        (bboSymPrfPost.res.st.toState u
          (bboSymPrfPost.res.pc.eval u + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 34) - 0x1000#64))) := by
    intro u ans c1 ⟨c', ⟨hu, _⟩, _, _⟩ _
    have hupc : u.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 34) := by
      rw [hu, writeHash_pc, hpc3, BitVec.add_assoc]; rfl
    exact symRun_reloc bboSymPrfPost bboIndepPrfPost hsubPost u hupc
      (by simp only [Result.obligs, bboSymPrfPost.res, Oblig.all])
  have hAll := SimRun.then_steps hPre hPost
  refine hAll.conseq (m₂ := 33) (by decide) ?_
  rintro t ans cost ⟨u, c1, ⟨c', ⟨hu, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words s3 ans
  rw [hs3_x12] at hw
  let pcT := bboSymPrfPost.res.pc.eval u + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 34) - 0x1000#64)
  have hrP : RegsPreserved [.x6, .x7, .x14, .x15, .x28] u (bboSymPrfPost.res.st.toState u pcT) :=
    SymState.regsPreserved bboPresPrfPost u pcT
  have hmem_wh : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s3 u := by
    rw [hu]; apply writeHash_memEqOutside
    intro k hk addr haddr heq
    have hout := haddr (0x1200, 0x1220) (by simp)
    rw [heq, hs3_x12] at hout
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [ADDR_HOUT] at hout
  have hmemP : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] u
      (bboSymPrfPost.res.st.toState u pcT) := by
    intro a ha
    have hout := ha (0x2a00, 0x2a10) (by simp)
    have h0 : a ≠ 0x2a00#64 := by intro h; rw [h] at hout; simp at hout
    have h8 : a ≠ 0x2a08#64 := by intro h; rw [h] at hout; simp at hout
    rw [SymState.toState_getMem]; simp only [bboSymPrfPost.res, memEval, Addr.eval, h8, h0, ↓reduceIte]
  have hmem_s_s3 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s s3 := by
    intro a ha
    have h1000 : ∀ rng ∈ [(0x1000, 0x1040)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat :=
      fun rng hrng => by simp at hrng; subst hrng; exact ha (0x1000, 0x1040) (by simp)
    rw [hmemB a h1000, hmemA a h1000, hm0 a]
  have hregs_s_s2 : RegsPreserved [.x5, .x6, .x7, .x28] s s2 :=
    hr0.trans hrA (by decide) (fun _ h => h)
  have hregs_s_s3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s s3 :=
    hregs_s_s2.trans hrB (by decide) (by decide)
  have hregs_s_u : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s u :=
    hregs_s_s3.trans (by rw [hu]; exact writeHash_regsPreserved [] s3 ans) (fun _ h => h) (by simp)
  have hbl : (wireBgsPrf pos 0 layer owner pair skSeed).blocks = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [pcT, bboSymPrfPost.res, E.eval]; decide
  · rw [SymState.toState_getReg]; dsimp only [bboSymPrfPost.res, RegFile.get, E.eval]
    rw [hu, show (0x1200#64 : Word) = ADDR_HOUT by rfl, hw.1, nodeLo0_seedNode_lo]
  · rw [SymState.toState_getReg]; dsimp only [bboSymPrfPost.res, RegFile.get, E.eval]
    rw [hu, show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hw.2.1, nodeLo1_seedNode_lo]
  · rw [SymState.toState_getMem]; simp only [bboSymPrfPost.res, memEval, Addr.eval, ADDR_ODD_SEED, BitVec.reduceEq, ↓reduceIte]
    dsimp only [E.eval]
    rw [hu, show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by rfl, hw.2.2.1, nodeLo0_seedNode_hi]
  · rw [SymState.toState_getMem]; simp only [bboSymPrfPost.res, memEval, Addr.eval, ADDR_ODD_SEED, BitVec.reduceAdd, ↓reduceIte]
    dsimp only [E.eval]
    rw [hu, show (0x1218#64 : Word) = ADDR_HOUT + 24#64 by rfl, hw.2.2.2, nodeLo1_seedNode_hi]
  · exact hregs_s_u.trans hrP (fun _ h => h) (by decide)
  · exact (hmem_s_s3.trans hmem_wh).trans hmemP
  · simp only [ExecCost.add, hbl, ORACLE_QUERY_RISCV_CYCLES]; rfl

/-- Odd leaf (`s6 = 2 * pair + 1`): branches to `bbo_odd` (`[46]`), loads `(a4, a5)` from `ODD_SEED`,
    and falls through to `bbo_seed_ok` (`[50]`). -/
theorem bboOddSeed_spec (pair : Nat) (s1Nd : Node) (hp : pair < 32)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 (2 * pair + 1))
    (hodd0 : s.getMem ADDR_ODD_SEED = nodeLo0 s1Nd)
    (hodd1 : s.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 s1Nd) :
    ∃ t : MachineState,
      Steps signImage s 5 5 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 46) ∧
      t.getReg .x14 = nodeLo0 s1Nd ∧
      t.getReg .x15 = nodeLo1 s1Nd ∧
      RegsPreserved [.x5, .x6, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubPar : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10)) bboBlkParity :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 10 2 (by rw [bboCode_len]; omega)
  have hsubOdd : CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 43)) bboBlkOdd :=
    CodeAt.sub codeAt_bgsBuildOwner_sign 43 3 (by rw [bboCode_len]; omega)
  have hst0 := symRun_reloc bboSymParity bboIndepParity hsubPar s hpc
    (by simp only [Result.obligs, bboSymParity.res, Oblig.all])
  set s1 := bboSymParity.res.st.toState s
    (bboSymParity.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 43) := by
    simp only [s1, SymState.toState_pc, bboSymParity.res, E.eval, CmpOp.eval, BinOp.eval, hs6]
    rw [bv_and1_eq_mod2 (by omega), show (2 * pair + 1) % 2 = 1 by omega]; decide
  have hr0 : RegsPreserved [.x5] s s1 := SymState.regsPreserved bboPresParity s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilParity s _
  have hst1 := symRun_reloc bboSymOdd bboIndepOdd hsubOdd s1 hpc1
    (by simp only [Result.obligs, bboSymOdd.res, Oblig.all])
  set t := bboSymOdd.res.st.toState s1
    (bboSymOdd.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 43) - 0x1000#64))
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

theorem bbo_ccap_addr' (j : Nat) :
    BitVec.ofNat 64 j + 4096#64 + signExtend12 800#12 = ADDR_CCAP + BitVec.ofNat 64 j := by
  rw [show signExtend12 800#12 = 800#64 by decide, BitVec.add_assoc,
    show (4096#64 : Word) + 800#64 = 4896#64 by decide]
  exact bbo_ccap_addr j

theorem bbo_digits_addr' (j : Nat) :
    BitVec.ofNat 64 j + 4096#64 + signExtend12 768#12 = ADDR_DIGITS + BitVec.ofNat 64 j := by
  rw [show signExtend12 768#12 = 768#64 by decide, BitVec.add_assoc,
    show (4096#64 : Word) + 768#64 = 4864#64 by decide]
  exact bbo_digits_addr j

theorem spill_accessValid {sp1 : Word} (hal : sp1.toNat % 8 = 0)
    (hhi : sp1.toNat + 80 ≤ MEMORY_BYTES) {off : Nat} (hoff8 : off % 8 = 0) (hoff : off ≤ 72) :
    accessValid (sp1 + BitVec.ofNat 64 off) 8 = true := by
  have hmem : MEMORY_BYTES = 0x1000000 := rfl
  have ha : (sp1 + BitVec.ofNat 64 off).toNat = sp1.toNat + off := bv_add_small_toNat (by omega)
  exact accessValid_of_nat _ 8 (by rw [ha]; omega) (by rw [ha]; omega)

theorem nodeArray_accessValid {ptr : Word} {i off : Nat}
    (hal : ptr.toNat % 8 = 0) (hhi : ptr.toNat + 2048 ≤ MEMORY_BYTES)
    (hi : i < 64) (hoff8 : off % 8 = 0) (hoff : off ≤ 16) :
    accessValid (ptr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 off) 8 = true := by
  have hmem : MEMORY_BYTES = 0x1000000 := rfl
  have ha : (ptr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 off).toNat = ptr.toNat + 32 * i + off := by
    rw [BitVec.add_assoc, bv_ofNat_add, bv_add_small_toNat (by omega)]; omega
  exact accessValid_of_nat _ 8 (by rw [ha]; omega) (by rw [ha]; omega)

theorem accessValid_ccap_add (j : Nat) (hj : j < 7) :
    accessValid (ADDR_CCAP + BitVec.ofNat 64 j + signExtend12 0#12) 1 = true := by
  have ha : (ADDR_CCAP + BitVec.ofNat 64 j + signExtend12 0#12).toNat = 0x1320 + j := by
    rw [show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero,
        bv_add_small_toNat (by simp [ADDR_CCAP]; omega)]
    simp [ADDR_CCAP]
  exact accessValid_of_nat _ 1 (by rw [ha]; simp [MEMORY_BYTES]; omega) (by omega)

theorem accessValid_digits_add (j : Nat) (hj : j < 7) :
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
    SECTION 4: `hout_red` Call Sequences (leaf `idx 100..104`, bottom leaf `idx 70 → 102 → 104`, node merge `idx 208..213 → 104`)
    ============================================================================ -/

theorem rpApp {c₁ c₂ : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c₁ s t) (h₂ : RegsPreserved c₂ t u) : RegsPreserved (c₁ ++ c₂) s u :=
  h₁.trans h₂ (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)

/-- Leaf combine reduction: `li a0, 57; call hout_red; li s8, 0; mv s9, s6` (`idx 100..104`). -/
theorem bboLfRed_spec (ans : BitVec 256) (leaf : Nat) (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (h0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (h1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (h2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps signImage s 19 22 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 97) ∧
      t.getReg .x14 = nodeLo0 (chainNodeOf ans) ∧
      t.getReg .x15 = nodeLo1 (chainNodeOf ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
      t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 leaf ∧
      RegsPreserved bboRedClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst0 := symRun_reloc bboSymLfRedPre bboIndepLfRedPre (bboSub 93 1 (by omega)) s hpc
    (by simp only [Result.obligs, bboSymLfRedPre.res, Oblig.all])
  set s1 := bboSymLfRedPre.res.st.toState s
    (bboSymLfRedPre.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 93) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 94) := by
    simp only [s1, SymState.toState_pc, bboSymLfRedPre.res, E.eval]; decide
  have hr1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved bboPresLfRedPre s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilLfRedPre s _
  have hs1_10 : s1.getReg .x10 = 57#64 := by
    simp only [s1, SymState.toState_getReg, bboSymLfRedPre.res, RegFile.get, E.eval]
  have hst1 := bboCallRedLeaf s1 hpc1
  set s2 := (s1.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 95))).setPC
    AutoLayout.SG_PC_hout_red with hs2def
  have hr2 : RegsPreserved [.x1] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm2 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    rw [hs2def, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s3, hst2, hpc3, h14, h15, h16, hr3, hm3⟩ :=
    houtRed_chain_spec codeAt_houtRed_sign s2 rfl ans
      (by rw [hm2, hm1]; exact h0) (by rw [hm2, hm1]; exact h1) (by rw [hm2, hm1]; exact h2)
      (by rw [hr2 .x10 (by decide), hs1_10])
  have hpc3' : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 95) := by
    rw [hpc3, hs2def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact bv_and_not1_even (by decide)
  have hst3 := symRun_reloc bboSymLfRedPost bboIndepLfRedPost (bboSub 95 2 (by omega)) s3 hpc3'
    (by simp only [Result.obligs, bboSymLfRedPost.res, Oblig.all])
  set t := bboSymLfRedPost.res.st.toState s3
    (bboSymLfRedPost.res.pc.eval s3 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 95) - 0x1000#64))
  have hr4 : RegsPreserved [.x24, .x25] s3 t := SymState.regsPreserved bboPresLfRedPost s3 _
  have hm4 : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil bboMemNilLfRedPost s3 _
  have hs3_22 : s3.getReg .x22 = BitVec.ofNat 64 leaf := by
    rw [hr3 .x22 (by decide), hr2 .x22 (by decide), hr1 .x22 (by decide), hs6]
  refine ⟨t, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl, ?_,
    by rw [hr4 .x14 (by decide)]; exact h14, by rw [hr4 .x15 (by decide)]; exact h15,
    by rw [hr4 .x16 (by decide)]; exact h16, ?_, ?_,
    (rpApp (rpApp (rpApp hr1 hr2) hr3) hr4).mono (by decide),
    fun a => by rw [hm4, hm3, hm2, hm1]⟩
  · simp only [t, SymState.toState_pc, bboSymLfRedPost.res, E.eval]; decide
  · simp only [t, SymState.toState_getReg, bboSymLfRedPost.res, RegFile.get, E.eval]
  · simp only [t, SymState.toState_getReg, bboSymLfRedPost.res, RegFile.get, E.eval, hs3_22]

/-- Bottom layer (`R_next = 0`, bottom-leaf = guard top): `beqz s2, bbo_lf_done` (`idx 70 → 102`), then
    `li s8, 0; mv s9, s6` (`idx 102..104`). The guard top stays in `a4..a6`; no query, no memory write. -/
theorem bboLfBot_spec (leaf : Nat) (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 64))
    (hs2 : s.getReg .x18 = 0#64)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf) :
    ∃ t : MachineState,
      Steps signImage s 3 3 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 97) ∧
      t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 leaf ∧
      RegsPreserved [.x24, .x25] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst0 := symRun_reloc bboSymLfChk bboIndepLfChk (bboSub 64 1 (by omega)) s hpc
    (by simp only [Result.obligs, bboSymLfChk.res, Oblig.all])
  set s1 := bboSymLfChk.res.st.toState s
    (bboSymLfChk.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 64) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 95) := by
    simp only [s1, SymState.toState_pc, bboSymLfChk.res, E.eval, CmpOp.eval, hs2, beq_self_eq_true,
      ↓reduceIte]; decide
  have hr1 : RegsPreserved [] s s1 := SymState.regsPreserved bboPresLfChk s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilLfChk s _
  have hst1 := symRun_reloc bboSymLfRedPost bboIndepLfRedPost (bboSub 95 2 (by omega)) s1 hpc1
    (by simp only [Result.obligs, bboSymLfRedPost.res, Oblig.all])
  set t := bboSymLfRedPost.res.st.toState s1
    (bboSymLfRedPost.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 95) - 0x1000#64))
  have hr2 : RegsPreserved [.x24, .x25] s1 t := SymState.regsPreserved bboPresLfRedPost s1 _
  have hm2 : ∀ a, t.getMem a = s1.getMem a := SymState.memEq_of_nil bboMemNilLfRedPost s1 _
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hr1 .x22 (by decide), hs6]
  refine ⟨t, Steps.of_eq (hst0.trans hst1) rfl rfl, ?_, ?_, ?_,
    hr1.trans hr2 (by simp) (fun _ h => h), fun a => by rw [hm2, hm1]⟩
  · simp only [t, SymState.toState_pc, bboSymLfRedPost.res, E.eval]; decide
  · simp only [t, SymState.toState_getReg, bboSymLfRedPost.res, RegFile.get, E.eval]
  · simp only [t, SymState.toState_getReg, bboSymLfRedPost.res, RegFile.get, E.eval, hs1_22]

/-- Registers clobbered by the node-merge `hout_red` sequence (`bboNodeRed_spec`; keeps `s9 = x25`). -/
def bboNodeRedClob : List Reg := [.x1, .x6, .x7, .x10, .x14, .x15, .x16, .x24, .x28, .x29]

/-- Node merge reduction: `sltu a0, zero, s10; addi a0, a0, 56; call hout_red; addi s8, s8, 1; j bbo_climb`
    (`idx 208..213 → 104`), giving `ownerRed h ans` (`s10 = j = 5 - h`). -/
theorem bboNodeRed_spec (ans : BitVec 256) (h : Nat) (hh : h ≤ 5) (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 193))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (5 - h))
    (h0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (h1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (h2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps signImage s 20 23 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 97) ∧
      t.getReg .x14 = nodeLo0 (ownerRed h ans) ∧
      t.getReg .x15 = nodeLo1 (ownerRed h ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ownerRed h ans)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
      RegsPreserved bboNodeRedClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst0 := symRun_reloc bboSymNodeRedPre bboIndepNodeRedPre (bboSub 193 2 (by omega)) s hpc
    (by simp only [Result.obligs, bboSymNodeRedPre.res, Oblig.all])
  set s1 := bboSymNodeRedPre.res.st.toState s
    (bboSymNodeRedPre.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 193) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 195) := by
    simp only [s1, SymState.toState_pc, bboSymNodeRedPre.res, E.eval]; decide
  have hr1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved bboPresNodeRedPre s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilNodeRedPre s _
  have hs1_10 : s1.getReg .x10 = (if h = 5 then 56#64 else 57#64) := by
    simp only [s1, SymState.toState_getReg, bboSymNodeRedPre.res, RegFile.get, E.eval, hs10]
    interval_cases h <;> first | rfl | decide
  have hst1 := bboCallRedNode s1 hpc1
  set s2 := (s1.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 196))).setPC
    AutoLayout.SG_PC_hout_red with hs2def
  have hr2 : RegsPreserved [.x1] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm2 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    rw [hs2def, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs2_10 : s2.getReg .x10 = (if h = 5 then 56#64 else 57#64) := by
    rw [hr2 .x10 (by decide), hs1_10]
  have hred : ∃ s3 : MachineState, Steps signImage s2 15 18 s3 ∧
      s3.pc = s2.getReg .x1 &&& ~~~1#64 ∧
      s3.getReg .x14 = nodeLo0 (ownerRed h ans) ∧
      s3.getReg .x15 = nodeLo1 (ownerRed h ans) ∧
      s3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ownerRed h ans)) ∧
      RegsPreserved houtRedClob s2 s3 ∧ (∀ a, s3.getMem a = s2.getMem a) := by
    by_cases h5 : h = 5
    · rw [if_pos h5] at hs2_10
      obtain ⟨s3, a1, a2, a3, a4, a5, a6, a7⟩ := houtRed_merkle_spec codeAt_houtRed_sign s2 rfl ans
        (by rw [hm2, hm1]; exact h0) (by rw [hm2, hm1]; exact h1) (by rw [hm2, hm1]; exact h2) hs2_10
      refine ⟨s3, a1, a2, ?_, ?_, ?_, a6, a7⟩ <;> simp only [ownerRed, if_pos h5] <;> assumption
    · rw [if_neg h5] at hs2_10
      obtain ⟨s3, a1, a2, a3, a4, a5, a6, a7⟩ := houtRed_chain_spec codeAt_houtRed_sign s2 rfl ans
        (by rw [hm2, hm1]; exact h0) (by rw [hm2, hm1]; exact h1) (by rw [hm2, hm1]; exact h2) hs2_10
      refine ⟨s3, a1, a2, ?_, ?_, ?_, a6, a7⟩ <;> simp only [ownerRed, if_neg h5] <;> assumption
  obtain ⟨s3, hst2, hpc3, h14, h15, h16, hr3, hm3⟩ := hred
  have hpc3' : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 196) := by
    rw [hpc3, hs2def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact bv_and_not1_even (by decide)
  have hst3 := symRun_reloc bboSymNodeRedPost bboIndepNodeRedPost (bboSub 196 2 (by omega)) s3 hpc3'
    (by simp only [Result.obligs, bboSymNodeRedPost.res, Oblig.all])
  set t := bboSymNodeRedPost.res.st.toState s3
    (bboSymNodeRedPost.res.pc.eval s3 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 196) - 0x1000#64))
  have hr4 : RegsPreserved [.x24] s3 t := SymState.regsPreserved bboPresNodeRedPost s3 _
  have hm4 : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil bboMemNilNodeRedPost s3 _
  have hs3_24 : s3.getReg .x24 = BitVec.ofNat 64 h := by
    rw [hr3 .x24 (by decide), hr2 .x24 (by decide), hr1 .x24 (by decide), hs8]
  refine ⟨t, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl, ?_,
    by rw [hr4 .x14 (by decide)]; exact h14, by rw [hr4 .x15 (by decide)]; exact h15,
    by rw [hr4 .x16 (by decide)]; exact h16, ?_,
    (rpApp (rpApp (rpApp hr1 hr2) hr3) hr4).mono (by decide),
    fun a => by rw [hm4, hm3, hm2, hm1]⟩
  · simp only [t, SymState.toState_pc, bboSymNodeRedPost.res, E.eval]; decide
  · simp only [t, SymState.toState_getReg, bboSymNodeRedPost.res, RegFile.get, E.eval, BinOp.eval, hs3_24]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]

end ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase
