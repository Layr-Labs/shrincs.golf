import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsTree

/-!
# Bgs4-S1 RV64IM `bgs_build_owner` Leaf & Merge Sub-Proofs (`BgsOwnerHelpers.lean`)

Proves the two core `SimRun` sub-specifications of `bgs_build_owner` (`SG_PC_bgs_build_owner = 0x1ae0#64`,
`241` insns in `signImage`) so `BgsOwner.lean` stays small, fast (`< 15s`), and low-RSS (`< 5 GiB`):
1. `bboLeafOne_spec` (`idx 50..111`): lockstep-simulates `Scheme.bgsLeafOneM` (`steps ≤ 215`,
   `cycles ≤ 989`, `blocks = calls = 6`).
2. `bboMergeEdge_spec` (`idx 111..223` → `idx 111`): lockstep-simulates `Scheme.bgsMergeEdgeM`
   (`steps ≤ 196 + 36 * bgsCap (5 - h)`, `cycles ≤ 325 + 294 * bgsCap (5 - h)`,
   `blocks = calls = 2 * bgsCap (5 - h) + 1`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree

set_option maxRecDepth 4000

/-! ============================================================================
    SECTION 1: Code Slice, Footprint Predicates, Wire Helpers, and Blocks
    ============================================================================ -/

/-- Exact 241 RV64IM instructions of `bgs_build_owner` in `signImage` (`0x1ae0..0x1ea0`, words `696..936`). -/
def bboHCodeLit : List (BitVec 32) := [
  0xfb010113#32, 0x00113023#32, 0x01613423#32, 0x01713823#32, 0x01813c23#32, 0x03913023#32,
  0x03a13423#32, 0x03b13823#32, 0x00000b13#32, 0x04000b93#32, 0x001b7293#32, 0x08029663#32,
  0x00001337#32, 0x10100293#32, 0x00c41393#32, 0x0072e2b3#32, 0x001b5393#32, 0x01039393#32,
  0x0072e2b3#32, 0x00533023#32, 0x00933423#32, 0x01003383#32, 0x01803e03#32, 0x00733823#32,
  0x01c33c23#32, 0x02033023#32, 0x02033423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32,
  0x00001537#32, 0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x00001337#32,
  0x20030313#32, 0x00033703#32, 0x00833783#32, 0x01033383#32, 0x01833e03#32, 0x00003337#32,
  0xa0030313#32, 0x00733023#32, 0x01c33423#32, 0x0140006f#32, 0x00003337#32, 0xa0030313#32,
  0x00033703#32, 0x00833783#32, 0x00000813#32, 0x30000513#32, 0x00c41393#32, 0x00756533#32,
  0x010b1393#32, 0x00756533#32, 0x00600393#32, 0x01c39393#32, 0x00756533#32, 0x00048593#32,
  0x000012b7#32, 0x32028293#32, 0x0062c603#32, 0xfff00693#32, 0x013b1a63#32, 0x000012b7#32,
  0x30028293#32, 0x0062c683#32, 0x006a0893#32, 0xe7dff0ef#32, 0x00001337#32, 0x40000293#32,
  0x00c41393#32, 0x0072e2b3#32, 0x010b1393#32, 0x0072e2b3#32, 0x02881393#32, 0x0072e2b3#32,
  0x00933423#32, 0x00e33823#32, 0x00f33c23#32, 0x02033823#32, 0x02033c23#32, 0x02090663#32,
  0x005b1393#32, 0x007903b3#32, 0x0003be03#32, 0x0083be83#32, 0x0103bf03#32, 0x03c33023#32,
  0x03d33423#32, 0x029f1f13#32, 0x01e2e2b3#32, 0x00c0006f#32, 0x02033023#32, 0x02033423#32,
  0x00533023#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x20060613#32,
  0x00000073#32, 0x00001337#32, 0x20030313#32, 0x00033703#32, 0x00833783#32, 0x01033803#32,
  0x00187813#32, 0x00000c13#32, 0x000b0c93#32, 0x001cf293#32, 0x1a028e63#32, 0x02e13c23#32,
  0x04f13023#32, 0x05013423#32, 0x00500293#32, 0x41828d33#32, 0xfff00d93#32, 0x0009c663#32,
  0x0189ddb3#32, 0x001dcd93#32, 0x000012b7#32, 0x60028293#32, 0x005c1313#32, 0x006282b3#32,
  0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0x30000513#32, 0x00c41393#32, 0x00756533#32,
  0xfffc8393#32, 0x01039393#32, 0x00756533#32, 0x01cd1393#32, 0x00756533#32, 0x00048593#32,
  0x000012b7#32, 0x32028293#32, 0x01a282b3#32, 0x0002c603#32, 0xfff00693#32, 0xfffc8393#32,
  0x01b39c63#32, 0x000012b7#32, 0x30028293#32, 0x01a282b3#32, 0x0002c683#32, 0x01aa08b3#32,
  0xd39ff0ef#32, 0x000012b7#32, 0x60028293#32, 0x005c1313#32, 0x006282b3#32, 0x00e2b023#32,
  0x00f2b423#32, 0x0102b823#32, 0x03813703#32, 0x04013783#32, 0x04813803#32, 0x30000513#32,
  0x00c41393#32, 0x00756533#32, 0x010c9393#32, 0x00756533#32, 0x01cd1393#32, 0x00756533#32,
  0x00048593#32, 0x000012b7#32, 0x32028293#32, 0x01a282b3#32, 0x0002c603#32, 0xfff00693#32,
  0x01bc9c63#32, 0x000012b7#32, 0x30028293#32, 0x01a282b3#32, 0x0002c683#32, 0x01aa08b3#32,
  0xcc1ff0ef#32, 0x000013b7#32, 0x60038393#32, 0x005c1313#32, 0x006383b3#32, 0x0003be03#32,
  0x0083be83#32, 0x0103bf03#32, 0x001cdc93#32, 0x00001337#32, 0x50000293#32, 0x00c41393#32,
  0x0072e2b3#32, 0x010c9393#32, 0x0072e2b3#32, 0x01cd1393#32, 0x0072e2b3#32, 0x028f1f13#32,
  0x01e2e2b3#32, 0x02981f13#32, 0x01e2e2b3#32, 0x00533023#32, 0x00933423#32, 0x01c33823#32,
  0x01d33c23#32, 0x02e33023#32, 0x02f33423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32,
  0x00001537#32, 0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x00001337#32,
  0x20030313#32, 0x00033703#32, 0x00833783#32, 0x01033803#32, 0x00187813#32, 0x001c0c13#32,
  0xe45ff06f#32, 0x000012b7#32, 0x60028293#32, 0x005c1313#32, 0x006282b3#32, 0x00e2b023#32,
  0x00f2b423#32, 0x0102b823#32, 0x001b0b13#32, 0xc97b46e3#32, 0x00013083#32, 0x00813b03#32,
  0x01013b83#32, 0x01813c03#32, 0x02013c83#32, 0x02813d03#32, 0x03013d83#32, 0x05010113#32,
  0x00008067#32
]

private theorem bboHCode_len : bboHCodeLit.length = 241 := rfl

set_option maxRecDepth 8000 in
private theorem bboHCode_take_eq :
    (signImage.code.drop ((SG_PC_bgs_build_owner.toNat - 0x1000) / 4)).take bboHCodeLit.length =
      bboHCodeLit := by
  change (signCode.drop 610).take 241 = bboHCodeLit
  rfl

theorem codeAt_bboH_sign : CodeAt signImage SG_PC_bgs_build_owner bboHCodeLit :=
  CodeAt.of_take (by decide) (by decide) (by rw [bboHCode_len]; decide) bboHCode_take_eq

/-- Definitionally identical to `BgsOwner.BgsDigitsAt`. -/
def BgsDigitsAt (s : MachineState) (d : BgsDigits) : Prop :=
  ∀ j (hj : j < 7), s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = BitVec.ofNat 8 (d ⟨j, hj⟩).val

/-- Definitionally identical to `BgsOwner.TStackSlot`. -/
def TStackSlot (s : MachineState) (slot : Nat) (nd : Node) : Prop :=
  s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot)) = nodeLo0 nd ∧
  s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + 8)) = nodeLo1 nd ∧
  s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + 16)) = BitVec.ofNat 64 (nodeHiBit nd)

/-- Registers clobbered by `bboLeafOne_spec` (preserves `sp, gp, tp, s0..s7, s10, s11`). -/
def bboLeafClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24, .x25, .x28, .x29, .x30, .x31]

/-- Registers clobbered by `bboMergeEdge_spec` (preserves `sp, gp, tp, s0..s7`). -/
def bboMergeClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

/-- Non-signature memory ranges touched by `bboMergeEdge_spec` at height `h`. -/
def bboMergeMem (sp1 : Word) (h : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1600 + 32 * h, 0x1600 + 32 * h + 24),
   (sp1.toNat - 48, sp1.toNat), (sp1.toNat + 56, sp1.toNat + 80)]

def bboMergeFuel (h : Nat) : Nat := 239 + 36 * bgsCap (5 - h)
def bboMergeMaxSteps (h : Nat) : Nat := 196 + 36 * bgsCap (5 - h)
def bboMergeMaxCycles (h : Nat) : Nat := 325 + 294 * bgsCap (5 - h)
def bboMergeQueries (h : Nat) : Nat := 2 * bgsCap (5 - h) + 1

/-! ### Bit-Vector, Access, and Wire-Packing Helpers -/

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

private theorem bv_add_small_toNat {w : Word} {k : Nat} (hk : w.toNat + k < 2 ^ 64) :
    (w + BitVec.ofNat 64 k).toNat = w.toNat + k := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
  exact Nat.mod_eq_of_lt hk

private theorem bv_zeroExtend8_ofNat {n : Nat} (hn : n < 256) :
    (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_zeroExtend8_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (lt_trans hn (by decide))]

private theorem bv_and_not1_even {w : Word} (h : w.toNat % 2 = 0) : w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0
    rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false (by omega)]; rfl
  · simp [hi0]

private theorem bv_ofNat_ne_neg1 {n : Nat} (hn : n < 0x10000000) :
    BitVec.ofNat 64 n ≠ 0xffffffffffffffff#64 := by
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [bv_ofNat_toNat_small hn] at h
  have hc : (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 := rfl
  rw [hc] at h; omega

private theorem bv_ofNat_eq_iff_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rwa [bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb] at this
  · intro h; subst h; rfl

private theorem bv_and1_eq_mod2 {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n &&& 1#64) = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_small hn,
      show (1#64 : Word).toNat = 1 from rfl,
      bv_ofNat_toNat_small (by omega), Nat.and_one_is_mod]

private theorem bv_ofNat_sub1_small {n : Nat} (h1 : 1 ≤ n) (hhi : n < 0x10000000) :
    BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_small hhi,
      show (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 from rfl,
      bv_ofNat_toNat_small (by omega)]
  omega

private theorem bv_xor1_eq_sib {n : Nat} (hn : n < 0x10000000) :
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

private theorem bgsCap_le_5 (j : Nat) : bgsCap j ≤ 5 := by
  unfold bgsCap; split <;> omega

private theorem bbo_tstack_addr (h off : Nat) :
    (BitVec.ofNat 64 h <<< 5) + BitVec.ofNat 64 (5632 + off) =
    ADDR_TSTACK + BitVec.ofNat 64 (32 * h + off) := by
  rw [bv_ofNat_shl, bv_ofNat_add, show (ADDR_TSTACK : Word) = BitVec.ofNat 64 5632 from rfl, bv_ofNat_add]
  congr 1; omega

private theorem bbo_tstack_0 (h : Nat) :
    (BitVec.ofNat 64 h <<< 5) + 5632#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h) := by
  simpa using bbo_tstack_addr h 0

private theorem bbo_tstack_8 (h : Nat) :
    (BitVec.ofNat 64 h <<< 5) + 5640#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) :=
  bbo_tstack_addr h 8

private theorem bbo_tstack_16 (h : Nat) :
    (BitVec.ofNat 64 h <<< 5) + 5648#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) :=
  bbo_tstack_addr h 16

private theorem tstack_accessValid_off {slot off : Nat} (hslot : slot < 8) (hoff8 : off % 8 = 0) (hoff : off ≤ 16) :
    accessValid (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + off)) 8 = true := by
  have ha : (ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + off)).toNat = 0x1600 + 32 * slot + off := by
    rw [bv_add_small_toNat (by simp [ADDR_TSTACK]; omega)]; simp [ADDR_TSTACK]; omega
  exact accessValid_of_nat _ 8 (by rw [ha]; simp [MEMORY_BYTES]; omega) (by rw [ha]; omega)

private theorem bbo_ccap_addr (j : Nat) :
    BitVec.ofNat 64 j + 4896#64 = ADDR_CCAP + BitVec.ofNat 64 j := by
  rw [BitVec.add_comm]; rfl

private theorem bbo_digits_addr (j : Nat) :
    BitVec.ofNat 64 j + 4864#64 = ADDR_DIGITS + BitVec.ofNat 64 j := by
  rw [BitVec.add_comm]; rfl

private theorem spill_accessValid {sp1 : Word} (hal : sp1.toNat % 8 = 0)
    (hhi : sp1.toNat + 80 ≤ MEMORY_BYTES) {off : Nat} (hoff8 : off % 8 = 0) (hoff : off ≤ 72) :
    accessValid (sp1 + BitVec.ofNat 64 off) 8 = true := by
  have hmem : MEMORY_BYTES = 0x1000000 := rfl
  have ha : (sp1 + BitVec.ofNat 64 off).toNat = sp1.toNat + off := bv_add_small_toNat (by omega)
  exact accessValid_of_nat _ 8 (by rw [ha]; omega) (by rw [ha]; omega)

private theorem nodeArray_accessValid {ptr : Word} {i off : Nat}
    (hal : ptr.toNat % 8 = 0) (hhi : ptr.toNat + 2048 ≤ MEMORY_BYTES)
    (hi : i < 64) (hoff8 : off % 8 = 0) (hoff : off ≤ 16) :
    accessValid (ptr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 off) 8 = true := by
  have hmem : MEMORY_BYTES = 0x1000000 := rfl
  have ha : (ptr + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 off).toNat = ptr.toNat + 32 * i + off := by
    rw [BitVec.add_assoc, bv_ofNat_add, bv_add_small_toNat (by omega)]; omega
  exact accessValid_of_nat _ 8 (by rw [ha]; omega) (by rw [ha]; omega)

private theorem packHdr0_bgsGuard (layer nodeIdx depth : Nat)
    (hl : layer < 16) (hni : nodeIdx < 4096) (hd : depth < 32) :
    (((768#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 nodeIdx <<< 16)) |||
      (BitVec.ofNat 64 depth <<< 28)) =
    packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer nodeIdx depth 0 0 := by
  have ha1 : 768 < 2 ^ 12 := by decide
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [show (768#64 : Word) = BitVec.ofNat 64 768 from rfl, bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : 768 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 768 + layer * 2 ^ 12 ≤ 768 + 15 * 2 ^ 12 := by omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : nodeIdx * 2 ^ 16 < 2 ^ 64 := by
    calc nodeIdx * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : 768 + layer * 2 ^ 12 + nodeIdx * 2 ^ 16 < 2 ^ 28 := by
    calc 768 + layer * 2 ^ 12 + nodeIdx * 2 ^ 16 ≤ 768 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 28 := by norm_num
  have hb3 : depth * 2 ^ 28 < 2 ^ 64 := by
    calc depth * 2 ^ 28 ≤ 31 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, show KIND_BGS_GUARD % 16 * 2 ^ 8 = 768 from rfl,
      Nat.zero_add, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hni, Nat.mod_eq_of_lt hd,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]

private theorem packHdr0_bgsLeaf_none (layer leaf : Nat) (gEnd : Node)
    (hl : layer < 16) (hlf : leaf < 4096) :
    (((1024#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 (nodeHiBit gEnd) <<< 40)) =
    packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0 (hiMaskOf [gEnd]) := by
  have hb : nodeHiBit gEnd < 2 := by unfold nodeHiBit; split <;> decide
  have ha1 : 1024 < 2 ^ 12 := by decide
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl, bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : 1024 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 1024 + layer * 2 ^ 12 ≤ 1024 + 15 * 2 ^ 12 := by omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : leaf * 2 ^ 16 < 2 ^ 64 := by
    calc leaf * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : 1024 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 40 := by
    calc 1024 + layer * 2 ^ 12 + leaf * 2 ^ 16 ≤ 1024 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 40 := by norm_num
  have hb3 : nodeHiBit gEnd * 2 ^ 40 < 2 ^ 64 := by
    calc nodeHiBit gEnd * 2 ^ 40 ≤ 1 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  have hmask : hiMaskOf [gEnd] = nodeHiBit gEnd := by simp [hiMaskOf]
  rw [hmask]; unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, show KIND_BGS_LEAF % 16 * 2 ^ 8 = 1024 from rfl,
      Nat.zero_add, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.mod_eq_of_lt (lt_trans hb (by decide : 2 < 2 ^ 24))]

private theorem packHdr0_bgsLeaf_some (layer leaf : Nat) (gEnd nr : Node)
    (hl : layer < 16) (hlf : leaf < 4096) :
    ((((1024#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 (nodeHiBit gEnd) <<< 40)) ||| (BitVec.ofNat 64 (nodeHiBit nr) <<< 41)) =
    packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0 (hiMaskOf [gEnd, nr]) := by
  have hb0 : nodeHiBit gEnd < 2 := by unfold nodeHiBit; split <;> decide
  have hb1 : nodeHiBit nr < 2 := by unfold nodeHiBit; split <;> decide
  have ha1 : 1024 < 2 ^ 12 := by decide
  have hr1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl, bv_or_shift_eq_add ha1 (by decide) hr1]
  have ha2 : 1024 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 1024 + layer * 2 ^ 12 ≤ 1024 + 15 * 2 ^ 12 := by omega
      _ < 2 ^ 16 := by norm_num
  have hr2 : leaf * 2 ^ 16 < 2 ^ 64 := by
    calc leaf * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hr2]
  have ha3 : 1024 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 40 := by
    calc 1024 + layer * 2 ^ 12 + leaf * 2 ^ 16 ≤ 1024 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 40 := by norm_num
  have hr3 : nodeHiBit gEnd * 2 ^ 40 < 2 ^ 64 := by
    calc nodeHiBit gEnd * 2 ^ 40 ≤ 1 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hr3]
  have ha4 : 1024 + layer * 2 ^ 12 + leaf * 2 ^ 16 + nodeHiBit gEnd * 2 ^ 40 < 2 ^ 41 := by
    calc 1024 + layer * 2 ^ 12 + leaf * 2 ^ 16 + nodeHiBit gEnd * 2 ^ 40
        ≤ 1024 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 1 * 2 ^ 40 := by gcongr <;> omega
      _ < 2 ^ 41 := by norm_num
  have hr4 : nodeHiBit nr * 2 ^ 41 < 2 ^ 64 := by
    calc nodeHiBit nr * 2 ^ 41 ≤ 1 * 2 ^ 41 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha4 (by decide) hr4]
  have hpair : hiMaskOf [gEnd, nr] = nodeHiBit gEnd + nodeHiBit nr * 2 := by simp [hiMaskOf]
  rw [hpair]; unfold packHdr0
  have hhm : nodeHiBit gEnd + nodeHiBit nr * 2 < 2 ^ 24 := by
    calc nodeHiBit gEnd + nodeHiBit nr * 2 ≤ 1 + 1 * 2 := by omega
      _ < 2 ^ 24 := by norm_num
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, show KIND_BGS_LEAF % 16 * 2 ^ 8 = 1024 from rfl,
      Nat.zero_add, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hhm]
  apply congrArg (BitVec.ofNat 64)
  have h41 : (2 : Nat) ^ 41 = 2 * 2 ^ 40 := by
    rw [show (41 : Nat) = 40 + 1 from rfl, pow_succ, Nat.mul_comm]
  rw [h41, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm (nodeHiBit nr) 2]

private theorem packHdr0_bgsNode (layer base depth : Nat) (gL gR : Node)
    (hl : layer < 16) (hb : base < 4096) (hd : depth < 32) :
    (((((1280#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 base <<< 16)) |||
      (BitVec.ofNat 64 depth <<< 28)) ||| (BitVec.ofNat 64 (nodeHiBit gL) <<< 40)) |||
      (BitVec.ofNat 64 (nodeHiBit gR) <<< 41)) =
    packHdr0 TAG_CIRCUIT KIND_BGS_NODE layer base depth 0 (hiMaskOf [gL, gR]) := by
  have hbl : nodeHiBit gL < 2 := by unfold nodeHiBit; split <;> decide
  have hbr : nodeHiBit gR < 2 := by unfold nodeHiBit; split <;> decide
  have ha1 : 1280 < 2 ^ 12 := by decide
  have hr1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [show (1280#64 : Word) = BitVec.ofNat 64 1280 from rfl, bv_or_shift_eq_add ha1 (by decide) hr1]
  have ha2 : 1280 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 1280 + layer * 2 ^ 12 ≤ 1280 + 15 * 2 ^ 12 := by omega
      _ < 2 ^ 16 := by norm_num
  have hr2 : base * 2 ^ 16 < 2 ^ 64 := by
    calc base * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hr2]
  have ha3 : 1280 + layer * 2 ^ 12 + base * 2 ^ 16 < 2 ^ 28 := by
    calc 1280 + layer * 2 ^ 12 + base * 2 ^ 16 ≤ 1280 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 28 := by norm_num
  have hr3 : depth * 2 ^ 28 < 2 ^ 64 := by
    calc depth * 2 ^ 28 ≤ 31 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hr3]
  have ha4 : 1280 + layer * 2 ^ 12 + base * 2 ^ 16 + depth * 2 ^ 28 < 2 ^ 40 := by
    calc 1280 + layer * 2 ^ 12 + base * 2 ^ 16 + depth * 2 ^ 28
        ≤ 1280 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 := by gcongr <;> omega
      _ < 2 ^ 40 := by norm_num
  have hr4 : nodeHiBit gL * 2 ^ 40 < 2 ^ 64 := by
    calc nodeHiBit gL * 2 ^ 40 ≤ 1 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha4 (by decide) hr4]
  have ha5 : 1280 + layer * 2 ^ 12 + base * 2 ^ 16 + depth * 2 ^ 28 + nodeHiBit gL * 2 ^ 40 < 2 ^ 41 := by
    calc 1280 + layer * 2 ^ 12 + base * 2 ^ 16 + depth * 2 ^ 28 + nodeHiBit gL * 2 ^ 40
        ≤ 1280 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 + 1 * 2 ^ 40 := by gcongr <;> omega
      _ < 2 ^ 41 := by norm_num
  have hr5 : nodeHiBit gR * 2 ^ 41 < 2 ^ 64 := by
    calc nodeHiBit gR * 2 ^ 41 ≤ 1 * 2 ^ 41 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha5 (by decide) hr5]
  have hpair : hiMaskOf [gL, gR] = nodeHiBit gL + nodeHiBit gR * 2 := by simp [hiMaskOf]
  rw [hpair]; unfold packHdr0
  have hhm : nodeHiBit gL + nodeHiBit gR * 2 < 2 ^ 24 := by
    calc nodeHiBit gL + nodeHiBit gR * 2 ≤ 1 + 1 * 2 := by omega
      _ < 2 ^ 24 := by norm_num
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, show KIND_BGS_NODE % 16 * 2 ^ 8 = 1280 from rfl,
      Nat.zero_add, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd,
      Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hhm]
  apply congrArg (BitVec.ofNat 64)
  have h41 : (2 : Nat) ^ 41 = 2 * 2 ^ 40 := by
    rw [show (41 : Nat) = 40 + 1 from rfl, pow_succ, Nat.mul_comm]
  rw [h41, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm (nodeHiBit gR) 2]

/-! ### Symbolic Basic Blocks (`shrincs_block`, all `allPcIndep`, zero `noAlias`) -/

private def bboBlkLgPre    : List (BitVec 32) := (bboHCodeLit.drop 50).take 12
private def bboBlkLgChk    : List (BitVec 32) := (bboHCodeLit.drop 63).take 2
private def bboBlkLgSvPre  : List (BitVec 32) := (bboHCodeLit.drop 65).take 2
private def bboBlkLgSvPost : List (BitVec 32) := (bboHCodeLit.drop 68).take 1
private def bboBlkLfPre    : List (BitVec 32) := (bboHCodeLit.drop 70).take 14
private def bboBlkLfNext   : List (BitVec 32) := (bboHCodeLit.drop 84).take 10
private def bboBlkLfBot    : List (BitVec 32) := (bboHCodeLit.drop 94).take 2
private def bboBlkLfHash   : List (BitVec 32) := (bboHCodeLit.drop 96).take 6
private def bboBlkLfPost   : List (BitVec 32) := (bboHCodeLit.drop 103).take 8

private def bboBlkClimbChk : List (BitVec 32) := (bboHCodeLit.drop 111).take 2
private def bboBlkClimbHdr : List (BitVec 32) := (bboHCodeLit.drop 113).take 7
private def bboBlkClimbSt  : List (BitVec 32) := (bboHCodeLit.drop 120).take 2
private def bboBlkGlPreA   : List (BitVec 32) := (bboHCodeLit.drop 122).take 7
private def bboBlkGlPreB   : List (BitVec 32) := (bboHCodeLit.drop 129).take 12
private def bboBlkGlChk    : List (BitVec 32) := (bboHCodeLit.drop 142).take 3
private def bboBlkGlSvPre  : List (BitVec 32) := (bboHCodeLit.drop 145).take 3
private def bboBlkGlSvPost : List (BitVec 32) := (bboHCodeLit.drop 149).take 1
private def bboBlkGrStore  : List (BitVec 32) := (bboHCodeLit.drop 151).take 7
private def bboBlkGrLoad   : List (BitVec 32) := (bboHCodeLit.drop 158).take 3
private def bboBlkGrPreB   : List (BitVec 32) := (bboHCodeLit.drop 161).take 11
private def bboBlkGrChk    : List (BitVec 32) := (bboHCodeLit.drop 173).take 2
private def bboBlkGrSvPre  : List (BitVec 32) := (bboHCodeLit.drop 175).take 3
private def bboBlkGrSvPost : List (BitVec 32) := (bboHCodeLit.drop 179).take 1
private def bboBlkNodeA    : List (BitVec 32) := (bboHCodeLit.drop 181).take 8
private def bboBlkNodeB    : List (BitVec 32) := (bboHCodeLit.drop 189).take 12
private def bboBlkNodeC    : List (BitVec 32) := (bboHCodeLit.drop 201).take 13
private def bboBlkNodePost : List (BitVec 32) := (bboHCodeLit.drop 215).take 8

shrincs_block bboSymLgPre    := symRun {} bboBlkLgPre    0x1000#64 16
shrincs_block bboSymLgChk    := symRun {} bboBlkLgChk    0x1000#64 8
shrincs_block bboSymLgSvPre  := symRun {} bboBlkLgSvPre  0x1000#64 8
shrincs_block bboSymLgSvPost := symRun {} bboBlkLgSvPost 0x1000#64 8
shrincs_block bboSymLfPre    := symRun {} bboBlkLfPre    0x1000#64 20
shrincs_block bboSymLfNext   := symRun {} bboBlkLfNext   0x1000#64 16
shrincs_block bboSymLfBot    := symRun {} bboBlkLfBot    0x1000#64 8
shrincs_block bboSymLfHash   := symRun {} bboBlkLfHash   0x1000#64 12
shrincs_block bboSymLfPost   := symRun {} bboBlkLfPost   0x1000#64 12

shrincs_block bboSymClimbChk := symRun {} bboBlkClimbChk 0x1000#64 8
shrincs_block bboSymClimbHdr := symRun {} bboBlkClimbHdr 0x1000#64 12
shrincs_block bboSymClimbSt  := symRun {} bboBlkClimbSt  0x1000#64 8
shrincs_block bboSymGlPreA   := symRun {} bboBlkGlPreA   0x1000#64 12
shrincs_block bboSymGlPreB   := symRun {} bboBlkGlPreB   0x1000#64 16
shrincs_block bboSymGlChk    := symRun {} bboBlkGlChk    0x1000#64 8
shrincs_block bboSymGlSvPre  := symRun {} bboBlkGlSvPre  0x1000#64 8
shrincs_block bboSymGlSvPost := symRun {} bboBlkGlSvPost 0x1000#64 8
shrincs_block bboSymGrStore  := symRun {} bboBlkGrStore  0x1000#64 12
shrincs_block bboSymGrLoad   := symRun {} bboBlkGrLoad   0x1000#64 8
shrincs_block bboSymGrPreB   := symRun {} bboBlkGrPreB   0x1000#64 16
shrincs_block bboSymGrChk    := symRun {} bboBlkGrChk    0x1000#64 8
shrincs_block bboSymGrSvPre  := symRun {} bboBlkGrSvPre  0x1000#64 8
shrincs_block bboSymGrSvPost := symRun {} bboBlkGrSvPost 0x1000#64 8
shrincs_block bboSymNodeA    := symRun {} bboBlkNodeA    0x1000#64 12
shrincs_block bboSymNodeB    := symRun {} bboBlkNodeB    0x1000#64 16
shrincs_block bboSymNodeC    := symRun {} bboBlkNodeC    0x1000#64 20
shrincs_block bboSymNodePost := symRun {} bboBlkNodePost 0x1000#64 12

private theorem bboIndepLgPre    : allPcIndep bboBlkLgPre    = true := rfl
private theorem bboIndepLgChk    : allPcIndep bboBlkLgChk    = true := rfl
private theorem bboIndepLgSvPre  : allPcIndep bboBlkLgSvPre  = true := rfl
private theorem bboIndepLgSvPost : allPcIndep bboBlkLgSvPost = true := rfl
private theorem bboIndepLfPre    : allPcIndep bboBlkLfPre    = true := rfl
private theorem bboIndepLfNext   : allPcIndep bboBlkLfNext   = true := rfl
private theorem bboIndepLfBot    : allPcIndep bboBlkLfBot    = true := rfl
private theorem bboIndepLfHash   : allPcIndep bboBlkLfHash   = true := rfl
private theorem bboIndepLfPost   : allPcIndep bboBlkLfPost   = true := rfl

private theorem bboIndepClimbChk : allPcIndep bboBlkClimbChk = true := rfl
private theorem bboIndepClimbHdr : allPcIndep bboBlkClimbHdr = true := rfl
private theorem bboIndepClimbSt  : allPcIndep bboBlkClimbSt  = true := rfl
private theorem bboIndepGlPreA   : allPcIndep bboBlkGlPreA   = true := rfl
private theorem bboIndepGlPreB   : allPcIndep bboBlkGlPreB   = true := rfl
private theorem bboIndepGlChk    : allPcIndep bboBlkGlChk    = true := rfl
private theorem bboIndepGlSvPre  : allPcIndep bboBlkGlSvPre  = true := rfl
private theorem bboIndepGlSvPost : allPcIndep bboBlkGlSvPost = true := rfl
private theorem bboIndepGrStore  : allPcIndep bboBlkGrStore  = true := rfl
private theorem bboIndepGrLoad   : allPcIndep bboBlkGrLoad   = true := rfl
private theorem bboIndepGrPreB   : allPcIndep bboBlkGrPreB   = true := rfl
private theorem bboIndepGrChk    : allPcIndep bboBlkGrChk    = true := rfl
private theorem bboIndepGrSvPre  : allPcIndep bboBlkGrSvPre  = true := rfl
private theorem bboIndepGrSvPost : allPcIndep bboBlkGrSvPost = true := rfl
private theorem bboIndepNodeA    : allPcIndep bboBlkNodeA    = true := rfl
private theorem bboIndepNodeB    : allPcIndep bboBlkNodeB    = true := rfl
private theorem bboIndepNodeC    : allPcIndep bboBlkNodeC    = true := rfl
private theorem bboIndepNodePost : allPcIndep bboBlkNodePost = true := rfl

private theorem bboPresLgPre    : regFilePreserved [.x5, .x7, .x10, .x11, .x16] bboSymLgPre.res.st.regs = true := rfl
private theorem bboPresLgChk    : regFilePreserved [.x13] bboSymLgChk.res.st.regs = true := rfl
private theorem bboPresLgSvPre  : regFilePreserved [.x5] bboSymLgSvPre.res.st.regs = true := rfl
private theorem bboPresLgSvPost : regFilePreserved [.x17] bboSymLgSvPost.res.st.regs = true := rfl
private theorem bboPresLfPre    : regFilePreserved [.x5, .x6, .x7] bboSymLfPre.res.st.regs = true := rfl
private theorem bboPresLfNext   : regFilePreserved [.x5, .x7, .x28, .x29, .x30] bboSymLfNext.res.st.regs = true := rfl
private theorem bboPresLfBot    : regFilePreserved [] bboSymLfBot.res.st.regs = true := rfl
private theorem bboPresLfHash   : regFilePreserved [.x5, .x10, .x11, .x12] bboSymLfHash.res.st.regs = true := rfl
private theorem bboPresLfPost   : regFilePreserved [.x6, .x14, .x15, .x16, .x24, .x25] bboSymLfPost.res.st.regs = true := rfl

private theorem bboPresClimbChk : regFilePreserved [.x5] bboSymClimbChk.res.st.regs = true := rfl
private theorem bboPresClimbHdr : regFilePreserved [.x5, .x26, .x27] bboSymClimbHdr.res.st.regs = true := rfl
private theorem bboPresClimbSt  : regFilePreserved [.x27] bboSymClimbSt.res.st.regs = true := rfl
private theorem bboPresGlPreA   : regFilePreserved [.x5, .x6, .x14, .x15, .x16] bboSymGlPreA.res.st.regs = true := rfl
private theorem bboPresGlPreB   : regFilePreserved [.x5, .x7, .x10, .x11] bboSymGlPreB.res.st.regs = true := rfl
private theorem bboPresGlChk    : regFilePreserved [.x7, .x13] bboSymGlChk.res.st.regs = true := rfl
private theorem bboPresGlSvPre  : regFilePreserved [.x5] bboSymGlSvPre.res.st.regs = true := rfl
private theorem bboPresGlSvPost : regFilePreserved [.x17] bboSymGlSvPost.res.st.regs = true := rfl
private theorem bboPresGrStore  : regFilePreserved [.x5, .x6] bboSymGrStore.res.st.regs = true := rfl
private theorem bboPresGrLoad   : regFilePreserved [.x14, .x15, .x16] bboSymGrLoad.res.st.regs = true := rfl
private theorem bboPresGrPreB   : regFilePreserved [.x5, .x7, .x10, .x11] bboSymGrPreB.res.st.regs = true := rfl
private theorem bboPresGrChk    : regFilePreserved [.x13] bboSymGrChk.res.st.regs = true := rfl
private theorem bboPresGrSvPre  : regFilePreserved [.x5] bboSymGrSvPre.res.st.regs = true := rfl
private theorem bboPresGrSvPost : regFilePreserved [.x17] bboSymGrSvPost.res.st.regs = true := rfl
private theorem bboPresNodeA    : regFilePreserved [.x6, .x7, .x25, .x28, .x29, .x30] bboSymNodeA.res.st.regs = true := rfl
private theorem bboPresNodeB    : regFilePreserved [.x5, .x6, .x7, .x30] bboSymNodeB.res.st.regs = true := rfl
private theorem bboPresNodeC    : regFilePreserved [.x5, .x10, .x11, .x12] bboSymNodeC.res.st.regs = true := rfl
private theorem bboPresNodePost : regFilePreserved [.x6, .x14, .x15, .x16, .x24] bboSymNodePost.res.st.regs = true := rfl

private theorem bboMemNilLgPre    : bboSymLgPre.res.st.mem    = [] := rfl
private theorem bboMemNilLgChk    : bboSymLgChk.res.st.mem    = [] := rfl
private theorem bboMemNilLgSvPre  : bboSymLgSvPre.res.st.mem  = [] := rfl
private theorem bboMemNilLgSvPost : bboSymLgSvPost.res.st.mem = [] := rfl
private theorem bboMemNilLfPost   : bboSymLfPost.res.st.mem   = [] := rfl
private theorem bboMemNilClimbChk : bboSymClimbChk.res.st.mem = [] := rfl
private theorem bboMemNilClimbSt  : bboSymClimbSt.res.st.mem  = [] := rfl
private theorem bboMemNilGlPreA   : bboSymGlPreA.res.st.mem   = [] := rfl
private theorem bboMemNilGlPreB   : bboSymGlPreB.res.st.mem   = [] := rfl
private theorem bboMemNilGlChk    : bboSymGlChk.res.st.mem    = [] := rfl
private theorem bboMemNilGlSvPre  : bboSymGlSvPre.res.st.mem  = [] := rfl
private theorem bboMemNilGlSvPost : bboSymGlSvPost.res.st.mem = [] := rfl
private theorem bboMemNilGrLoad   : bboSymGrLoad.res.st.mem   = [] := rfl
private theorem bboMemNilGrPreB   : bboSymGrPreB.res.st.mem   = [] := rfl
private theorem bboMemNilGrChk    : bboSymGrChk.res.st.mem    = [] := rfl
private theorem bboMemNilGrSvPre  : bboSymGrSvPre.res.st.mem  = [] := rfl
private theorem bboMemNilGrSvPost : bboSymGrSvPost.res.st.mem = [] := rfl
private theorem bboMemNilNodeA    : bboSymNodeA.res.st.mem    = [] := rfl
private theorem bboMemNilNodeB    : bboSymNodeB.res.st.mem    = [] := rfl
private theorem bboMemNilNodePost : bboSymNodePost.res.st.mem = [] := rfl

private theorem bboEcallLeaf : bboHCodeLit[102]? = some 0x00000073#32 := rfl
private theorem bboEcallNode : bboHCodeLit[214]? = some 0x00000073#32 := rfl

private theorem bboCallBegLeaf : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 69) →
    Steps signImage s 1 1
      ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70))).setPC SG_PC_bgs_edge_guard) :=
  Steps.of_jal_ra_code codeAt_bboH_sign 69 0xe7dff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem bboCallBegLeft : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 150) →
    Steps signImage s 1 1
      ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151))).setPC SG_PC_bgs_edge_guard) :=
  Steps.of_jal_ra_code codeAt_bboH_sign 150 0xd39ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem bboCallBegRight : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 180) →
    Steps signImage s 1 1
      ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 181))).setPC SG_PC_bgs_edge_guard) :=
  Steps.of_jal_ra_code codeAt_bboH_sign 180 0xcc1ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem bboLbuAt (idx : Nat) (w : BitVec 32) (rd rs1 : Reg) (off : BitVec 12)
    (hw : bboHCodeLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.LBU rd rs1 off)))
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * idx))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps signImage s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC
        (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * (idx + 1)))) := by
  have hf : fetch signImage s = some (.base (.LBU rd rs1 off)) := by
    rw [CodeAt.fetch_at codeAt_bboH_sign idx w hw s hpc, hdec]
  have hst := Steps.of_lbu hf hv
  have hpc' : s.pc + 4#64 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hpc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    exact congrArg (SG_PC_bgs_build_owner + ·) (congrArg (BitVec.ofNat 64) (by omega))
  rwa [hpc'] at hst

private theorem bboSub (i len : Nat) (h : i + len ≤ 241) :
    CodeAt signImage (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * i)) ((bboHCodeLit.drop i).take len) :=
  CodeAt.sub codeAt_bboH_sign i len (by rw [bboHCode_len]; exact h)

/-- Non-dependent wrapper around `bgsEdgeGuard_spec` so `rw` on `saveE` never hits a dependent match motive. -/
private theorem bgsEdgeGuard_clean
    (pos layer owner depth nodeIdx cap sigIdx : Nat)
    (saveE : Option Nat) (nd : Node)
    (hl : layer < 16) (hni : nodeIdx < 4096) (hd : depth < 32) (hcap : cap ≤ 128)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_edge_guard)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3030 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer nodeIdx depth 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 cap)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (hsave : match (generalizing := false) saveE with
      | none => s.getReg .x13 = 0xffffffffffffffff#64
      | some v =>
          v ≤ cap ∧
          s.getReg .x13 = BitVec.ofNat 64 v ∧
          s.getReg .x17 = BitVec.ofNat 64 sigIdx ∧
          sigIdx < TOTAL_NODES ∧
          SigHiZero s sigIdx (sigIdx + 1) ∧ TabsAt s) :
    SimRun signImage s (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd)
      (66 + 18 * cap)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved bgsEdgeGuardClob s t ∧
        (match (generalizing := false) saveE with
          | none =>
              res.2 = none ∧
              MemEqOutside (bgsEdgeGuardMem (s.getReg .x2)) s t ∧
              SigRegionPreserved sigIdx sigIdx s t
          | some _ =>
              ∃ mid, res.2 = some mid ∧
              SigNodeAt t sigIdx mid ∧
              SigRegionPreserved sigIdx (sigIdx + 1) s t ∧
              MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem (s.getReg .x2)) s t) ∧
        cost.steps ≤ (if saveE.isNone then 23 + 18 * cap else 66 + 18 * cap) ∧
        cost.cycles ≤ (if saveE.isNone then 23 + 147 * cap else 66 + 147 * cap) ∧
        cost.blocks = cap ∧
        cost.calls = cap) := by
  cases saveE <;>
    exact bgsEdgeGuard_spec pos layer owner depth nodeIdx cap sigIdx _ nd
      hl hni hd hcap s hpc hsp_al hsp_lo hsp_hi ha0 ha1 ha2 ha4 ha5 ha6 hsave

/-! ============================================================================
    SECTION 2: `bboLeafOne_spec` (`idx 50..111` ↔ `Scheme.bgsLeafOneM`)
    ============================================================================ -/

private def leafSaveE (leaf : Nat) (targetLeaf : Option Nat) (cw : Option BgsDigits) : Option Nat :=
  match targetLeaf, cw with
  | some tl, some d => if tl = leaf then some (d ⟨6, by decide⟩).val else none
  | _, _ => none

/-- Phase 2a: `idx 50..69` prepares arguments for `bgs_edge_guard` (`depth = 6, cap = 5`)
    and jumps to `SG_PC_bgs_edge_guard` with `ra = SG_PC_bgs_build_owner + 4*70`. -/
private theorem bboLeafPreGuard_spec
    (pos layer owner leaf sigBase : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node)
    (hl : layer < 16) (hlf : leaf < 64) (hsd_hi : nodeHi sd = false)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 50))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (ha4 : s.getReg .x14 = nodeLo0 sd)
    (ha5 : s.getReg .x15 = nodeLo1 sd)
    (hccap : CCapAt s)
    (htgt : match (generalizing := false) targetLeaf with
      | none => s.getReg .x19 = 0xffffffffffffffff#64
      | some tl =>
          tl < 64 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧ s.getReg .x20 = BitVec.ofNat 64 sigBase ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d)) :
    ∃ k t,
      k ≤ 20 ∧
      Steps signImage s k k t ∧
      t.pc = SG_PC_bgs_edge_guard ∧
      t.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70) ∧
      t.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer leaf BGS_L 0 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      t.getReg .x12 = BitVec.ofNat 64 (bgsCap BGS_L) ∧
      t.getReg .x14 = nodeLo0 sd ∧
      t.getReg .x15 = nodeLo1 sd ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sd) ∧
      (match (generalizing := false) leafSaveE leaf targetLeaf cw with
        | none => t.getReg .x13 = 0xffffffffffffffff#64
        | some v =>
            v ≤ bgsCap BGS_L ∧
            t.getReg .x13 = BitVec.ofNat 64 v ∧
            t.getReg .x17 = BitVec.ofNat 64 (sigBase + 6)) ∧
      RegsPreserved [.x1, .x5, .x7, .x10, .x11, .x12, .x13, .x16, .x17] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  -- 1. bboBlkLgPre (50..62, 12 steps)
  have hst0 := symRun_reloc bboSymLgPre bboIndepLgPre (bboSub 50 12 (by omega)) s hpc trivial
  set s1 := bboSymLgPre.res.st.toState s
    (bboSymLgPre.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 62) := by
    simp only [s1, SymState.toState_pc, bboSymLgPre.res, E.eval]; decide
  have hr0 : RegsPreserved [.x5, .x7, .x10, .x11, .x16] s s1 := SymState.regsPreserved bboPresLgPre s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilLgPre s _
  have hs1_5 : s1.getReg .x5 = ADDR_CCAP := by
    simp only [s1, SymState.toState_getReg, bboSymLgPre.res, RegFile.get, E.eval]; decide
  have hs1_10 : s1.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer leaf BGS_L 0 0 := by
    simp only [s1, SymState.toState_getReg, bboSymLgPre.res, RegFile.get, E.eval, BinOp.eval, hs0, hs6]
    change (((768#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 leaf <<< 16)) |||
      (6#64 <<< 28)) = _
    exact packHdr0_bgsGuard layer leaf BGS_L hl (by omega) (by decide)
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    simp only [s1, SymState.toState_getReg, bboSymLgPre.res, RegFile.get, E.eval, hs1]
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sd) := by
    simp only [s1, SymState.toState_getReg, bboSymLgPre.res, RegFile.get, E.eval, nodeHiBit, hsd_hi]; rfl
  -- 2. lbu a2, 6(t0) at idx 62 (1 step)
  have hv1 : accessValid (s1.getReg .x5 + signExtend12 6#12) 1 = true := by
    rw [hs1_5]; decide
  have hst1 := bboLbuAt 62 0x0062c603#32 .x12 .x5 6#12 rfl rfl s1 hpc1 hv1
  set s2 := (s1.setReg .x12 ((s1.getByte (s1.getReg .x5 + signExtend12 6#12)).zeroExtend 64)).setPC
    (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 63))
  have hr1 : RegsPreserved [.x12] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm1 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 (bgsCap BGS_L) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1_5]
    have hbyte : s1.getByte (ADDR_CCAP + signExtend12 6#12) = BitVec.ofNat 8 (bgsCap BGS_L) := by
      have hm_b : s1.getByte (ADDR_CCAP + signExtend12 6#12) = s.getByte (ADDR_CCAP + signExtend12 6#12) := by
        unfold MachineState.getByte; rw [hm0]
      rw [hm_b, show signExtend12 6#12 = BitVec.ofNat 64 6 by decide]
      exact hccap.1 6 (by decide)
    rw [hbyte]; exact bv_zeroExtend8_ofNat (by decide)
  -- 3. bboBlkLgChk (63..65, 2 steps)
  have hst2 := symRun_reloc bboSymLgChk bboIndepLgChk (bboSub 63 2 (by omega)) s2 rfl trivial
  set s3 := bboSymLgChk.res.st.toState s2
    (bboSymLgChk.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 63) - 0x1000#64))
  have hr2 : RegsPreserved [.x13] s2 s3 := SymState.regsPreserved bboPresLgChk s2 _
  have hm2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil bboMemNilLgChk s2 _
  have hr_s_s3 : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x13, .x16] s s3 :=
    (hr0.trans (c := [.x5, .x7, .x10, .x11, .x12, .x16]) hr1 (by decide) (by decide)).trans hr2 (by decide) (by decide)
  have hm_s_s3 : ∀ a, s3.getMem a = s.getMem a := fun a => (hm2 a).trans ((hm1 a).trans (hm0 a))
  have hs3_13 : s3.getReg .x13 = 0xffffffffffffffff#64 := by
    simp only [s3, SymState.toState_getReg, bboSymLgChk.res, RegFile.get, E.eval]
  have hs2_22 : s2.getReg .x22 = BitVec.ofNat 64 leaf := by
    rw [hr1 .x22 (by decide), hr0 .x22 (by decide), hs6]
  have hs2_19 : s2.getReg .x19 = s.getReg .x19 := by
    rw [hr1 .x19 (by decide), hr0 .x19 (by decide)]
  -- Branch on whether targetLeaf = some leaf
  cases targetLeaf with
  | none =>
    simp only [leafSaveE]
    have hne : BitVec.ofNat 64 leaf ≠ 0xffffffffffffffff#64 := bv_ofNat_ne_neg1 (by omega)
    have hpc3 : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 69) := by
      simp only [s3, SymState.toState_pc, bboSymLgChk.res, E.eval, CmpOp.eval, hs2_22, hs2_19, htgt,
        bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]; decide
    have hst3 := bboCallBegLeaf s3 hpc3
    set t := (s3.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70))).setPC SG_PC_bgs_edge_guard
    have hr3 : RegsPreserved [.x1] s3 t :=
      (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    refine ⟨16, t, by omega, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl,
      rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
      by rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hs1_10],
      by rw [hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hs1_11],
      by rw [hr3 .x12 (by decide), hr2 .x12 (by decide), hs2_12],
      by rw [hr3 .x14 (by decide), hr_s_s3 .x14 (by decide), ha4],
      by rw [hr3 .x15 (by decide), hr_s_s3 .x15 (by decide), ha5],
      by rw [hr3 .x16 (by decide), hr2 .x16 (by decide), hr1 .x16 (by decide), hs1_16],
      by rw [hr3 .x13 (by decide), hs3_13],
      hr_s_s3.trans hr3 (by decide) (by decide),
      fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s_s3 a]⟩
  | some tl =>
    rcases htgt with ⟨htl_lt, hs3_reg, hs4_reg, d, rfl, hd_cap, hdig⟩
    simp only [leafSaveE]
    by_cases heq : tl = leaf
    · subst heq
      simp only [↓reduceIte]
      have hpc3 : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 65) := by
        simp only [s3, SymState.toState_pc, bboSymLgChk.res, E.eval, CmpOp.eval, hs2_22, hs2_19, hs3_reg,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      -- 4a. bboBlkLgSvPre (65..67, 2 steps)
      have hst3 := symRun_reloc bboSymLgSvPre bboIndepLgSvPre (bboSub 65 2 (by omega)) s3 hpc3 trivial
      set s4 := bboSymLgSvPre.res.st.toState s3
        (bboSymLgSvPre.res.pc.eval s3 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 65) - 0x1000#64))
      have hpc4 : s4.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 67) := by
        simp only [s4, SymState.toState_pc, bboSymLgSvPre.res, E.eval]; decide
      have hr3 : RegsPreserved [.x5] s3 s4 := SymState.regsPreserved bboPresLgSvPre s3 _
      have hm3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil bboMemNilLgSvPre s3 _
      have hs4_5 : s4.getReg .x5 = ADDR_DIGITS := by
        simp only [s4, SymState.toState_getReg, bboSymLgSvPre.res, RegFile.get, E.eval]; decide
      -- 4b. lbu a3, 6(t0) at idx 67 (1 step)
      have hv4 : accessValid (s4.getReg .x5 + signExtend12 6#12) 1 = true := by
        rw [hs4_5]; decide
      have hst4 := bboLbuAt 67 0x0062c683#32 .x13 .x5 6#12 rfl rfl s4 hpc4 hv4
      set s5 := (s4.setReg .x13 ((s4.getByte (s4.getReg .x5 + signExtend12 6#12)).zeroExtend 64)).setPC
        (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 68))
      have hr4 : RegsPreserved [.x13] s4 s5 :=
        (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hm4 : ∀ a, s5.getMem a = s4.getMem a := fun a => by
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 (d ⟨6, by decide⟩).val := by
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs4_5]
        have hbyte : s4.getByte (ADDR_DIGITS + signExtend12 6#12) =
            BitVec.ofNat 8 (d ⟨6, by decide⟩).val := by
          have hm_b : s4.getByte (ADDR_DIGITS + signExtend12 6#12) =
              s.getByte (ADDR_DIGITS + signExtend12 6#12) := by
            unfold MachineState.getByte; rw [hm3, hm_s_s3]
          rw [hm_b, show signExtend12 6#12 = BitVec.ofNat 64 6 by decide]
          exact hdig 6 (by decide)
        rw [hbyte]
        have hd_le : (d ⟨6, by decide⟩).val ≤ bgsCap 6 := hd_cap ⟨6, by decide⟩
        exact bv_zeroExtend8_ofNat (by have := bgsCap_le_5 6; omega)
      -- 4c. bboBlkLgSvPost (68..69, 1 step)
      have hst5 := symRun_reloc bboSymLgSvPost bboIndepLgSvPost (bboSub 68 1 (by omega)) s5 rfl trivial
      set s6 := bboSymLgSvPost.res.st.toState s5
        (bboSymLgSvPost.res.pc.eval s5 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 68) - 0x1000#64))
      have hpc6 : s6.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 69) := by
        simp only [s6, SymState.toState_pc, bboSymLgSvPost.res, E.eval]; decide
      have hr5 : RegsPreserved [.x17] s5 s6 := SymState.regsPreserved bboPresLgSvPost s5 _
      have hm5 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil bboMemNilLgSvPost s5 _
      have hs5_20 : s5.getReg .x20 = BitVec.ofNat 64 sigBase := by
        rw [hr4 .x20 (by decide), hr3 .x20 (by decide), hr_s_s3 .x20 (by decide), hs4_reg]
      have hs6_17 : s6.getReg .x17 = BitVec.ofNat 64 (sigBase + 6) := by
        simp only [s6, SymState.toState_getReg, bboSymLgSvPost.res, RegFile.get, E.eval, BinOp.eval, hs5_20]
        rw [show (6#64 : Word) = BitVec.ofNat 64 6 from rfl, bv_ofNat_add]
      -- 4d. call bgs_edge_guard at idx 69 (1 step)
      have hst6 := bboCallBegLeaf s6 hpc6
      set t := (s6.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70))).setPC SG_PC_bgs_edge_guard
      have hr6 : RegsPreserved [.x1] s6 t :=
        (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hr36 : RegsPreserved [.x1, .x5, .x13, .x17] s3 t :=
        ((hr3.trans (c := [.x5, .x13]) hr4 (by decide) (by decide)).trans (c := [.x5, .x13, .x17]) hr5 (by decide) (by decide)).trans hr6 (by decide) (by decide)
      refine ⟨20, t, by omega,
        Steps.of_eq ((((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hst6) rfl rfl,
        rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
        by rw [hr36 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hs1_10],
        by rw [hr36 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hs1_11],
        by rw [hr36 .x12 (by decide), hr2 .x12 (by decide), hs2_12],
        by rw [hr36 .x14 (by decide), hr_s_s3 .x14 (by decide), ha4],
        by rw [hr36 .x15 (by decide), hr_s_s3 .x15 (by decide), ha5],
        by rw [hr36 .x16 (by decide), hr2 .x16 (by decide), hr1 .x16 (by decide), hs1_16],
        ⟨hd_cap ⟨6, by decide⟩,
         by rw [hr6 .x13 (by decide), hr5 .x13 (by decide), hs5_13],
         by rw [hr6 .x17 (by decide), hs6_17]⟩,
        hr_s_s3.trans hr36 (by decide) (by decide),
        fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm5 a, hm4 a, hm3 a, hm_s_s3 a]⟩
    · simp only [heq, ↓reduceIte]
      have hne : BitVec.ofNat 64 leaf ≠ BitVec.ofNat 64 tl := by
        intro h; exact heq ((bv_ofNat_eq_iff_small (by omega) (by omega)).mp h).symm
      have hpc3 : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 69) := by
        simp only [s3, SymState.toState_pc, bboSymLgChk.res, E.eval, CmpOp.eval, hs2_22, hs2_19, hs3_reg,
          bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]; decide
      have hst3 := bboCallBegLeaf s3 hpc3
      set t := (s3.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70))).setPC SG_PC_bgs_edge_guard
      have hr3 : RegsPreserved [.x1] s3 t :=
        (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      refine ⟨16, t, by omega, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl,
        rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
        by rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hs1_10],
        by rw [hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hs1_11],
        by rw [hr3 .x12 (by decide), hr2 .x12 (by decide), hs2_12],
        by rw [hr3 .x14 (by decide), hr_s_s3 .x14 (by decide), ha4],
        by rw [hr3 .x15 (by decide), hr_s_s3 .x15 (by decide), ha5],
        by rw [hr3 .x16 (by decide), hr2 .x16 (by decide), hr1 .x16 (by decide), hs1_16],
        by rw [hr3 .x13 (by decide), hs3_13],
        hr_s_s3.trans hr3 (by decide) (by decide),
        fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s_s3 a]⟩

/-- Phase 2b: `idx 70..102` packs `wireBgsLeaf pos 0 layer owner leaf gEnd nextNd` into `ADDR_HBUF`
    and sets up `ecall` at `idx 102`. -/
private theorem bboLeafPack_spec
    (pos layer owner leaf : Nat) (gEnd : Node)
    (rNext : Option (List Node)) (rNextPtr : Word)
    (hl : layer < 16) (hlf : leaf < 64)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (ha4 : s.getReg .x14 = nodeLo0 gEnd)
    (ha5 : s.getReg .x15 = nodeLo1 gEnd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gEnd))
    (hrn : match rNext with
      | none => s.getReg .x18 = 0#64
      | some rs =>
          rs.length = 64 ∧ s.getReg .x18 = rNextPtr ∧ rNextPtr ≠ 0#64 ∧
          rNextPtr.toNat % 8 = 0 ∧ 0x1800 ≤ rNextPtr.toNat ∧ rNextPtr.toNat + 2048 ≤ 0x2800 ∧
          NodeArrayAt s rNextPtr rs) :
    ∃ k t,
      k ≤ 30 ∧
      Steps signImage s k k t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 102) ∧
      t.getReg .x5 = 0#64 ∧
      t.getReg .x10 = ADDR_HBUF ∧
      t.getReg .x11 = 64#64 ∧
      t.getReg .x12 = ADDR_HOUT ∧
      hashArgumentsValid t = true ∧
      hashInput t = wireBgsLeaf pos 0 layer owner leaf gEnd (rNext.map fun rs => rs.getD leaf 0) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1040)] s t := by
  have hobl0 : bboSymLfPre.res.obligs s := by
    simp only [Result.obligs, bboSymLfPre.res, Oblig.all]
  have hst0 := symRun_reloc bboSymLfPre bboIndepLfPre (bboSub 70 14 (by omega)) s hpc hobl0
  set s1 := bboSymLfPre.res.st.toState s
    (bboSymLfPre.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70) - 0x1000#64))
  have hr0 : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved bboPresLfPre s _
  have hm0 : MemEqOutside [(0x1000, 0x1040)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [bboSymLfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [Addr.eval, E.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hs1_5 : s1.getReg .x5 = (((1024#64 ||| (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 leaf <<< 16)) ||| (BitVec.ofNat 64 (nodeHiBit gEnd) <<< 40)) := by
    simp only [s1, SymState.toState_getReg, bboSymLfPre.res, RegFile.get, E.eval, BinOp.eval, hs0, hs6, ha6]; rfl
  have hs1_6 : s1.getReg .x6 = ADDR_HBUF := by
    simp only [s1, SymState.toState_getReg, bboSymLfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_m : s1.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      s1.getMem (ADDR_HBUF + 16#64) = nodeLo0 gEnd ∧
      s1.getMem (ADDR_HBUF + 24#64) = nodeLo1 gEnd ∧
      s1.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
      s1.getMem (ADDR_HBUF + 56#64) = 0#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [SymState.toState_getMem]; dsimp only [bboSymLfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
       simp [hs1, ha4, ha5])
  have finish : ∀ (kmid : Nat) (s2 : MachineState) (hmid : kmid ≤ 10)
      (hstMid : Steps signImage s1 kmid kmid s2)
      (hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 96))
      (hs2_6 : s2.getReg .x6 = ADDR_HBUF)
      (hrMid : RegsPreserved [.x5, .x7, .x28, .x29, .x30] s1 s2)
      (hmMid : MemEqOutside [(0x1000, 0x1040)] s1 s2)
      (hw0 : s2.getReg .x5 = packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0
          (hiMaskOf (match rNext.map fun rs => rs.getD leaf 0 with | none => [gEnd] | some nr => [gEnd, nr])))
      (hw1 : s2.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
      (hw2 : s2.getMem (ADDR_HBUF + 16#64) = nodeLo0 gEnd)
      (hw3 : s2.getMem (ADDR_HBUF + 24#64) = nodeLo1 gEnd)
      (hw4 : s2.getMem (ADDR_HBUF + 32#64) = nodesPayloadWord
          (match rNext.map fun rs => rs.getD leaf 0 with | none => [gEnd] | some nr => [gEnd, nr]) 2)
      (hw5 : s2.getMem (ADDR_HBUF + 40#64) = nodesPayloadWord
          (match rNext.map fun rs => rs.getD leaf 0 with | none => [gEnd] | some nr => [gEnd, nr]) 3)
      (hw6 : s2.getMem (ADDR_HBUF + 48#64) = 0#64)
      (hw7 : s2.getMem (ADDR_HBUF + 56#64) = 0#64),
      ∃ k t, k ≤ 30 ∧ Steps signImage s k k t ∧
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 102) ∧
        t.getReg .x5 = 0#64 ∧ t.getReg .x10 = ADDR_HBUF ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = ADDR_HOUT ∧
        hashArgumentsValid t = true ∧
        hashInput t = wireBgsLeaf pos 0 layer owner leaf gEnd (rNext.map fun rs => rs.getD leaf 0) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1000, 0x1040)] s t := by
    intro kmid s2 hmid hstMid hpc2 hs2_6 hrMid hmMid hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
    have hoblH : bboSymLfHash.res.obligs s2 := by
      simp only [Result.obligs, bboSymLfHash.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_6, ADDR_HBUF]; decide
    have hstH := symRun_reloc bboSymLfHash bboIndepLfHash (bboSub 96 6 (by omega)) s2 hpc2 hoblH
    set t := bboSymLfHash.res.st.toState s2
      (bboSymLfHash.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 96) - 0x1000#64))
    have hpcT : t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 102) := by
      simp only [t, SymState.toState_pc, bboSymLfHash.res, E.eval]; decide
    have ht5 : t.getReg .x5 = 0#64 := by simp only [t, SymState.toState_getReg, bboSymLfHash.res, RegFile.get, E.eval]
    have ht10 : t.getReg .x10 = ADDR_HBUF := by
      simp only [t, SymState.toState_getReg, bboSymLfHash.res, RegFile.get, E.eval, ADDR_HBUF]
    have ht11 : t.getReg .x11 = 64#64 := by simp only [t, SymState.toState_getReg, bboSymLfHash.res, RegFile.get, E.eval]
    have ht12 : t.getReg .x12 = ADDR_HOUT := by
      simp only [t, SymState.toState_getReg, bboSymLfHash.res, RegFile.get, E.eval, ADDR_HOUT]
    have hval : hashArgumentsValid t = true :=
      hashArgumentsValid_of t ADDR_HBUF ADDR_HOUT 1 ht10 ht11 ht12 le_rfl
        (by decide) (by decide) (by decide) (by decide)
    have hrH : RegsPreserved [.x5, .x10, .x11, .x12] s2 t := SymState.regsPreserved bboPresLfHash s2 _
    have hmH : MemEqOutside [(0x1000, 0x1040)] s2 t := by
      apply SymState.memEqOutside s2 _
      intro kv hkv a ha
      have h1 := ha (0x1000, 0x1040) (by simp)
      simp only [bboSymLfHash.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; dsimp only [Addr.eval, E.eval]; rw [hs2_6]; intro heq; rw [heq] at h1; simp [ADDR_HBUF] at h1
    have ht_keep : ∀ off : Word, off ≠ 0#64 → t.getMem (ADDR_HBUF + off) = s2.getMem (ADDR_HBUF + off) := by
      intro off hoff
      rw [SymState.toState_getMem]; dsimp only [bboSymLfHash.res, memEval]
      have hne : ADDR_HBUF + off ≠ Addr.eval s2 ⟨some (.reg .x6), 0#64⟩ := by
        dsimp only [Addr.eval, E.eval]; rw [hs2_6, BitVec.add_zero]
        intro h; exact hoff (by simpa using congrArg (· - ADDR_HBUF) h)
      rw [if_neg hne]
    have hq : hashInput t = wireBgsLeaf pos 0 layer owner leaf gEnd (rNext.map fun rs => rs.getD leaf 0) := by
      rw [hashInput_eq_mkQuery t ADDR_HBUF 1 le_rfl ht10 ht11 (by decide) (by decide)]
      unfold wireBgsLeaf wireCircuit
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, ↓reduceIte]
        rw [SymState.toState_getMem]; dsimp only [bboSymLfHash.res, memEval]
        rw [if_pos (by dsimp only [Addr.eval, E.eval]; rw [hs2_6, BitVec.add_zero])]
        exact hw0
      · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact (ht_keep 8#64 (by decide)).trans hw1
      · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
        refine (ht_keep 16#64 (by decide)).trans (hw2.trans ?_)
        cases rNext <;> simp [nodesPayloadWord]
      · simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, ↓reduceIte]
        refine (ht_keep 24#64 (by decide)).trans (hw3.trans ?_)
        cases rNext <;> simp [nodesPayloadWord]
      · simp only [show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
        exact (ht_keep 32#64 (by decide)).trans hw4
      · simp only [show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide, ↓reduceIte]
        exact (ht_keep 40#64 (by decide)).trans hw5
      · simp only [show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide, ↓reduceIte]
        refine (ht_keep 48#64 (by decide)).trans (hw6.trans ?_)
        cases rNext <;> simp [nodesPayloadWord]
      · simp only [show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 1 by decide, ↓reduceIte]
        refine (ht_keep 56#64 (by decide)).trans (hw7.trans ?_)
        cases rNext <;> simp [nodesPayloadWord]
    refine ⟨14 + kmid + 6, t, by omega,
      Steps.of_eq ((hst0.trans hstMid).trans hstH)
        (by have h1 : bboSymLfPre.res.steps = 14 := rfl; have h2 : bboSymLfHash.res.steps = 6 := rfl; omega)
        (by have h1 : bboSymLfPre.res.cycles = 14 := rfl; have h2 : bboSymLfHash.res.cycles = 6 := rfl; omega),
      hpcT, ht5, ht10, ht11, ht12, hval, hq,
      (hr0.trans (c := [.x5, .x6, .x7, .x28, .x29, .x30]) hrMid (by decide) (by decide)).trans hrH (by decide) (by decide),
      (hm0.trans hmMid).trans hmH⟩
  cases rNext with
  | none =>
    have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 94) := by
      simp only [s1, SymState.toState_pc, bboSymLfPre.res, E.eval, CmpOp.eval, hrn, beq_self_eq_true, ↓reduceIte]; decide
    have hoblB : bboSymLfBot.res.obligs s1 := by
      simp only [Result.obligs, bboSymLfBot.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_6, ADDR_HBUF]; decide
    have hstB := symRun_reloc bboSymLfBot bboIndepLfBot (bboSub 94 2 (by omega)) s1 hpc1 hoblB
    set s2 := bboSymLfBot.res.st.toState s1
      (bboSymLfBot.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 94) - 0x1000#64))
    have hrB : RegsPreserved [] s1 s2 := SymState.regsPreserved bboPresLfBot s1 _
    have hmB : MemEqOutside [(0x1000, 0x1040)] s1 s2 := by
      apply SymState.memEqOutside s1 _
      intro kv hkv a ha
      have h1 := ha (0x1000, 0x1040) (by simp)
      simp only [bboSymLfBot.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (dsimp only [Addr.eval, E.eval]; rw [hs1_6]; intro heq; rw [heq] at h1; simp [ADDR_HBUF] at h1)
    have hs2_keep : ∀ off : Word, off ≠ 32#64 → off ≠ 40#64 → s2.getMem (ADDR_HBUF + off) = s1.getMem (ADDR_HBUF + off) := by
      intro off h32 h40
      rw [SymState.toState_getMem]; dsimp only [bboSymLfBot.res, memEval]
      have hn40 : ADDR_HBUF + off ≠ Addr.eval s1 ⟨some (.reg .x6), 40#64⟩ := by
        dsimp only [Addr.eval, E.eval]; rw [hs1_6]; intro h; exact h40 (by simpa using congrArg (· - ADDR_HBUF) h)
      have hn32 : ADDR_HBUF + off ≠ Addr.eval s1 ⟨some (.reg .x6), 32#64⟩ := by
        dsimp only [Addr.eval, E.eval]; rw [hs1_6]; intro h; exact h32 (by simpa using congrArg (· - ADDR_HBUF) h)
      rw [if_neg hn40, if_neg hn32]
    refine finish 2 s2 (by omega) hstB
      (by simp only [s2, SymState.toState_pc, bboSymLfBot.res, E.eval]; decide)
      (by rw [hrB .x6 (by simp), hs1_6])
      (hrB.mono (by simp)) hmB
      (by rw [hrB .x5 (by simp), hs1_5]; exact packHdr0_bgsLeaf_none layer leaf gEnd hl (by omega))
      ((hs2_keep 8#64 (by decide) (by decide)).trans hs1_m.1)
      ((hs2_keep 16#64 (by decide) (by decide)).trans hs1_m.2.1)
      ((hs2_keep 24#64 (by decide) (by decide)).trans hs1_m.2.2.1)
      (by rw [SymState.toState_getMem]; dsimp only [bboSymLfBot.res, memEval]
          have hn40 : ADDR_HBUF + 32#64 ≠ Addr.eval s1 ⟨some (.reg .x6), 40#64⟩ := by
            dsimp only [Addr.eval, E.eval]; rw [hs1_6]; decide
          rw [if_neg hn40, if_pos (by dsimp only [Addr.eval, E.eval]; rw [hs1_6])]; simp [E.eval, nodesPayloadWord])
      (by rw [SymState.toState_getMem]; dsimp only [bboSymLfBot.res, memEval]
          rw [if_pos (by dsimp only [Addr.eval, E.eval]; rw [hs1_6])]; simp [E.eval, nodesPayloadWord])
      ((hs2_keep 48#64 (by decide) (by decide)).trans hs1_m.2.2.2.1)
      ((hs2_keep 56#64 (by decide) (by decide)).trans hs1_m.2.2.2.2)
  | some rs =>
    rcases hrn with ⟨hrs_len, hs2_reg, hrn_ne, hrn_al, hrn_lo, hrn_hi, hna⟩
    have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 84) := by
      have hbf : (rNextPtr == 0#64) = false := beq_false_of_ne hrn_ne
      simp only [s1, SymState.toState_pc, bboSymLfPre.res, E.eval, CmpOp.eval, hs2_reg, hbf,
        Bool.false_eq_true, ↓reduceIte]; decide
    have hs1_18 : s1.getReg .x18 = rNextPtr := by rw [hr0 .x18 (by decide), hs2_reg]
    have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hr0 .x22 (by decide), hs6]
    have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hsh5_eq : BitVec.ofNat 64 leaf <<< 5 = BitVec.ofNat 64 (32 * leaf) := by
      rw [bv_ofNat_shl]; congr 1; omega
    have hmem_hi : rNextPtr.toNat + 2048 ≤ MEMORY_BYTES := by simp [MEMORY_BYTES]; omega
    have hoblN : bboSymLfNext.res.obligs s1 := by
      simp only [Result.obligs, bboSymLfNext.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hs1_6, hs1_18, hs1_22, hsh5, hsh5_eq]
      exact ⟨by simp [ADDR_HBUF]; decide,
             by simp [ADDR_HBUF]; decide,
             nodeArray_accessValid hrn_al hmem_hi hlf (off := 16) rfl (by omega),
             nodeArray_accessValid hrn_al hmem_hi hlf (off := 8) rfl (by omega),
             by simpa using nodeArray_accessValid hrn_al hmem_hi hlf (off := 0) rfl (by omega)⟩
    have hstN := symRun_reloc bboSymLfNext bboIndepLfNext (bboSub 84 10 (by omega)) s1 hpc1 hoblN
    set s2 := bboSymLfNext.res.st.toState s1
      (bboSymLfNext.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 84) - 0x1000#64))
    have hrN : RegsPreserved [.x5, .x7, .x28, .x29, .x30] s1 s2 := SymState.regsPreserved bboPresLfNext s1 _
    have hmN : MemEqOutside [(0x1000, 0x1040)] s1 s2 := by
      apply SymState.memEqOutside s1 _
      intro kv hkv a ha
      have h1 := ha (0x1000, 0x1040) (by simp)
      simp only [bboSymLfNext.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (dsimp only [Addr.eval, E.eval]; rw [hs1_6]; intro heq; rw [heq] at h1; simp [ADDR_HBUF] at h1)
    have hna_s1 : s1.getMem (rNextPtr + BitVec.ofNat 64 (32 * leaf)) = nodeLo0 (rs.getD leaf 0) ∧
        s1.getMem (rNextPtr + BitVec.ofNat 64 (32 * leaf) + 8#64) = nodeLo1 (rs.getD leaf 0) ∧
        s1.getMem (rNextPtr + BitVec.ofNat 64 (32 * leaf) + 16#64) = BitVec.ofNat 64 (nodeHiBit (rs.getD leaf 0)) := by
      have horig := hna leaf (by omega)
      have hkeep_na : ∀ off ≤ 16, s1.getMem (rNextPtr + BitVec.ofNat 64 (32 * leaf + off)) =
          s.getMem (rNextPtr + BitVec.ofNat 64 (32 * leaf + off)) := fun off hoff =>
        hm0 _ (fun r hr => by
          simp at hr; subst hr; right
          rw [bv_add_small_toNat (by have := rNextPtr.isLt; omega)]; omega)
      refine ⟨(hkeep_na 0 (by omega)).trans horig.1, ?_, ?_⟩
      · rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
        exact (hkeep_na 8 (by omega)).trans horig.2.1
      · rw [BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
        exact (hkeep_na 16 (by omega)).trans horig.2.2
    have hs2_keep : ∀ off : Word, off ≠ 32#64 → off ≠ 40#64 → s2.getMem (ADDR_HBUF + off) = s1.getMem (ADDR_HBUF + off) := by
      intro off h32 h40
      rw [SymState.toState_getMem]; dsimp only [bboSymLfNext.res, memEval]
      have hn40 : ADDR_HBUF + off ≠ Addr.eval s1 ⟨some (.reg .x6), 40#64⟩ := by
        dsimp only [Addr.eval, E.eval]; rw [hs1_6]; intro h; exact h40 (by simpa using congrArg (· - ADDR_HBUF) h)
      have hn32 : ADDR_HBUF + off ≠ Addr.eval s1 ⟨some (.reg .x6), 32#64⟩ := by
        dsimp only [Addr.eval, E.eval]; rw [hs1_6]; intro h; exact h32 (by simpa using congrArg (· - ADDR_HBUF) h)
      rw [if_neg hn40, if_neg hn32]
    have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
    refine finish 10 s2 (by omega) hstN
      (by simp only [s2, SymState.toState_pc, bboSymLfNext.res, E.eval]; decide)
      (by rw [hrN .x6 (by decide), hs1_6])
      hrN hmN
      (by simp only [s2, SymState.toState_getReg, bboSymLfNext.res, RegFile.get, E.eval, BinOp.eval,
            hs1_5, hs1_18, hs1_22, hsh5, hsh5_eq, hsh41, hna_s1.2.2]
          exact packHdr0_bgsLeaf_some layer leaf gEnd (rs.getD leaf 0) hl (by omega))
      ((hs2_keep 8#64 (by decide) (by decide)).trans hs1_m.1)
      ((hs2_keep 16#64 (by decide) (by decide)).trans hs1_m.2.1)
      ((hs2_keep 24#64 (by decide) (by decide)).trans hs1_m.2.2.1)
      (by rw [SymState.toState_getMem]; dsimp only [bboSymLfNext.res, memEval]
          have hn40 : ADDR_HBUF + 32#64 ≠ Addr.eval s1 ⟨some (.reg .x6), 40#64⟩ := by
            dsimp only [Addr.eval, E.eval]; rw [hs1_6]; decide
          rw [if_neg hn40, if_pos (by dsimp only [Addr.eval, E.eval]; rw [hs1_6])]
          simp only [E.eval, BinOp.eval, hs1_18, hs1_22, hsh5, hsh5_eq, hna_s1.1, Option.map_some, nodesPayloadWord]; rfl)
      (by rw [SymState.toState_getMem]; dsimp only [bboSymLfNext.res, memEval]
          rw [if_pos (by dsimp only [Addr.eval, E.eval]; rw [hs1_6])]
          simp only [E.eval, BinOp.eval, hs1_18, hs1_22, hsh5, hsh5_eq, hna_s1.2.1, Option.map_some, nodesPayloadWord]; rfl)
      ((hs2_keep 48#64 (by decide) (by decide)).trans hs1_m.2.2.2.1)
      ((hs2_keep 56#64 (by decide) (by decide)).trans hs1_m.2.2.2.2)

/-- Phase 2c: `idx 103..111` loads `(a4, a5, a6) = ansNode ans`, sets `s8 = 0`, `s9 = leaf`,
    and falls through to `bbo_climb` (`idx 111`). -/
private theorem bboLeafPost_spec (ans : BitVec 256) (leaf : Nat)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 103))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (h0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (h1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (h2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps signImage s 8 8 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
      t.getReg .x14 = nodeLo0 (ansNode ans) ∧
      t.getReg .x15 = nodeLo1 (ansNode ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
      t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 leaf ∧
      RegsPreserved [.x6, .x14, .x15, .x16, .x24, .x25] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : bboSymLfPost.res.obligs s := by
    simp only [Result.obligs, bboSymLfPost.res, Oblig.all]
  have hst := symRun_reloc bboSymLfPost bboIndepLfPost (bboSub 103 8 (by omega)) s hpc hobl
  refine ⟨_, hst,
    by simp only [SymState.toState_pc, bboSymLfPost.res, E.eval]; decide,
    by simp only [SymState.toState_getReg, bboSymLfPost.res, RegFile.get, E.eval]
       rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, h0]
       apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [nodeLo0, ansNode, hi],
    by simp only [SymState.toState_getReg, bboSymLfPost.res, RegFile.get, E.eval]
       rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, h1]
       apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [nodeLo1, ansNode, hi],
    by simp only [SymState.toState_getReg, bboSymLfPost.res, RegFile.get, E.eval, BinOp.eval]
       rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by decide, h2]
       exact nodeHiBit_eq_and1 ans,
    by simp only [SymState.toState_getReg, bboSymLfPost.res, RegFile.get, E.eval],
    by simp only [SymState.toState_getReg, bboSymLfPost.res, RegFile.get, E.eval, hs6],
    SymState.regsPreserved bboPresLfPost s _,
    SymState.memEq_of_nil bboMemNilLfPost s _⟩

/-- Non-dependent unfolding of `bgsLeafOneM` (cheap: per-constructor `rfl`). -/
private theorem bgsLeafOneM_eq (pos layer owner leaf : Nat) (rNext : Option (List Node))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) :
    bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd = (do
      let gpair ← bgsGuardWithSave pos layer owner BGS_L leaf (bgsCap BGS_L) (leafSaveE leaf targetLeaf cw) sd
      let nextNd := rNext.map fun rs => rs.getD leaf 0
      let ans ← hQuery (wireBgsLeaf pos 0 layer owner leaf gpair.1 nextNd)
      pure (ansNode ans, gpair.2)) := by
  cases targetLeaf with
  | none => rfl
  | some tl =>
    cases cw with
    | none => rfl
    | some d => rfl

/-- Exact lockstep simulation of one BGS owner leaf (`idx 50..111`) against `Scheme.bgsLeafOneM`. -/
theorem bboLeafOne_spec
    (pos layer owner leaf sigBase : Nat)
    (rNext : Option (List Node)) (rNextPtr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) (sp1 : Word)
    (hl : layer < 16) (hlf : leaf < 64) (hsd_hi : nodeHi sd = false)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp1.toNat) (hsp_hi : sp1.toNat ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 50))
    (hsp : s.getReg .x2 = sp1)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (ha4 : s.getReg .x14 = nodeLo0 sd)
    (ha5 : s.getReg .x15 = nodeLo1 sd)
    (hccap : CCapAt s)
    (hrn : match rNext with
      | none => s.getReg .x18 = 0#64
      | some rs =>
          rs.length = 64 ∧ s.getReg .x18 = rNextPtr ∧ rNextPtr ≠ 0#64 ∧
          rNextPtr.toNat % 8 = 0 ∧ 0x1800 ≤ rNextPtr.toNat ∧ rNextPtr.toNat + 2048 ≤ 0x2800 ∧
          NodeArrayAt s rNextPtr rs)
    (htgt : match (generalizing := false) targetLeaf with
      | none => s.getReg .x19 = 0xffffffffffffffff#64
      | some tl =>
          tl < 64 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧ s.getReg .x20 = BitVec.ofNat 64 sigBase ∧
          sigBase + 7 ≤ TOTAL_NODES ∧ (tl = leaf → SigHiZero s (sigBase + 6) (sigBase + 7)) ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d)) :
    SimRun signImage s (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd) 215
      (fun t res cost =>
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        RegsPreserved bboLeafClob s t ∧
        (if targetLeaf = some leaf then
            ∃ m, res.2 = some m ∧
            SigNodeAt t (sigBase + 6) m ∧
            SigRegionPreserved (sigBase + 6) (sigBase + 7) s t ∧
            MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp1) s t
          else
            res.2 = none ∧
            SigRegionPreserved sigBase sigBase s t ∧
            MemEqOutside (bgsEdgeGuardMem sp1) s t) ∧
        cost.steps ≤ 215 ∧
        cost.cycles ≤ 989 ∧
        cost.blocks = 6 ∧
        cost.calls = 6) := by
  have htgt_pre : match (generalizing := false) targetLeaf with
      | none => s.getReg .x19 = 0xffffffffffffffff#64
      | some tl =>
          tl < 64 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧ s.getReg .x20 = BitVec.ofNat 64 sigBase ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d) := by
    cases targetLeaf with
    | none => exact htgt
    | some tl => rcases htgt with ⟨h1, h2, h3, _, _, h6⟩; exact ⟨h1, h2, h3, h6⟩
  obtain ⟨k0, s1, hk0_le, hst0, hs1_pc, hs1_ra, hs1_10, hs1_11, hs1_12, hs1_14, hs1_15, hs1_16,
    hs1_sv, hregs0, hmem0⟩ :=
    bboLeafPreGuard_spec pos layer owner leaf sigBase targetLeaf cw sd hl hlf hsd_hi
      s hpc hs0 hs1 hs6 ha4 ha5 hccap htgt_pre
  have hsave_eg : match (generalizing := false) leafSaveE leaf targetLeaf cw with
      | none => s1.getReg .x13 = 0xffffffffffffffff#64
      | some v =>
          v ≤ bgsCap BGS_L ∧ s1.getReg .x13 = BitVec.ofNat 64 v ∧
          s1.getReg .x17 = BitVec.ofNat 64 (sigBase + 6) ∧ sigBase + 6 < TOTAL_NODES ∧
          SigHiZero s1 (sigBase + 6) (sigBase + 6 + 1) ∧ TabsAt s1 := by
    cases targetLeaf with
    | none => simpa [leafSaveE] using hs1_sv
    | some tl =>
      rcases htgt with ⟨_, _, _, hsb_le, hhz, d, hcw, _, _⟩
      simp only [leafSaveE, hcw] at hs1_sv ⊢
      by_cases heq : tl = leaf
      · simp only [heq, ↓reduceIte] at hs1_sv ⊢
        rcases hs1_sv with ⟨hv, h13, h17⟩
        refine ⟨hv, h13, h17, by omega, fun idx h1 h2 => ⟨(hhz heq idx (by omega) (by omega)).1, ?_⟩,
          TabsAt.of_eq hmem0 hccap.2⟩
        have hb : s1.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8)) =
            s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8)) := by
          unfold MachineState.getByte; rw [hmem0]
        rw [hb]; exact (hhz heq idx (by omega) (by omega)).2
      · simp only [heq, ↓reduceIte] at hs1_sv ⊢
        exact hs1_sv
  have hs1_sp : s1.getReg .x2 = sp1 := by rw [hregs0 .x2 (by decide), hsp]
  have hEG := bgsEdgeGuard_clean pos layer owner BGS_L leaf (bgsCap BGS_L) (sigBase + 6) (leafSaveE leaf targetLeaf cw) sd
    hl (by omega) (by decide) (by decide) s1 hs1_pc
    (by rw [hs1_sp]; exact hsp_al) (by rw [hs1_sp]; exact hsp_lo) (by rw [hs1_sp]; exact hsp_hi)
    hs1_10 hs1_11 hs1_12 hs1_14 hs1_15 hs1_16 hsave_eg
  have hRun1 := SimRun.steps_then hst0 hEG
  rw [bgsLeafOneM_eq]
  refine (SimRun.bind
    (ideal₂ := fun gpair => do
      let nextNd := rNext.map fun rs => rs.getD leaf 0
      let ans ← hQuery (wireBgsLeaf pos 0 layer owner leaf gpair.1 nextNd)
      pure (ansNode ans, gpair.2))
    (m₂ := 39)
    (P₂ := fun _ gpair _ t res c2 =>
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
      t.getReg .x14 = nodeLo0 res.1 ∧
      t.getReg .x15 = nodeLo1 res.1 ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
      t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 leaf ∧
      res.2 = gpair.2 ∧
      RegsPreserved bboLeafClob s t ∧
      (if targetLeaf = some leaf then
          ∃ m, res.2 = some m ∧
          SigNodeAt t (sigBase + 6) m ∧
          SigRegionPreserved (sigBase + 6) (sigBase + 7) s t ∧
          MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp1) s t
        else
          res.2 = none ∧
          SigRegionPreserved sigBase sigBase s t ∧
          MemEqOutside (bgsEdgeGuardMem sp1) s t) ∧
      c2.steps ≤ 39 ∧
      c2.cycles ≤ 168 ∧
      c2.blocks = 1 ∧
      c2.calls = 1)
    hRun1 (fun u1 gpair _ ⟨cEG, ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hregsEG, hmemEG, _, _, _, _⟩, _, _⟩ _ => by
      have hu1_pc' : u1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70) := by
        rw [hu1_pc, hs1_ra]; exact bv_and_not1_even (by decide)
      have hregs_s_u1 : RegsPreserved bboLeafClob s u1 :=
        hregs0.trans hregsEG (by decide) (by decide)
      have hu1_ma_s1 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp1) s1 u1 := by
        rw [hs1_sp] at hmemEG
        cases hse : leafSaveE leaf targetLeaf cw with
        | none =>
          rw [hse] at hmemEG
          exact (MemAlignedEqOutside.of_memEqOutside hmemEG.2.1).mono_ranges (fun r hr a ha => ha r (by simp [hr]))
        | some v =>
          rw [hse] at hmemEG
          rcases hmemEG with ⟨_, _, _, _, hma⟩
          exact hma
      have hu1_rn : match (generalizing := false) rNext with
          | none => u1.getReg .x18 = 0#64
          | some rs =>
              rs.length = 64 ∧ u1.getReg .x18 = rNextPtr ∧ rNextPtr ≠ 0#64 ∧
              rNextPtr.toNat % 8 = 0 ∧ 0x1800 ≤ rNextPtr.toNat ∧ rNextPtr.toNat + 2048 ≤ 0x2800 ∧
              NodeArrayAt u1 rNextPtr rs := by
        cases rNext with
        | none => rw [hregs_s_u1 .x18 (by decide)]; exact hrn
        | some rs =>
          rcases hrn with ⟨hlr, h18, hne, hal, hlo, hhi, hna⟩
          refine ⟨hlr, by rw [hregs_s_u1 .x18 (by decide), h18], hne, hal, hlo, hhi, fun i hi => ?_⟩
          have hkeep_na : ∀ off ≤ 16, off % 8 = 0 →
              u1.getMem (rNextPtr + BitVec.ofNat 64 (32 * i + off)) =
              s.getMem (rNextPtr + BitVec.ofNat 64 (32 * i + off)) := fun off hoff hoff8 => by
            have ha_nat : (rNextPtr + BitVec.ofNat 64 (32 * i + off)).toNat = rNextPtr.toNat + 32 * i + off := by
              rw [bv_add_small_toNat (by have := rNextPtr.isLt; omega)]; omega
            rw [hu1_ma_s1 _ (by rw [ha_nat]; omega) (fun r hr => by
              simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
              rw [ha_nat]; rcases hr with rfl | rfl | rfl | rfl <;> omega), hmem0]
          have horig := hna i hi
          exact ⟨by simpa using (hkeep_na 0 (by omega) rfl).trans horig.1,
                 (hkeep_na 8 (by omega) rfl).trans horig.2.1,
                 (hkeep_na 16 (by omega) rfl).trans horig.2.2⟩
      obtain ⟨kP, u2, hkP_le, hstP, hu2_pc, hu2_5, hu2_10, hu2_11, hu2_12, hval, hq, hregsP, hmemP⟩ :=
        bboLeafPack_spec pos layer owner leaf gpair.1 rNext rNextPtr hl hlf u1 hu1_pc'
          (by rw [hregs_s_u1 .x8 (by decide), hs0])
          (by rw [hregs_s_u1 .x9 (by decide), hs1])
          (by rw [hregs_s_u1 .x22 (by decide), hs6])
          hu1_14 hu1_15 hu1_16 hu1_rn
      have hfEc : fetch signImage u2 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at codeAt_bboH_sign 102 0x00000073#32 bboEcallLeaf u2 hu2_pc, decode_ecall]
      have hHash := SimRun.steps_then hstP (SimRun.of_hash hfEc hu2_5 hval hq)
      have hPost := SimRun.then_exists
        (Q := fun w ans _ t =>
          t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
          t.getReg .x14 = nodeLo0 (ansNode ans) ∧
          t.getReg .x15 = nodeLo1 (ansNode ans) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
          t.getReg .x24 = 0#64 ∧
          t.getReg .x25 = BitVec.ofNat 64 leaf ∧
          RegsPreserved [.x6, .x14, .x15, .x16, .x24, .x25] w t ∧
          (∀ a, t.getMem a = w.getMem a))
        (k := 8) (cyc := 8) hHash
        (fun w ans _ ⟨_, ⟨hw_eq, _⟩, _, _⟩ _ => by
          subst hw_eq
          have hpcW : (writeHash u2 ans).pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 103) := by
            rw [writeHash_pc, hu2_pc]; decide
          have hww := writeHash_getMem_words u2 ans
          rw [hu2_12] at hww
          exact bboLeafPost_spec ans leaf (writeHash u2 ans) hpcW
            (by rw [writeHash_regsPreserved [] u2 ans .x22 (by simp), hregsP .x22 (by decide),
                    hregs_s_u1 .x22 (by decide), hs6])
            hww.1 hww.2.1 hww.2.2.1)
      rw [show (hQuery (wireBgsLeaf pos 0 layer owner leaf gpair.1 (rNext.map fun rs => rs.getD leaf 0)) >>=
                  fun ans => pure (ansNode ans, gpair.2)) =
          (fun ans => (ansNode ans, gpair.2)) <$>
            hQuery (wireBgsLeaf pos 0 layer owner leaf gpair.1 (rNext.map fun rs => rs.getD leaf 0)) by
        rw [map_eq_bind_pure_comp]; rfl]
      refine (SimRun.map (fun ans => (ansNode ans, gpair.2)) hPost).conseq (m₂ := 39) (by omega) ?_
      rintro t res c2 ⟨ans, ⟨w, c2a, ⟨cH, ⟨rfl, rfl⟩, _, rfl⟩, _,
        ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregsPost, hmemPost⟩, rfl⟩, rfl⟩ _
      have hmem_u1_t : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u1 t := fun a ha => by
        have h1 := ha (0x1000, 0x1040) (by simp)
        have h2 := ha (0x1200, 0x1220) (by simp)
        rw [hmemPost a,
          writeHash_getMem_ne u2 ans a
            (by rw [hu2_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hu2_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hu2_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hu2_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2),
          hmemP a (fun r hr => by simp at hr; rwa [hr])]
      have hsr_u1_t : SigRegionPreserved (sigBase + 6) (sigBase + 7) u1 t :=
        SigRegionPreserved.of_memEqOutside hmem_u1_t (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> omega)
      have hsr_u1_t0 : SigRegionPreserved 0 0 u1 t :=
        SigRegionPreserved.of_memEqOutside hmem_u1_t (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> omega)
      have hregs_u1_t : RegsPreserved bboLeafClob u1 t :=
        (hregsP.trans (c := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30])
          (writeHash_regsPreserved [] u2 ans) (by decide) (by simp)).trans
          hregsPost (by decide) (by decide)
      refine ⟨htpc, ht14, ht15, ht16, ht24, ht25, rfl,
        hregs_s_u1.trans hregs_u1_t (fun _ h => h) (fun _ h => h), ?_,
        by simp [ExecCost.add, blocks_wireBgsLeaf]; omega,
        by simp [ExecCost.add, blocks_wireBgsLeaf, ORACLE_QUERY_RISCV_CYCLES]; omega,
        by simp [ExecCost.add, blocks_wireBgsLeaf],
        by simp [ExecCost.add]⟩
      rw [hs1_sp] at hmemEG
      by_cases htl_eq : targetLeaf = some leaf
      · subst htl_eq
        rcases htgt with ⟨_, _, _, hsb_le, _, d, hcw, _, _⟩
        simp only [↓reduceIte]
        simp only [leafSaveE, hcw, ↓reduceIte] at hmemEG
        rcases hmemEG with ⟨m, hm_eq, hsig_u1, hsr_s1_u1, hma_s1_u1⟩
        refine ⟨m, hm_eq,
          hsr_u1_t0.preserves_sigNodeAt (by omega) (by omega) hsig_u1,
          ((SigRegionPreserved.of_memEqOutside (ranges := []) (fun a _ => hmem0 a) (by simp)).trans hsr_s1_u1).trans hsr_u1_t,
          ((MemAlignedEqOutside.of_all hmem0).trans hma_s1_u1).trans
            ((MemAlignedEqOutside.of_memEqOutside hmem_u1_t).mono_ranges (fun r hr a ha => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact ha (0x1000, 0x1040) (by simp [bgsEdgeGuardMem])
              · exact ha (0x1200, 0x1220) (by simp [bgsEdgeGuardMem])))⟩
      · simp only [htl_eq, ↓reduceIte]
        have hse_none : leafSaveE leaf targetLeaf cw = none := by
          cases htl : targetLeaf with
          | none => rfl
          | some tl =>
            have hne : tl ≠ leaf := fun h => htl_eq (by rw [htl, h])
            cases cw <;> simp [leafSaveE, hne]
        rw [hse_none] at hmemEG
        rcases hmemEG with ⟨hm_eq, hmem_s1_u1, _⟩
        have hmem_s_t : MemEqOutside (bgsEdgeGuardMem sp1) s t := fun a ha => by
          rw [hmem_u1_t a (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact ha (0x1000, 0x1040) (by simp [bgsEdgeGuardMem])
                · exact ha (0x1200, 0x1220) (by simp [bgsEdgeGuardMem])),
              hmem_s1_u1 a ha, hmem0 a]
        exact ⟨hm_eq,
          SigRegionPreserved.of_memEqOutside hmem_s_t (fun r hr => by
            simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> omega),
          hmem_s_t⟩)).conseq (m₂ := 215) (by simp [bgsCap, BGS_L]; omega) ?_
  rintro t res cost ⟨u1, gpair, c1, c2, ⟨cEG, ⟨_, _, _, _, _, _, hcEG_st, hcEG_cy, hcEG_bl, hcEG_ca⟩, _, rfl⟩, _,
    ⟨htpc, ht14, ht15, ht16, ht24, ht25, _, hregs, hmem, hc2_st, hc2_cy, hc2_bl, hc2_ca⟩, _, rfl⟩ _
  refine ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, hmem, ?_, ?_, ?_, ?_⟩
  · simp only [ExecCost.add]; simp only [bgsCap, BGS_L] at hcEG_st; split_ifs at hcEG_st <;> omega
  · simp only [ExecCost.add]; simp only [bgsCap, BGS_L] at hcEG_cy; split_ifs at hcEG_cy <;> omega
  · simp only [ExecCost.add, hcEG_bl, hc2_bl, bgsCap, BGS_L]
  · simp only [ExecCost.add, hcEG_ca, hc2_ca, bgsCap, BGS_L]

end ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerHelpers
