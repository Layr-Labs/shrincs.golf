import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsTree

/-!
# Bgs4-S1 RV64IM `bgs_build_owner` Leaf & Merge Sub-Proofs (`BgsOwnerMerge.lean`)

Proves the two core `SimRun` sub-specifications of `bgs_build_owner` (`SG_PC_bgs_build_owner = 0x1ae0#64`,
`241` insns in `signImage`) so `BgsOwner.lean` stays small, fast (`< 15s`), and low-RSS (`< 5 GiB`):
1. `bboLeafOne_spec` (`idx 50..111`): lockstep-simulates `Scheme.bgsLeafOneM` (`steps ≤ 215`,
   `cycles ≤ 988`, `blocks = calls = 6`).
2. `bboMergeEdge_spec` (`idx 111..223` → `idx 111`): lockstep-simulates `Scheme.bgsMergeEdgeM`
   (`steps ≤ 196 + 36 * bgsCap (5 - h)`, `cycles ≤ 325 + 294 * bgsCap (5 - h)`,
   `blocks = calls = 2 * bgsCap (5 - h) + 1`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerMerge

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

private theorem bne_true_of_ne {a b : Word} (h : a ≠ b) : (a != b) = true := by simpa using h

private theorem rpApp {c₁ c₂ : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c₁ s t) (h₂ : RegsPreserved c₂ t u) : RegsPreserved (c₁ ++ c₂) s u :=
  h₁.trans h₂ (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)

/-! ### Tight-fuel `bgs_edge_guard` non-saving path (`saveE = none`, `23 + 18 * cap` steps) -/

private def tgCodeLit : List (BitVec 32) := [
  0xfd010113#32, 0x00113023#32, 0x0406c863#32, 0x00a13423#32, 0x00b13823#32, 0x00c13c23#32, 0x02d13023#32, 0x03113423#32,
  0x40d606b3#32, 0x00000613#32, 0xf19ff0ef#32, 0x02813503#32, 0xf91ff0ef#32, 0x00813503#32, 0x01013583#32, 0x01813603#32,
  0x02013683#32, 0x40d60633#32, 0xef9ff0ef#32, 0x00013083#32, 0x03010113#32, 0x00008067#32, 0x00060693#32, 0x00000613#32,
  0xee1ff0ef#32, 0x00013083#32, 0x03010113#32, 0x00008067#32
]

set_option maxRecDepth 8000 in
private theorem tgCode_eq : bgsEdgeGuardCode = tgCodeLit := rfl

private theorem codeAt_tgLit : CodeAt signImage SG_PC_bgs_edge_guard tgCodeLit :=
  tgCode_eq ▸ codeAt_bgsEdgeGuard_sign

private def tgBlkPrologue : List (BitVec 32) := (tgCodeLit.drop 0).take 3
private def tgBlkFullPre  : List (BitVec 32) := (tgCodeLit.drop 22).take 2
private def tgBlkFullEpi  : List (BitVec 32) := (tgCodeLit.drop 25).take 2

shrincs_block tgSymPrologue := symRun {} tgBlkPrologue 0x1000#64 8
shrincs_block tgSymFullPre  := symRun {} tgBlkFullPre  0x1000#64 8
shrincs_block tgSymFullEpi  := symRun {} tgBlkFullEpi  0x1000#64 8

private theorem tgIndepPrologue : allPcIndep tgBlkPrologue = true := rfl
private theorem tgIndepFullPre  : allPcIndep tgBlkFullPre  = true := rfl
private theorem tgIndepFullEpi  : allPcIndep tgBlkFullEpi  = true := rfl

private theorem tgPresPrologue : regFilePreserved [.x2] tgSymPrologue.res.st.regs = true := rfl
private theorem tgPresFullPre  : regFilePreserved [.x12, .x13] tgSymFullPre.res.st.regs = true := rfl
private theorem tgPresFullEpi  : regFilePreserved [.x1, .x2] tgSymFullEpi.res.st.regs = true := rfl

private theorem tgMemNilFullPre  : tgSymFullPre.res.st.mem = [] := rfl
private theorem tgMemNilFullEpi  : tgSymFullEpi.res.st.mem = [] := rfl

private theorem tgCallRCFull : ∀ s, s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 24) →
    Steps signImage s 1 1 ((s.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25))).setPC SG_PC_run_chain) :=
  Steps.of_jal_ra_code codeAt_tgLit 24 0xee1ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem tgCode_len : tgCodeLit.length = 28 := rfl
private theorem tgRetFull : tgCodeLit[27]? = some 0x00008067#32 := rfl

private theorem tgSubPrologue : CodeAt signImage SG_PC_bgs_edge_guard tgBlkPrologue := by
  simpa [tgBlkPrologue] using CodeAt.sub codeAt_tgLit 0 3 (by rw [tgCode_len]; omega)
private theorem tgSubFullPre : CodeAt signImage (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22)) tgBlkFullPre :=
  CodeAt.sub codeAt_tgLit 22 2 (by rw [tgCode_len]; omega)
private theorem tgSubFullEpi : CodeAt signImage (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25)) tgBlkFullEpi :=
  CodeAt.sub codeAt_tgLit 25 2 (by rw [tgCode_len]; omega)

private theorem tg_add_neg48_toNat {sp : Word} (h : 48 ≤ sp.toNat) :
    (sp + 0xffffffffffffffd0#64).toNat = sp.toNat - 48 := by
  have hsp := sp.isLt
  have hc : (0xffffffffffffffd0#64 : Word).toNat = 18446744073709551568 := rfl
  rw [BitVec.toNat_add, hc]
  omega

private theorem tg_neg48_add48 (sp : Word) :
    (sp + 0xffffffffffffffd0#64) + 48#64 = sp := by
  rw [BitVec.add_assoc, show (0xffffffffffffffd0#64 : Word) + 48#64 = 0#64 by decide, BitVec.add_zero]

private theorem tgPrologue_spec (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3030 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ t : MachineState,
      Steps signImage s 3 3 t ∧
      t.pc = (if BitVec.slt (s.getReg .x13) 0#64
              then SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22)
              else SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 3)) ∧
      t.getReg .x2 = s.getReg .x2 + 0xffffffffffffffd0#64 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffd0#64) = s.getReg .x1 ∧
      RegsPreserved [.x2] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 48, (s.getReg .x2).toNat)] s t := by
  have hsp1_nat : (s.getReg .x2 + 0xffffffffffffffd0#64).toNat = (s.getReg .x2).toNat - 48 :=
    tg_add_neg48_toNat (by omega)
  have hobl : tgSymPrologue.res.obligs s := by
    simp only [Result.obligs, tgSymPrologue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact accessValid_of_nat _ 8 (by rw [hsp1_nat]; omega) (by rw [hsp1_nat]; omega)
  have hst := symRun_reloc tgSymPrologue tgIndepPrologue tgSubPrologue s hpc hobl
  refine ⟨_, hst, ?_,
    by simp only [SymState.toState_getReg, tgSymPrologue.res, RegFile.get, E.eval, BinOp.eval],
    by rw [SymState.toState_getMem]; dsimp only [tgSymPrologue.res, memEval, Addr.eval, E.eval]; exact if_pos rfl,
    SymState.regsPreserved tgPresPrologue s _, ?_⟩
  · simp only [SymState.toState_pc, tgSymPrologue.res, E.eval, CmpOp.eval]
    by_cases h : (s.getReg .x13).slt 0#64 = true
    · simp only [h, ↓reduceIte]; decide
    · simp only [h]; decide
  · intro a ha
    have h1 := ha ((s.getReg .x2).toNat - 48, (s.getReg .x2).toNat) (by simp)
    rw [SymState.toState_getMem]
    exact memEval_eq_of_ne s _ a (by
      intro kv hkv
      simp only [tgSymPrologue.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; dsimp only [Addr.eval, E.eval]
      intro heq; rw [heq, hsp1_nat] at h1; omega)

private theorem tgFullPre_spec (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22)) :
    ∃ t : MachineState,
      Steps signImage s 3 3 t ∧
      t.pc = SG_PC_run_chain ∧
      t.getReg .x1 = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25) ∧
      t.getReg .x12 = 0#64 ∧
      t.getReg .x13 = s.getReg .x12 ∧
      RegsPreserved [.x1, .x12, .x13] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst0 := symRun_reloc tgSymFullPre tgIndepFullPre tgSubFullPre s hpc trivial
  set s1 := tgSymFullPre.res.st.toState s
    (tgSymFullPre.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 24) := by
    simp only [s1, SymState.toState_pc, tgSymFullPre.res, E.eval]; decide
  have hst1 := tgCallRCFull s1 hpc1
  have hr0 : RegsPreserved [.x12, .x13] s s1 := SymState.regsPreserved tgPresFullPre s _
  have hr1 : RegsPreserved [.x1] s1
      ((s1.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25))).setPC SG_PC_run_chain) :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl, rfl,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, tgSymFullPre.res, RegFile.get, E.eval],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, tgSymFullPre.res, RegFile.get, E.eval],
    hr0.trans hr1 (by decide) (by decide),
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg,
                    SymState.memEq_of_nil tgMemNilFullPre s _ a]⟩

private theorem tgFullEpi_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps signImage s 3 3 t ∧
      t.pc = s.getMem (sp0 + 0xffffffffffffffd0#64) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (sp0 + 0xffffffffffffffd0#64) ∧
      t.getReg .x2 = sp0 ∧
      RegsPreserved [.x1, .x2] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsp1_nat : (sp0 + 0xffffffffffffffd0#64).toNat = sp0.toNat - 48 := tg_add_neg48_toNat (by omega)
  have hobl : tgSymFullEpi.res.obligs s := by
    simp only [Result.obligs, tgSymFullEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    have h2 := bv_add_small_toNat (w := sp0 + 0xffffffffffffffd0#64) (k := 0) (by
      rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega)
    exact accessValid_of_nat _ 8 (by rw [h2, hsp1_nat]; omega) (by rw [h2, hsp1_nat]; omega)
  have hst0 := symRun_reloc tgSymFullEpi tgIndepFullEpi tgSubFullEpi s hpc hobl
  set s1 := tgSymFullEpi.res.st.toState s
    (tgSymFullEpi.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 27) := by
    simp only [s1, SymState.toState_pc, tgSymFullEpi.res, E.eval]; decide
  have hst1 := Steps.of_ret codeAt_tgLit 27 tgRetFull s1 hpc1
  have hs1_ra : s1.getReg .x1 = s.getMem (sp0 + 0xffffffffffffffd0#64) := by
    simp only [s1, SymState.toState_getReg, tgSymFullEpi.res, RegFile.get, E.eval, hsp]
  have hs1_sp : s1.getReg .x2 = sp0 := by
    simp only [s1, SymState.toState_getReg, tgSymFullEpi.res, RegFile.get, E.eval, BinOp.eval, hsp]
    exact tg_neg48_add48 sp0
  have hr0 : RegsPreserved [.x1, .x2] s s1 := SymState.regsPreserved tgPresFullEpi s _
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hs1_ra],
    by rw [MachineState.getReg_setPC, hs1_ra],
    by rw [MachineState.getReg_setPC, hs1_sp],
    hr0.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp),
    fun a => by rw [MachineState.getMem_setPC, SymState.memEq_of_nil tgMemNilFullEpi s _ a]⟩

/-- `bgsEdgeGuard_spec`'s `saveE = none` path with its exact fuel `23 + 18 * cap` (the public spec
    only exposes the saving-path fuel `66 + 18 * cap` for both branches). -/
private theorem bgsEdgeGuardNone_tight
    (pos layer owner depth nodeIdx cap sigIdx : Nat) (nd : Node)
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
    (hsave : s.getReg .x13 = 0xffffffffffffffff#64) :
    SimRun signImage s (bgsGuardWithSave pos layer owner depth nodeIdx cap none nd)
      (23 + 18 * cap)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved bgsEdgeGuardClob s t ∧
        (res.2 = none ∧
          MemEqOutside (bgsEdgeGuardMem (s.getReg .x2)) s t ∧
          SigRegionPreserved sigIdx sigIdx s t) ∧
        cost.steps ≤ 23 + 18 * cap ∧
        cost.cycles ≤ 23 + 147 * cap ∧
        cost.blocks = cap ∧
        cost.calls = cap) := by
  set sp0 := s.getReg .x2
  set sp1 := sp0 + 0xffffffffffffffd0#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 48 := tg_add_neg48_toNat (by omega)
  obtain ⟨s1, hstP, hs1_pc, hs1_sp, hs1_m0, hregsP, hmemP⟩ := tgPrologue_spec s hpc hsp_al hsp_lo hsp_hi
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22) := by
    simpa [hsave] using hs1_pc
  obtain ⟨s2, hstFP, hs2_pc, hs2_ra, hs2_a2, hs2_a3, hregsFP, hmemFP⟩ := tgFullPre_spec s1 hpc1
  have hregs_s2 : RegsPreserved [.x1, .x2, .x12, .x13] s s2 :=
    hregsP.trans hregsFP (by decide) (by decide)
  have hPreSteps : Steps signImage s 6 6 s2 := Steps.of_eq (hstP.trans hstFP) rfl rfl
  have hRC := runChain_spec codeAt_runChain_sign KIND_BGS_GUARD layer (bgsWord1 pos 0 owner)
    nodeIdx depth 0 cap nd (by decide) hl hni hd (by omega) s2 hs2_pc
    (by rw [hregs_s2 .x10 (by decide), ha0])
    (by rw [hregs_s2 .x11 (by decide), ha1])
    hs2_a2
    (by rw [hs2_a3, hregsP .x12 (by decide), ha2])
    (by rw [hregs_s2 .x14 (by decide), ha4])
    (by rw [hregs_s2 .x15 (by decide), ha5])
    (by rw [hregs_s2 .x16 (by decide), ha6])
  rw [chainWireM_eq_bgsGuardChainM] at hRC
  have hRun1 := SimRun.steps_then hPreSteps hRC
  have hFinal := SimRun.then_exists
    (Q := fun u _ _ t =>
      t.pc = u.getMem sp1 &&& ~~~1#64 ∧
      t.getReg .x1 = u.getMem sp1 ∧
      t.getReg .x2 = sp0 ∧
      RegsPreserved [.x1, .x2] u t ∧
      (∀ a, t.getMem a = u.getMem a))
    (k := 3) (cyc := 3) hRun1
    (fun u _ _ ⟨_, ⟨hupc, _, _, _, hregsRC, _, _⟩, _, _⟩ _ => by
      have hupc' : u.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25) := by
        rw [hupc, hs2_ra]; exact bv_and_not1_even (by decide)
      have hu_sp : u.getReg .x2 = sp1 := by
        rw [hregsRC .x2 (by decide), hregsFP .x2 (by decide), hs1_sp]
      exact tgFullEpi_spec sp0 hsp_al hsp_lo hsp_hi u hupc' hu_sp)
  unfold bgsGuardWithSave
  rw [show (do let e ← bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd; pure (e, (none : Option Node))) =
      (fun e => (e, (none : Option Node))) <$> bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd by
    rw [map_eq_pure_bind]]
  refine (SimRun.map (fun e => (e, (none : Option Node))) hFinal).conseq (m₂ := 23 + 18 * cap) (by omega) ?_
  rintro t res cost ⟨e, ⟨u, c1, ⟨cRC, ⟨_, hu14, hu15, hu16, hregsRC, hmemRC, hcRC⟩, _, rfl⟩, _,
    ⟨htpc, htra, htsp, hregsE, hmemE⟩, rfl⟩, rfl⟩ _
  have hu_m0 : u.getMem sp1 = s.getReg .x1 := by
    rw [hmemRC sp1 (by intro r hr; simp [runChainMem] at hr; rw [hsp1_nat]; rcases hr with rfl | rfl <;> omega),
      hmemFP sp1, hs1_m0]
  have hmem_all : MemEqOutside (bgsEdgeGuardMem sp0) s t := fun a ha => by
    rw [hmemE a,
      hmemRC a (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl
                   · exact ha (0x1000, 0x1040) (by simp [bgsEdgeGuardMem])
                   · exact ha (0x1200, 0x1220) (by simp [bgsEdgeGuardMem])),
      hmemFP a, hmemP a (by intro r hr; simp at hr; subst hr; exact ha (sp0.toNat - 48, sp0.toNat) (by simp [bgsEdgeGuardMem]))]
  refine ⟨by rw [htpc, hu_m0],
    by rw [hregsE .x14 (by decide), hu14],
    by rw [hregsE .x15 (by decide), hu15],
    by rw [hregsE .x16 (by decide), hu16],
    ?_, ⟨rfl, hmem_all, SigRegionPreserved.of_memEqOutside hmem_all (by
      intro r hr; simp [bgsEdgeGuardMem] at hr; rcases hr with rfl | rfl | rfl <;> omega)⟩,
    ?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hr1 : r = .x1
    · subst hr1; rw [htra, hu_m0]
    · by_cases hr2 : r = .x2
      · subst hr2; exact htsp
      · rw [hregsE r (by simp [hr1, hr2]), hregsRC r hr,
          hregs_s2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro hm
                         rcases hm with rfl | rfl | rfl | rfl
                         · exact hr1 rfl
                         · exact hr2 rfl
                         · exact hr (by decide)
                         · exact hr (by decide))]
  · simp only [ExecCost.add, hcRC]; split_ifs <;> dsimp only <;> omega
  · simp only [ExecCost.add, hcRC]; split_ifs <;> dsimp only <;> omega
  · simp only [ExecCost.add, hcRC]; split_ifs <;> dsimp only <;> omega
  · simp only [ExecCost.add, hcRC]; split_ifs <;> dsimp only <;> omega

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
      (if saveE.isNone then 23 + 18 * cap else 66 + 18 * cap)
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
  cases saveE with
  | none =>
    exact (bgsEdgeGuardNone_tight pos layer owner depth nodeIdx cap sigIdx nd
      hl hni hd hcap s hpc hsp_al hsp_lo hsp_hi ha0 ha1 ha2 ha4 ha5 ha6 hsave).conseq (by simp)
      (fun _ _ _ h _ => by simpa using h)
  | some v =>
    exact (bgsEdgeGuard_spec pos layer owner depth nodeIdx cap sigIdx (some v) nd
      hl hni hd hcap s hpc hsp_al hsp_lo hsp_hi ha0 ha1 ha2 ha4 ha5 ha6 hsave).conseq (by simp)
      (fun _ _ _ h _ => h)

/-! ============================================================================
    SECTION 3: `bboMergeEdge_spec` (`idx 111..223` → `111` ↔ `Scheme.bgsMergeEdgeM`)
    ============================================================================ -/

private def mergeSaveL (h base : Nat) (targetLeaf : Option Nat) (cw : Option BgsDigits) : Option Nat :=
  let j := BGS_L - 1 - h
  match targetLeaf, cw with
  | some tl, some d =>
      if hj : j < 7 then
        if tl / 2 ^ h = 2 * base + 1 then some (d ⟨j, hj⟩).val else none
      else none
  | _, _ => none

private def mergeSaveR (h base : Nat) (targetLeaf : Option Nat) (cw : Option BgsDigits) : Option Nat :=
  let j := BGS_L - 1 - h
  match targetLeaf, cw with
  | some tl, some d =>
      if hj : j < 7 then
        if tl / 2 ^ h = 2 * base then some (d ⟨j, hj⟩).val else none
      else none
  | _, _ => none

private def bboMergeS11 (h : Nat) (targetLeaf : Option Nat) : Word :=
  match targetLeaf with
  | none => 0xffffffffffffffff#64
  | some tl => BitVec.ofNat 64 (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1)

private theorem sib_eq_even_iff (x b : Nat) :
    (if x % 2 = 0 then x + 1 else x - 1) = 2 * b ↔ x = 2 * b + 1 := by
  split_ifs <;> omega

private theorem sib_eq_odd_iff (x b : Nat) :
    (if x % 2 = 0 then x + 1 else x - 1) = 2 * b + 1 ↔ x = 2 * b := by
  split_ifs <;> omega

private theorem div_pow_succ_eq_iff (tl h base : Nat) :
    tl / 2 ^ (h + 1) = base ↔ tl / 2 ^ h = 2 * base ∨ tl / 2 ^ h = 2 * base + 1 := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega

private theorem bgs_j_eq (h : Nat) : BGS_L - 1 - h = 5 - h := rfl

private theorem accessValid_ccap_add (j : Nat) (hj : j < 7) :
    accessValid (ADDR_CCAP + BitVec.ofNat 64 j + signExtend12 0#12) 1 = true := by
  have ha : (ADDR_CCAP + BitVec.ofNat 64 j + signExtend12 0#12).toNat = 0x1320 + j := by
    rw [show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero,
        bv_add_small_toNat (by simp [ADDR_CCAP]; omega)]
    simp [ADDR_CCAP]
  exact accessValid_of_nat _ 1 (by rw [ha]; simp [MEMORY_BYTES]; omega) (by omega)

private theorem accessValid_digits_add (j : Nat) (hj : j < 7) :
    accessValid (ADDR_DIGITS + BitVec.ofNat 64 j + signExtend12 0#12) 1 = true := by
  have ha : (ADDR_DIGITS + BitVec.ofNat 64 j + signExtend12 0#12).toNat = 0x1300 + j := by
    rw [show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero,
        bv_add_small_toNat (by simp [ADDR_DIGITS]; omega)]
    simp [ADDR_DIGITS]
  exact accessValid_of_nat _ 1 (by rw [ha]; simp [MEMORY_BYTES]; omega) (by omega)

/-- Phase 3a: `idx 111..150` checks `s9` odd, spills `right` at `sp1 + 56..72`, sets `s10 = 5 - h`,
    `s11 = bboMergeS11 h targetLeaf`, loads `left` from `TSTACK[h]`, prepares left guard args,
    and calls `bgs_edge_guard` with `ra = idx 151`. -/
private theorem bboMergePreLeft_spec
    (pos layer owner h base sigBase : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (left right : Node) (sp1 : Word)
    (hl : layer < 16) (hh : h ≤ 5) (hbn : 2 * base + 1 < 64)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp1.toNat) (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111))
    (hsp : s.getReg .x2 = sp1)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * base + 1))
    (ha4 : s.getReg .x14 = nodeLo0 right)
    (ha5 : s.getReg .x15 = nodeLo1 right)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right))
    (htsk : TStackSlot s h left)
    (hccap : CCapAt s)
    (htgt : match targetLeaf with
      | none => s.getReg .x19 = 0xffffffffffffffff#64
      | some tl =>
          tl < 64 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧ s.getReg .x20 = BitVec.ofNat 64 sigBase ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d)) :
    ∃ k t,
      k ≤ (if (mergeSaveL h base targetLeaf cw).isSome then 40 else 35) ∧
      Steps signImage s k k t ∧
      t.pc = SG_PC_bgs_edge_guard ∧
      t.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151) ∧
      t.getReg .x26 = BitVec.ofNat 64 (5 - h) ∧
      t.getReg .x27 = bboMergeS11 h targetLeaf ∧
      t.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (2 * base) (5 - h) 0 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      t.getReg .x12 = BitVec.ofNat 64 (bgsCap (5 - h)) ∧
      t.getReg .x14 = nodeLo0 left ∧
      t.getReg .x15 = nodeLo1 left ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit left) ∧
      (match mergeSaveL h base targetLeaf cw with
        | none => t.getReg .x13 = 0xffffffffffffffff#64
        | some v =>
            v ≤ bgsCap (5 - h) ∧
            t.getReg .x13 = BitVec.ofNat 64 v ∧
            t.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h))) ∧
      t.getMem (sp1 + 56#64) = nodeLo0 right ∧
      t.getMem (sp1 + 64#64) = nodeLo1 right ∧
      t.getMem (sp1 + 72#64) = BitVec.ofNat 64 (nodeHiBit right) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x26, .x27] s t ∧
      MemEqOutside [(sp1.toNat + 56, sp1.toNat + 80)] s t := by
  have hmem_const : MEMORY_BYTES = 0x1000000 := rfl
  -- 1. bboBlkClimbChk (111..113, 2 steps)
  have hst0 := symRun_reloc bboSymClimbChk bboIndepClimbChk (bboSub 111 2 (by omega)) s hpc trivial
  set s1 := bboSymClimbChk.res.st.toState s
    (bboSymClimbChk.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 113) := by
    simp only [s1, SymState.toState_pc, bboSymClimbChk.res, E.eval, CmpOp.eval, BinOp.eval, hs9]
    rw [bv_and1_eq_mod2 (by omega), show (2 * base + 1) % 2 = 1 by omega]
    simp only [show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]; decide
  have hr0 : RegsPreserved [.x5] s s1 := SymState.regsPreserved bboPresClimbChk s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilClimbChk s _
  have hs1_2 : s1.getReg .x2 = sp1 := by rw [hr0 .x2 (by decide), hsp]
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 h := by rw [hr0 .x24 (by decide), hs8]
  have hs1_14 : s1.getReg .x14 = nodeLo0 right := by rw [hr0 .x14 (by decide), ha4]
  have hs1_15 : s1.getReg .x15 = nodeLo1 right := by rw [hr0 .x15 (by decide), ha5]
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right) := by rw [hr0 .x16 (by decide), ha6]
  -- 2. bboBlkClimbHdr (113..120, 7 steps)
  have hobl1 : bboSymClimbHdr.res.obligs s1 := by
    simp only [Result.obligs, bboSymClimbHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_2]
    exact ⟨spill_accessValid hsp_al hsp_hi (off := 72) rfl (by omega),
           spill_accessValid hsp_al hsp_hi (off := 64) rfl (by omega),
           spill_accessValid hsp_al hsp_hi (off := 56) rfl (by omega)⟩
  have hst1 := symRun_reloc bboSymClimbHdr bboIndepClimbHdr (bboSub 113 7 (by omega)) s1 hpc1 hobl1
  set s2 := bboSymClimbHdr.res.st.toState s1
    (bboSymClimbHdr.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 113) - 0x1000#64))
  have hr1 : RegsPreserved [.x5, .x26, .x27] s1 s2 := SymState.regsPreserved bboPresClimbHdr s1 _
  have hm1 : MemEqOutside [(sp1.toNat + 56, sp1.toNat + 80)] s1 s2 := by
    apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h1 := ha (sp1.toNat + 56, sp1.toNat + 80) (by simp)
    simp only [bboSymClimbHdr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (dsimp only [Addr.eval, E.eval]; rw [hs1_2]; intro heq; rw [heq, bv_add_small_toNat (by omega)] at h1; omega)
  have hsp_ne : ∀ a b : Nat, a ≤ 72 → b ≤ 72 → a ≠ b →
      sp1 + BitVec.ofNat 64 a ≠ Addr.eval s1 ⟨some (.reg .x2), BitVec.ofNat 64 b⟩ := by
    intro a b ha hb hne; dsimp only [Addr.eval, E.eval]; rw [hs1_2]; intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_add_small_toNat (by omega), bv_add_small_toNat (by omega)] at h1; omega
  have hsp_eq : ∀ a : Nat, sp1 + BitVec.ofNat 64 a = Addr.eval s1 ⟨some (.reg .x2), BitVec.ofNat 64 a⟩ :=
    fun a => by dsimp only [Addr.eval, E.eval]; rw [hs1_2]
  have hs2_sp56 : s2.getMem (sp1 + 56#64) = nodeLo0 right := by
    rw [SymState.toState_getMem]; dsimp only [bboSymClimbHdr.res, memEval]
    rw [if_neg (hsp_ne 56 72 (by omega) (by omega) (by omega)),
        if_neg (hsp_ne 56 64 (by omega) (by omega) (by omega)), if_pos (hsp_eq 56)]; exact hs1_14
  have hs2_sp64 : s2.getMem (sp1 + 64#64) = nodeLo1 right := by
    rw [SymState.toState_getMem]; dsimp only [bboSymClimbHdr.res, memEval]
    rw [if_neg (hsp_ne 64 72 (by omega) (by omega) (by omega)), if_pos (hsp_eq 64)]; exact hs1_15
  have hs2_sp72 : s2.getMem (sp1 + 72#64) = BitVec.ofNat 64 (nodeHiBit right) := by
    rw [SymState.toState_getMem]; dsimp only [bboSymClimbHdr.res, memEval]
    rw [if_pos (hsp_eq 72)]; exact hs1_16
  have hs2_26 : s2.getReg .x26 = BitVec.ofNat 64 (5 - h) := by
    simp only [s2, SymState.toState_getReg, bboSymClimbHdr.res, RegFile.get, E.eval, BinOp.eval, hs1_24]
    exact bv_ofNat_sub hh (by decide)
  have hs2_27 : s2.getReg .x27 = 0xffffffffffffffff#64 := by
    simp only [s2, SymState.toState_getReg, bboSymClimbHdr.res, RegFile.get, E.eval]
  -- 3. Optional bboBlkClimbSt (120..122, 0 or 2 steps) → arrive at s3 (idx 122)
  have hS3 : ∃ k12 s3, k12 ≤ 11 ∧ Steps signImage s k12 k12 s3 ∧
      s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 122) ∧
      s3.getReg .x26 = BitVec.ofNat 64 (5 - h) ∧
      s3.getReg .x27 = bboMergeS11 h targetLeaf ∧
      s3.getMem (sp1 + 56#64) = nodeLo0 right ∧
      s3.getMem (sp1 + 64#64) = nodeLo1 right ∧
      s3.getMem (sp1 + 72#64) = BitVec.ofNat 64 (nodeHiBit right) ∧
      RegsPreserved [.x5, .x26, .x27] s s3 ∧
      MemEqOutside [(sp1.toNat + 56, sp1.toNat + 80)] s s3 := by
    cases htl : targetLeaf with
    | none =>
      rw [htl] at htgt
      have hs1_19 : s1.getReg .x19 = 0xffffffffffffffff#64 := by rw [hr0 .x19 (by decide), htgt]
      have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 122) := by
        simp only [s2, SymState.toState_pc, bboSymClimbHdr.res, E.eval, CmpOp.eval, hs1_19,
          show BitVec.slt 0xffffffffffffffff#64 0#64 = true by decide, ↓reduceIte]; decide
      exact ⟨9, s2, by omega, Steps.of_eq (hst0.trans hst1) rfl rfl, hpc2, hs2_26, hs2_27,
        hs2_sp56, hs2_sp64, hs2_sp72, hr0.trans hr1 (by decide) (by decide),
        fun a ha => (hm1 a ha).trans (hm0 a)⟩
    | some tl =>
      rw [htl] at htgt
      rcases htgt with ⟨htl_lt, hs3_reg, _, _⟩
      have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 tl := by rw [hr0 .x19 (by decide), hs3_reg]
      have hslt0 : BitVec.slt (BitVec.ofNat 64 tl) 0#64 = false := by
        rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by decide)]; rfl
      have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 120) := by
        simp only [s2, SymState.toState_pc, bboSymClimbHdr.res, E.eval, CmpOp.eval, hs1_19, hslt0,
          Bool.false_eq_true, ↓reduceIte]; decide
      have hst2 := symRun_reloc bboSymClimbSt bboIndepClimbSt (bboSub 120 2 (by omega)) s2 hpc2 trivial
      set s3 := bboSymClimbSt.res.st.toState s2
        (bboSymClimbSt.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 120) - 0x1000#64))
      have hr2 : RegsPreserved [.x27] s2 s3 := SymState.regsPreserved bboPresClimbSt s2 _
      have hm2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil bboMemNilClimbSt s2 _
      have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 tl := by rw [hr1 .x19 (by decide), hs1_19]
      have hs2_24 : s2.getReg .x24 = BitVec.ofNat 64 h := by rw [hr1 .x24 (by decide), hs1_24]
      have hs3_27 : s3.getReg .x27 = bboMergeS11 h (some tl) := by
        simp only [s3, SymState.toState_getReg, bboSymClimbSt.res, RegFile.get, E.eval, BinOp.eval,
          hs2_19, hs2_24, bboMergeS11]
        rw [bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega : h < 64),
            bv_ofNat_shr (by omega), bv_xor1_eq_sib (by have := Nat.div_le_self tl (2 ^ h); omega)]
      exact ⟨11, s3, by omega, Steps.of_eq ((hst0.trans hst1).trans hst2) rfl rfl,
        by simp only [s3, SymState.toState_pc, bboSymClimbSt.res, E.eval]; decide,
        by rw [hr2 .x26 (by decide), hs2_26], hs3_27,
        (hm2 _).trans hs2_sp56, (hm2 _).trans hs2_sp64, (hm2 _).trans hs2_sp72,
        (rpApp (rpApp hr0 hr1) hr2).mono (by decide),
        fun a ha => (hm2 a).trans ((hm1 a ha).trans (hm0 a))⟩
  obtain ⟨k12, s3, hk12_le, hst12, hs3_pc, hs3_26, hs3_27, hs3_sp56, hs3_sp64, hs3_sp72, hr_s_s3, hm_s_s3⟩ := hS3
  -- 4. bboBlkGlPreA (122..129, 7 steps): load left from TSTACK[h]
  have hs3_24 : s3.getReg .x24 = BitVec.ofNat 64 h := by rw [hr_s_s3 .x24 (by decide), hs8]
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hobl3 : bboSymGlPreA.res.obligs s3 := by
    simp only [Result.obligs, bboSymGlPreA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs3_24, hsh5]
    exact ⟨by rw [bbo_tstack_16]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_8]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_0]; simpa using tstack_accessValid_off (slot := h) (off := 0) (by omega) rfl (by omega)⟩
  have hst3 := symRun_reloc bboSymGlPreA bboIndepGlPreA (bboSub 122 7 (by omega)) s3 hs3_pc hobl3
  set s4 := bboSymGlPreA.res.st.toState s3
    (bboSymGlPreA.res.pc.eval s3 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 122) - 0x1000#64))
  have hpc4 : s4.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 129) := by
    simp only [s4, SymState.toState_pc, bboSymGlPreA.res, E.eval]; decide
  have hr3 : RegsPreserved [.x5, .x6, .x14, .x15, .x16] s3 s4 := SymState.regsPreserved bboPresGlPreA s3 _
  have hm3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil bboMemNilGlPreA s3 _
  have htsk_s3 : TStackSlot s3 h left := by
    have hkeep : ∀ off ≤ 16, s3.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + off)) =
        s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + off)) := fun off hoff =>
      hm_s_s3 _ (fun r hr => by
        simp at hr; subst hr; left
        rw [bv_add_small_toNat (by simp [ADDR_TSTACK]; omega)]; simp [ADDR_TSTACK]; omega)
    exact ⟨(hkeep 0 (by omega)).trans htsk.1, (hkeep 8 (by omega)).trans htsk.2.1,
           (hkeep 16 (by omega)).trans htsk.2.2⟩
  have hs4_14 : s4.getReg .x14 = nodeLo0 left := by
    simp only [s4, SymState.toState_getReg, bboSymGlPreA.res, RegFile.get, E.eval, BinOp.eval,
      hs3_24, hsh5]; rw [bbo_tstack_0]; exact htsk_s3.1
  have hs4_15 : s4.getReg .x15 = nodeLo1 left := by
    simp only [s4, SymState.toState_getReg, bboSymGlPreA.res, RegFile.get, E.eval, BinOp.eval,
      hs3_24, hsh5]
    rw [bbo_tstack_8]; exact htsk_s3.2.1
  have hs4_16 : s4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit left) := by
    simp only [s4, SymState.toState_getReg, bboSymGlPreA.res, RegFile.get, E.eval, BinOp.eval,
      hs3_24, hsh5]
    rw [bbo_tstack_16]; exact htsk_s3.2.2
  -- 5. bboBlkGlPreB (129..141, 12 steps) + lbu a2, 0(t0) (idx 141, 1 step) + bboBlkGlChk (142..145, 3 steps)
  have hst4 := symRun_reloc bboSymGlPreB bboIndepGlPreB (bboSub 129 12 (by omega)) s4 hpc4 trivial
  set s5 := bboSymGlPreB.res.st.toState s4
    (bboSymGlPreB.res.pc.eval s4 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 129) - 0x1000#64))
  have hpc5 : s5.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 141) := by
    simp only [s5, SymState.toState_pc, bboSymGlPreB.res, E.eval]; decide
  have hr4 : RegsPreserved [.x5, .x7, .x10, .x11] s4 s5 := SymState.regsPreserved bboPresGlPreB s4 _
  have hm4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil bboMemNilGlPreB s4 _
  have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 layer := by rw [hr3 .x8 (by decide), hr_s_s3 .x8 (by decide), hs0]
  have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hr3 .x9 (by decide), hr_s_s3 .x9 (by decide), hs1]
  have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 (2 * base + 1) := by rw [hr3 .x25 (by decide), hr_s_s3 .x25 (by decide), hs9]
  have hs4_26 : s4.getReg .x26 = BitVec.ofNat 64 (5 - h) := by rw [hr3 .x26 (by decide), hs3_26]
  have hs5_5 : s5.getReg .x5 = ADDR_CCAP + BitVec.ofNat 64 (5 - h) := by
    simp only [s5, SymState.toState_getReg, bboSymGlPreB.res, RegFile.get, E.eval, BinOp.eval, hs4_26]
    exact bbo_ccap_addr _
  have hs5_10 : s5.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (2 * base) (5 - h) 0 0 := by
    simp only [s5, SymState.toState_getReg, bboSymGlPreB.res, RegFile.get, E.eval, BinOp.eval, hs4_8, hs4_25, hs4_26]
    rw [bv_ofNat_sub1_small (by omega) (by omega), show 2 * base + 1 - 1 = 2 * base by omega]
    exact packHdr0_bgsGuard layer (2 * base) (5 - h) hl (by omega) (by omega)
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    simp only [s5, SymState.toState_getReg, bboSymGlPreB.res, RegFile.get, E.eval, hs4_9]
  have hv5 : accessValid (s5.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [hs5_5]; exact accessValid_ccap_add (5 - h) (by omega)
  have hst5 := bboLbuAt 141 0x0002c603#32 .x12 .x5 0#12 rfl rfl s5 hpc5 hv5
  set s6 := (s5.setReg .x12 ((s5.getByte (s5.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
    (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 142))
  have hr5 : RegsPreserved [.x12] s5 s6 :=
    (setReg_regsPreserved (by decide) s5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm5 : ∀ a, s6.getMem a = s5.getMem a := fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs6_12 : s6.getReg .x12 = BitVec.ofNat 64 (bgsCap (5 - h)) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs5_5,
        show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
    have hb : s5.getByte (ADDR_CCAP + BitVec.ofNat 64 (5 - h)) = BitVec.ofNat 8 (bgsCap (5 - h)) := by
      have hm_b : s5.getByte (ADDR_CCAP + BitVec.ofNat 64 (5 - h)) = s.getByte (ADDR_CCAP + BitVec.ofNat 64 (5 - h)) := by
        have hdisj : (ADDR_CCAP + BitVec.ofNat 64 (5 - h)).toNat < sp1.toNat + 56 := by
          rw [bv_add_small_toNat (by simp [ADDR_CCAP]; omega)]; simp [ADDR_CCAP]; omega
        unfold MachineState.getByte
        rw [hm4, hm3, hm_s_s3 _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
      rw [hm_b]; exact hccap.1 (5 - h) (by omega)
    rw [hb]; exact bv_zeroExtend8_ofNat (by have := bgsCap_le_5 (5 - h); omega)
  have hst6 := symRun_reloc bboSymGlChk bboIndepGlChk (bboSub 142 3 (by omega)) s6 rfl trivial
  set s7 := bboSymGlChk.res.st.toState s6
    (bboSymGlChk.res.pc.eval s6 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 142) - 0x1000#64))
  have hr6 : RegsPreserved [.x7, .x13] s6 s7 := SymState.regsPreserved bboPresGlChk s6 _
  have hm6 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil bboMemNilGlChk s6 _
  have hr_s3_s7 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s3 s7 :=
    (rpApp (rpApp (rpApp hr3 hr4) hr5) hr6).mono (by decide)
  have hm_s3_s7 : ∀ a, s7.getMem a = s3.getMem a := fun a => (hm6 a).trans ((hm5 a).trans ((hm4 a).trans (hm3 a)))
  have hs6_25 : s6.getReg .x25 = BitVec.ofNat 64 (2 * base + 1) := by rw [hr5 .x25 (by decide), hr4 .x25 (by decide), hs4_25]
  have hs6_27 : s6.getReg .x27 = bboMergeS11 h targetLeaf := by
    rw [hr5 .x27 (by decide), hr4 .x27 (by decide), hr3 .x27 (by decide), hs3_27]
  have hs7_13 : s7.getReg .x13 = 0xffffffffffffffff#64 := by
    simp only [s7, SymState.toState_getReg, bboSymGlChk.res, RegFile.get, E.eval]
  -- Helper for non-saving exit from s7 (pc = idx 150)
  have finishNoSave : s7.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 150) →
      mergeSaveL h base targetLeaf cw = none →
      ∃ k t, k ≤ (if (mergeSaveL h base targetLeaf cw).isSome then 40 else 35) ∧
        Steps signImage s k k t ∧ t.pc = SG_PC_bgs_edge_guard ∧
        t.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151) ∧
        t.getReg .x26 = BitVec.ofNat 64 (5 - h) ∧ t.getReg .x27 = bboMergeS11 h targetLeaf ∧
        t.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (2 * base) (5 - h) 0 0 ∧
        t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
        t.getReg .x12 = BitVec.ofNat 64 (bgsCap (5 - h)) ∧
        t.getReg .x14 = nodeLo0 left ∧ t.getReg .x15 = nodeLo1 left ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit left) ∧
        (match mergeSaveL h base targetLeaf cw with
          | none => t.getReg .x13 = 0xffffffffffffffff#64
          | some v => v ≤ bgsCap (5 - h) ∧ t.getReg .x13 = BitVec.ofNat 64 v ∧
              t.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h))) ∧
        t.getMem (sp1 + 56#64) = nodeLo0 right ∧ t.getMem (sp1 + 64#64) = nodeLo1 right ∧
        t.getMem (sp1 + 72#64) = BitVec.ofNat 64 (nodeHiBit right) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x26, .x27] s t ∧
        MemEqOutside [(sp1.toNat + 56, sp1.toNat + 80)] s t := by
    intro hpc7 hnone
    have hstC := bboCallBegLeft s7 hpc7
    set t := (s7.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151))).setPC SG_PC_bgs_edge_guard
    have hrC : RegsPreserved [.x1] s7 t :=
      (setReg_regsPreserved (by decide) s7 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    rw [hnone]
    refine ⟨k12 + 24, t, by simp; omega,
      Steps.of_eq (((((hst12.trans hst3).trans hst4).trans hst5).trans hst6).trans hstC) rfl rfl,
      rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
      by rw [hrC .x26 (by decide), hr_s3_s7 .x26 (by decide), hs3_26],
      by rw [hrC .x27 (by decide), hr_s3_s7 .x27 (by decide), hs3_27],
      by rw [hrC .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hs5_10],
      by rw [hrC .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide), hs5_11],
      by rw [hrC .x12 (by decide), hr6 .x12 (by decide), hs6_12],
      by rw [hrC .x14 (by decide), hr6 .x14 (by decide), hr5 .x14 (by decide), hr4 .x14 (by decide), hs4_14],
      by rw [hrC .x15 (by decide), hr6 .x15 (by decide), hr5 .x15 (by decide), hr4 .x15 (by decide), hs4_15],
      by rw [hrC .x16 (by decide), hr6 .x16 (by decide), hr5 .x16 (by decide), hr4 .x16 (by decide), hs4_16],
      by rw [hrC .x13 (by decide), hs7_13],
      by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s3_s7, hs3_sp56],
      by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s3_s7, hs3_sp64],
      by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s3_s7, hs3_sp72],
      (rpApp (rpApp hr_s_s3 hr_s3_s7) hrC).mono (by decide),
      fun a ha => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s3_s7 a, hm_s_s3 a ha]⟩
  cases targetLeaf with
  | none =>
    refine finishNoSave ?_ (by simp [mergeSaveL])
    simp only [s7, SymState.toState_pc, bboSymGlChk.res, E.eval, CmpOp.eval, BinOp.eval,
      hs6_25, hs6_27, bboMergeS11]
    rw [bv_ofNat_sub1_small (by omega) (by omega)]
    have hne : BitVec.ofNat 64 (2 * base + 1 - 1) ≠ 0xffffffffffffffff#64 := bv_ofNat_ne_neg1 (by omega)
    rw [if_pos (bne_true_of_ne hne)]; decide
  | some tl =>
    rcases htgt with ⟨htl_lt, _, hs4_reg, d, rfl, hdb, hdig⟩
    have hdv : (d ⟨5 - h, by omega⟩).val ≤ bgsCap (5 - h) := hdb ⟨5 - h, by omega⟩
    by_cases hmatch : tl / 2 ^ h = 2 * base + 1
    · have hsib : (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) = 2 * base :=
        (sib_eq_even_iff _ _).mpr hmatch
      have hpc7 : s7.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 145) := by
        simp only [s7, SymState.toState_pc, bboSymGlChk.res, E.eval, CmpOp.eval, BinOp.eval,
          hs6_25, hs6_27, bboMergeS11]
        rw [bv_ofNat_sub1_small (by omega) (by omega), show 2 * base + 1 - 1 = 2 * base by omega, hsib]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      -- 6a. bboBlkGlSvPre (145..148, 3 steps) + lbu a3, 0(t0) (148, 1 step) + bboBlkGlSvPost (149, 1 step) + call (150, 1 step)
      have hst7 := symRun_reloc bboSymGlSvPre bboIndepGlSvPre (bboSub 145 3 (by omega)) s7 hpc7 trivial
      set s8 := bboSymGlSvPre.res.st.toState s7
        (bboSymGlSvPre.res.pc.eval s7 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 145) - 0x1000#64))
      have hpc8 : s8.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 148) := by
        simp only [s8, SymState.toState_pc, bboSymGlSvPre.res, E.eval]; decide
      have hr7 : RegsPreserved [.x5] s7 s8 := SymState.regsPreserved bboPresGlSvPre s7 _
      have hm7 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil bboMemNilGlSvPre s7 _
      have hs7_26 : s7.getReg .x26 = BitVec.ofNat 64 (5 - h) := by rw [hr_s3_s7 .x26 (by decide), hs3_26]
      have hs8_5 : s8.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 (5 - h) := by
        simp only [s8, SymState.toState_getReg, bboSymGlSvPre.res, RegFile.get, E.eval, BinOp.eval, hs7_26]
        exact bbo_digits_addr _
      have hv8 : accessValid (s8.getReg .x5 + signExtend12 0#12) 1 = true := by
        rw [hs8_5]; exact accessValid_digits_add (5 - h) (by omega)
      have hst8 := bboLbuAt 148 0x0002c683#32 .x13 .x5 0#12 rfl rfl s8 hpc8 hv8
      set s9 := (s8.setReg .x13 ((s8.getByte (s8.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
        (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 149))
      have hr8 : RegsPreserved [.x13] s8 s9 :=
        (setReg_regsPreserved (by decide) s8 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hm8 : ∀ a, s9.getMem a = s8.getMem a := fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hs9_13 : s9.getReg .x13 = BitVec.ofNat 64 (d ⟨5 - h, by omega⟩).val := by
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs8_5,
            show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
        have hb : s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)) =
            BitVec.ofNat 8 (d ⟨5 - h, by omega⟩).val := by
          have hm_b : s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)) =
              s.getByte (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)) := by
            have hdisj : (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)).toNat < sp1.toNat + 56 := by
              rw [bv_add_small_toNat (by simp [ADDR_DIGITS]; omega)]; simp [ADDR_DIGITS]; omega
            unfold MachineState.getByte
            rw [hm7, hm_s3_s7, hm_s_s3 _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
          rw [hm_b]; exact hdig (5 - h) (by omega)
        rw [hb]; exact bv_zeroExtend8_ofNat (by have := bgsCap_le_5 (5 - h); omega)
      have hst9 := symRun_reloc bboSymGlSvPost bboIndepGlSvPost (bboSub 149 1 (by omega)) s9 rfl trivial
      set s10 := bboSymGlSvPost.res.st.toState s9
        (bboSymGlSvPost.res.pc.eval s9 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 149) - 0x1000#64))
      have hpc10 : s10.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 150) := by
        simp only [s10, SymState.toState_pc, bboSymGlSvPost.res, E.eval]; decide
      have hr9 : RegsPreserved [.x17] s9 s10 := SymState.regsPreserved bboPresGlSvPost s9 _
      have hm9 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil bboMemNilGlSvPost s9 _
      have hs9_20 : s9.getReg .x20 = BitVec.ofNat 64 sigBase := by
        rw [hr8 .x20 (by decide), hr7 .x20 (by decide), hr_s3_s7 .x20 (by decide), hr_s_s3 .x20 (by decide), hs4_reg]
      have hs9_26 : s9.getReg .x26 = BitVec.ofNat 64 (5 - h) := by
        rw [hr8 .x26 (by decide), hr7 .x26 (by decide), hs7_26]
      have hs10_17 : s10.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h)) := by
        simp only [s10, SymState.toState_getReg, bboSymGlSvPost.res, RegFile.get, E.eval, BinOp.eval,
          hs9_20, hs9_26, bv_ofNat_add]
      have hstC := bboCallBegLeft s10 hpc10
      set t := (s10.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151))).setPC SG_PC_bgs_edge_guard
      have hrC : RegsPreserved [.x1] s10 t :=
        (setReg_regsPreserved (by decide) s10 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hr7t : RegsPreserved [.x1, .x5, .x13, .x17] s7 t :=
        (rpApp (rpApp (rpApp hr7 hr8) hr9) hrC).mono (by decide)
      have hm7t : ∀ a, t.getMem a = s7.getMem a := fun a => by
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm9 a, hm8 a, hm7 a]
      have hms_eq : mergeSaveL h base (some tl) (some d) = some (d ⟨5 - h, by omega⟩).val := by
        simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hmatch, ↓reduceIte]
      rw [hms_eq]
      refine ⟨k12 + 29, t, by simp; omega,
        Steps.of_eq ((((((((hst12.trans hst3).trans hst4).trans hst5).trans hst6).trans hst7).trans hst8).trans hst9).trans hstC)
          rfl rfl,
        rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
        by rw [hr7t .x26 (by decide), hs7_26],
        by rw [hr7t .x27 (by decide), hr_s3_s7 .x27 (by decide), hs3_27],
        by rw [hr7t .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hs5_10],
        by rw [hr7t .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide), hs5_11],
        by rw [hr7t .x12 (by decide), hr6 .x12 (by decide), hs6_12],
        by rw [hr7t .x14 (by decide), hr6 .x14 (by decide), hr5 .x14 (by decide), hr4 .x14 (by decide), hs4_14],
        by rw [hr7t .x15 (by decide), hr6 .x15 (by decide), hr5 .x15 (by decide), hr4 .x15 (by decide), hs4_15],
        by rw [hr7t .x16 (by decide), hr6 .x16 (by decide), hr5 .x16 (by decide), hr4 .x16 (by decide), hs4_16],
        ⟨hdv,
         by rw [hrC .x13 (by decide), hr9 .x13 (by decide), hs9_13],
         by rw [hrC .x17 (by decide), hs10_17]⟩,
        by rw [hm7t, hm_s3_s7, hs3_sp56], by rw [hm7t, hm_s3_s7, hs3_sp64], by rw [hm7t, hm_s3_s7, hs3_sp72],
        (rpApp (rpApp hr_s_s3 hr_s3_s7) hr7t).mono (by decide),
        fun a ha => by rw [hm7t a, hm_s3_s7 a, hm_s_s3 a ha]⟩
    · refine finishNoSave ?_ (by simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hmatch, ↓reduceIte])
      simp only [s7, SymState.toState_pc, bboSymGlChk.res, E.eval, CmpOp.eval, BinOp.eval,
        hs6_25, hs6_27, bboMergeS11]
      rw [bv_ofNat_sub1_small (by omega) (by omega), show 2 * base + 1 - 1 = 2 * base by omega]
      have hne_nat : (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) ≠ 2 * base :=
        fun h => hmatch ((sib_eq_even_iff _ _).mp h)
      have hne : BitVec.ofNat 64 (2 * base) ≠
          BitVec.ofNat 64 (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) := by
        intro heq; apply hne_nat
        have := (bv_ofNat_eq_iff_small (by omega) (by have := Nat.div_le_self tl (2 ^ h); split_ifs <;> omega)).mp heq
        exact this.symm
      rw [if_pos (bne_true_of_ne hne)]; decide

/-- Phase 3b: `idx 151..180` stores `gL` to `TSTACK[h]`, reloads `right` from `sp1 + 56..72`,
    prepares right guard args, and calls `bgs_edge_guard` with `ra = idx 181`. -/
private theorem bboMergeMidRight_spec
    (pos layer owner h base sigBase : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (gL right : Node) (sp1 : Word)
    (hl : layer < 16) (hh : h ≤ 5) (hbn : 2 * base + 1 < 64)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp1.toNat) (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151))
    (hsp : s.getReg .x2 = sp1)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * base + 1))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (5 - h))
    (hs11 : s.getReg .x27 = bboMergeS11 h targetLeaf)
    (ha4 : s.getReg .x14 = nodeLo0 gL)
    (ha5 : s.getReg .x15 = nodeLo1 gL)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gL))
    (hsp56 : s.getMem (sp1 + 56#64) = nodeLo0 right)
    (hsp64 : s.getMem (sp1 + 64#64) = nodeLo1 right)
    (hsp72 : s.getMem (sp1 + 72#64) = BitVec.ofNat 64 (nodeHiBit right))
    (hccap : CCapAt s)
    (htgt : match (generalizing := false) targetLeaf with
      | none => True
      | some tl => tl < 64 ∧ s.getReg .x20 = BitVec.ofNat 64 sigBase ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d)) :
    ∃ k t,
      k ≤ (if (mergeSaveR h base targetLeaf cw).isSome then 30 else 25) ∧
      Steps signImage s k k t ∧
      t.pc = SG_PC_bgs_edge_guard ∧
      t.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 181) ∧
      t.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (2 * base + 1) (5 - h) 0 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      t.getReg .x12 = BitVec.ofNat 64 (bgsCap (5 - h)) ∧
      t.getReg .x14 = nodeLo0 right ∧
      t.getReg .x15 = nodeLo1 right ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right) ∧
      (match mergeSaveR h base targetLeaf cw with
        | none => t.getReg .x13 = 0xffffffffffffffff#64
        | some v =>
            v ≤ bgsCap (5 - h) ∧
            t.getReg .x13 = BitVec.ofNat 64 v ∧
            t.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h))) ∧
      TStackSlot t h gL ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(0x1600 + 32 * h, 0x1600 + 32 * h + 24)] s t := by
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  -- 1. bboBlkGrStore (151..158, 7 steps): store gL to TSTACK[h]
  have hobl0 : bboSymGrStore.res.obligs s := by
    simp only [Result.obligs, bboSymGrStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs8, hsh5]
    exact ⟨by rw [bbo_tstack_16]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_8]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_0]; simpa using tstack_accessValid_off (slot := h) (off := 0) (by omega) rfl (by omega)⟩
  have hst0 := symRun_reloc bboSymGrStore bboIndepGrStore (bboSub 151 7 (by omega)) s hpc hobl0
  set s1 := bboSymGrStore.res.st.toState s
    (bboSymGrStore.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 158) := by
    simp only [s1, SymState.toState_pc, bboSymGrStore.res, E.eval]; decide
  have hr0 : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved bboPresGrStore s _
  have hm0 : MemEqOutside [(0x1600 + 32 * h, 0x1600 + 32 * h + 24)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h1 := ha (0x1600 + 32 * h, 0x1600 + 32 * h + 24) (by simp)
    simp only [bboSymGrStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [hs8, hsh5]
       intro heq; rw [heq] at h1
       rw [bv_add_small_toNat (by simp; omega)] at h1; simp at h1; omega)
  have htsk_s1 : TStackSlot s1 h gL := by
    have hne : ∀ a b : Nat, a ≤ 16 → b ≤ 16 → a ≠ b →
        ADDR_TSTACK + BitVec.ofNat 64 (32 * h + a) ≠
        ADDR_TSTACK + BitVec.ofNat 64 (32 * h) + BitVec.ofNat 64 b := by
      intro a b ha hb hab heq
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.add_assoc, bv_ofNat_add, bv_add_small_toNat (by simp [ADDR_TSTACK]; omega),
          bv_add_small_toNat (by simp [ADDR_TSTACK]; omega)] at h1; omega
    have n0_16 : ADDR_TSTACK + BitVec.ofNat 64 (32 * h) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) := by
      have := hne 0 16 (by omega) (by omega) (by omega)
      rwa [Nat.add_zero, BitVec.add_assoc, bv_ofNat_add] at this
    have n0_8 : ADDR_TSTACK + BitVec.ofNat 64 (32 * h) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) := by
      have := hne 0 8 (by omega) (by omega) (by omega)
      rwa [Nat.add_zero, BitVec.add_assoc, bv_ofNat_add] at this
    have n8_16 : ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) := by
      have := hne 8 16 (by omega) (by omega) (by omega)
      rwa [BitVec.add_assoc, bv_ofNat_add] at this
    refine ⟨?_, ?_, ?_⟩
    · simp only [s1, SymState.toState_getMem, bboSymGrStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs8, hsh5, bbo_tstack_0, bbo_tstack_8, bbo_tstack_16, n0_16, n0_8, ↓reduceIte, ha4]
    · simp only [s1, SymState.toState_getMem, bboSymGrStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs8, hsh5, bbo_tstack_8, bbo_tstack_16, n8_16, ↓reduceIte, ha5]
    · simp only [s1, SymState.toState_getMem, bboSymGrStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs8, hsh5, bbo_tstack_16, ↓reduceIte, ha6]
  -- 2. bboBlkGrLoad (158..161, 3 steps): reload right from sp1 + 56, 64, 72
  have hs1_2 : s1.getReg .x2 = sp1 := by rw [hr0 .x2 (by decide), hsp]
  have hobl1 : bboSymGrLoad.res.obligs s1 := by
    simp only [Result.obligs, bboSymGrLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_2]
    exact ⟨spill_accessValid hsp_al hsp_hi (off := 72) rfl (by omega),
           spill_accessValid hsp_al hsp_hi (off := 64) rfl (by omega),
           spill_accessValid hsp_al hsp_hi (off := 56) rfl (by omega)⟩
  have hst1 := symRun_reloc bboSymGrLoad bboIndepGrLoad (bboSub 158 3 (by omega)) s1 hpc1 hobl1
  set s2 := bboSymGrLoad.res.st.toState s1
    (bboSymGrLoad.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 158) - 0x1000#64))
  have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 161) := by
    simp only [s2, SymState.toState_pc, bboSymGrLoad.res, E.eval]; decide
  have hr1 : RegsPreserved [.x14, .x15, .x16] s1 s2 := SymState.regsPreserved bboPresGrLoad s1 _
  have hm1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil bboMemNilGrLoad s1 _
  have hmem_const : MEMORY_BYTES = 0x1000000 := rfl
  have hs1_sp : ∀ off ≤ 72, s1.getMem (sp1 + BitVec.ofNat 64 off) = s.getMem (sp1 + BitVec.ofNat 64 off) := fun off hoff =>
    hm0 _ (fun r hr => by simp at hr; subst hr; right; rw [bv_add_small_toNat (by omega)]; omega)
  have hs2_14 : s2.getReg .x14 = nodeLo0 right := by
    simp only [s2, SymState.toState_getReg, bboSymGrLoad.res, RegFile.get, E.eval, BinOp.eval, hs1_2]
    exact (hs1_sp 56 (by omega)).trans hsp56
  have hs2_15 : s2.getReg .x15 = nodeLo1 right := by
    simp only [s2, SymState.toState_getReg, bboSymGrLoad.res, RegFile.get, E.eval, BinOp.eval, hs1_2]
    exact (hs1_sp 64 (by omega)).trans hsp64
  have hs2_16 : s2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right) := by
    simp only [s2, SymState.toState_getReg, bboSymGrLoad.res, RegFile.get, E.eval, BinOp.eval, hs1_2]
    exact (hs1_sp 72 (by omega)).trans hsp72
  -- 3. bboBlkGrPreB (161..172, 11 steps) + lbu 172 + bboBlkGrChk (173..175, 2 steps)
  have hst2 := symRun_reloc bboSymGrPreB bboIndepGrPreB (bboSub 161 11 (by omega)) s2 hpc2 trivial
  set s3 := bboSymGrPreB.res.st.toState s2
    (bboSymGrPreB.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 161) - 0x1000#64))
  have hpc3 : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 172) := by
    simp only [s3, SymState.toState_pc, bboSymGrPreB.res, E.eval]; decide
  have hr2 : RegsPreserved [.x5, .x7, .x10, .x11] s2 s3 := SymState.regsPreserved bboPresGrPreB s2 _
  have hm2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil bboMemNilGrPreB s2 _
  have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 layer := by rw [hr1 .x8 (by decide), hr0 .x8 (by decide), hs0]
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hr1 .x9 (by decide), hr0 .x9 (by decide), hs1]
  have hs2_25 : s2.getReg .x25 = BitVec.ofNat 64 (2 * base + 1) := by rw [hr1 .x25 (by decide), hr0 .x25 (by decide), hs9]
  have hs2_26 : s2.getReg .x26 = BitVec.ofNat 64 (5 - h) := by rw [hr1 .x26 (by decide), hr0 .x26 (by decide), hs10]
  have hs3_5 : s3.getReg .x5 = ADDR_CCAP + BitVec.ofNat 64 (5 - h) := by
    simp only [s3, SymState.toState_getReg, bboSymGrPreB.res, RegFile.get, E.eval, BinOp.eval, hs2_26]
    exact bbo_ccap_addr _
  have hs3_10 : s3.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (2 * base + 1) (5 - h) 0 0 := by
    simp only [s3, SymState.toState_getReg, bboSymGrPreB.res, RegFile.get, E.eval, BinOp.eval, hs2_8, hs2_25, hs2_26]
    exact packHdr0_bgsGuard layer (2 * base + 1) (5 - h) hl (by omega) (by omega)
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    simp only [s3, SymState.toState_getReg, bboSymGrPreB.res, RegFile.get, E.eval, hs2_9]
  have hv3 : accessValid (s3.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [hs3_5]; exact accessValid_ccap_add (5 - h) (by omega)
  have hst3 := bboLbuAt 172 0x0002c603#32 .x12 .x5 0#12 rfl rfl s3 hpc3 hv3
  set s4 := (s3.setReg .x12 ((s3.getByte (s3.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
    (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 173))
  have hr3 : RegsPreserved [.x12] s3 s4 :=
    (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm3 : ∀ a, s4.getMem a = s3.getMem a := fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs4_12 : s4.getReg .x12 = BitVec.ofNat 64 (bgsCap (5 - h)) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3_5,
        show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
    have hb : s3.getByte (ADDR_CCAP + BitVec.ofNat 64 (5 - h)) = BitVec.ofNat 8 (bgsCap (5 - h)) := by
      have hm_b : s3.getByte (ADDR_CCAP + BitVec.ofNat 64 (5 - h)) = s.getByte (ADDR_CCAP + BitVec.ofNat 64 (5 - h)) := by
        have hdisj : (ADDR_CCAP + BitVec.ofNat 64 (5 - h)).toNat < 0x1600 + 32 * h := by
          rw [bv_add_small_toNat (by simp [ADDR_CCAP]; omega)]; simp [ADDR_CCAP]; omega
        unfold MachineState.getByte
        rw [hm2, hm1, hm0 _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
      rw [hm_b]; exact hccap.1 (5 - h) (by omega)
    rw [hb]; exact bv_zeroExtend8_ofNat (by have := bgsCap_le_5 (5 - h); omega)
  have hst4 := symRun_reloc bboSymGrChk bboIndepGrChk (bboSub 173 2 (by omega)) s4 rfl trivial
  set s5 := bboSymGrChk.res.st.toState s4
    (bboSymGrChk.res.pc.eval s4 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 173) - 0x1000#64))
  have hr4 : RegsPreserved [.x13] s4 s5 := SymState.regsPreserved bboPresGrChk s4 _
  have hm4 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil bboMemNilGrChk s4 _
  have hr_s_s5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s s5 :=
    (rpApp (rpApp (rpApp (rpApp hr0 hr1) hr2) hr3) hr4).mono (by decide)
  have hm_s1_s5 : ∀ a, s5.getMem a = s1.getMem a := fun a => (hm4 a).trans ((hm3 a).trans ((hm2 a).trans (hm1 a)))
  have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 (2 * base + 1) := by rw [hr3 .x25 (by decide), hr2 .x25 (by decide), hs2_25]
  have hs4_27 : s4.getReg .x27 = bboMergeS11 h targetLeaf := by
    rw [hr3 .x27 (by decide), hr2 .x27 (by decide), hr1 .x27 (by decide), hr0 .x27 (by decide), hs11]
  have hs5_13 : s5.getReg .x13 = 0xffffffffffffffff#64 := by
    simp only [s5, SymState.toState_getReg, bboSymGrChk.res, RegFile.get, E.eval]
  have finishNoSave : s5.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 180) →
      mergeSaveR h base targetLeaf cw = none →
      ∃ k t, k ≤ (if (mergeSaveR h base targetLeaf cw).isSome then 30 else 25) ∧
        Steps signImage s k k t ∧ t.pc = SG_PC_bgs_edge_guard ∧
        t.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 181) ∧
        t.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (2 * base + 1) (5 - h) 0 0 ∧
        t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
        t.getReg .x12 = BitVec.ofNat 64 (bgsCap (5 - h)) ∧
        t.getReg .x14 = nodeLo0 right ∧ t.getReg .x15 = nodeLo1 right ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right) ∧
        (match mergeSaveR h base targetLeaf cw with
          | none => t.getReg .x13 = 0xffffffffffffffff#64
          | some v => v ≤ bgsCap (5 - h) ∧ t.getReg .x13 = BitVec.ofNat 64 v ∧
              t.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h))) ∧
        TStackSlot t h gL ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧
        MemEqOutside [(0x1600 + 32 * h, 0x1600 + 32 * h + 24)] s t := by
    intro hpc5 hnone
    have hstC := bboCallBegRight s5 hpc5
    set t := (s5.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 181))).setPC SG_PC_bgs_edge_guard
    have hrC : RegsPreserved [.x1] s5 t :=
      (setReg_regsPreserved (by decide) s5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    rw [hnone]
    refine ⟨25, t, by simp,
      Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hstC) rfl rfl,
      rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
      by rw [hrC .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hs3_10],
      by rw [hrC .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide), hs3_11],
      by rw [hrC .x12 (by decide), hr4 .x12 (by decide), hs4_12],
      by rw [hrC .x14 (by decide), hr4 .x14 (by decide), hr3 .x14 (by decide), hr2 .x14 (by decide), hs2_14],
      by rw [hrC .x15 (by decide), hr4 .x15 (by decide), hr3 .x15 (by decide), hr2 .x15 (by decide), hs2_15],
      by rw [hrC .x16 (by decide), hr4 .x16 (by decide), hr3 .x16 (by decide), hr2 .x16 (by decide), hs2_16],
      by rw [hrC .x13 (by decide), hs5_13],
      ⟨by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s1_s5, htsk_s1.1],
       by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s1_s5, htsk_s1.2.1],
       by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s1_s5, htsk_s1.2.2]⟩,
      hr_s_s5.trans hrC (by decide) (by decide),
      fun a ha => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s1_s5 a, hm0 a ha]⟩
  cases targetLeaf with
  | none =>
    refine finishNoSave ?_ (by simp [mergeSaveR])
    simp only [s5, SymState.toState_pc, bboSymGrChk.res, E.eval, CmpOp.eval, hs4_25, hs4_27, bboMergeS11]
    have hne : BitVec.ofNat 64 (2 * base + 1) ≠ 0xffffffffffffffff#64 := bv_ofNat_ne_neg1 (by omega)
    rw [if_pos (bne_true_of_ne hne)]; decide
  | some tl =>
    rcases htgt with ⟨htl_lt, hs4_reg, d, rfl, hdb, hdig⟩
    have hdv : (d ⟨5 - h, by omega⟩).val ≤ bgsCap (5 - h) := hdb ⟨5 - h, by omega⟩
    by_cases hmatch : tl / 2 ^ h = 2 * base
    · have hsib : (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) = 2 * base + 1 :=
        (sib_eq_odd_iff _ _).mpr hmatch
      have hpc5 : s5.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 175) := by
        simp only [s5, SymState.toState_pc, bboSymGrChk.res, E.eval, CmpOp.eval, hs4_25, hs4_27, bboMergeS11, hsib,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hst5 := symRun_reloc bboSymGrSvPre bboIndepGrSvPre (bboSub 175 3 (by omega)) s5 hpc5 trivial
      set s6 := bboSymGrSvPre.res.st.toState s5
        (bboSymGrSvPre.res.pc.eval s5 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 175) - 0x1000#64))
      have hpc6 : s6.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 178) := by
        simp only [s6, SymState.toState_pc, bboSymGrSvPre.res, E.eval]; decide
      have hr5 : RegsPreserved [.x5] s5 s6 := SymState.regsPreserved bboPresGrSvPre s5 _
      have hm5 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil bboMemNilGrSvPre s5 _
      have hs5_26 : s5.getReg .x26 = BitVec.ofNat 64 (5 - h) := by rw [hr_s_s5 .x26 (by decide), hs10]
      have hs6_5 : s6.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 (5 - h) := by
        simp only [s6, SymState.toState_getReg, bboSymGrSvPre.res, RegFile.get, E.eval, BinOp.eval, hs5_26]
        exact bbo_digits_addr _
      have hv6 : accessValid (s6.getReg .x5 + signExtend12 0#12) 1 = true := by
        rw [hs6_5]; exact accessValid_digits_add (5 - h) (by omega)
      have hst6 := bboLbuAt 178 0x0002c683#32 .x13 .x5 0#12 rfl rfl s6 hpc6 hv6
      set s7 := (s6.setReg .x13 ((s6.getByte (s6.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
        (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 179))
      have hr6 : RegsPreserved [.x13] s6 s7 :=
        (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hm6 : ∀ a, s7.getMem a = s6.getMem a := fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hs7_13 : s7.getReg .x13 = BitVec.ofNat 64 (d ⟨5 - h, by omega⟩).val := by
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs6_5,
            show signExtend12 0#12 = 0#64 by decide, BitVec.add_zero]
        have hb : s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)) =
            BitVec.ofNat 8 (d ⟨5 - h, by omega⟩).val := by
          have hm_b : s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)) =
              s.getByte (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)) := by
            have hdisj : (ADDR_DIGITS + BitVec.ofNat 64 (5 - h)).toNat < 0x1600 + 32 * h := by
              rw [bv_add_small_toNat (by simp [ADDR_DIGITS]; omega)]; simp [ADDR_DIGITS]; omega
            unfold MachineState.getByte
            rw [hm5, hm_s1_s5, hm0 _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
          rw [hm_b]; exact hdig (5 - h) (by omega)
        rw [hb]; exact bv_zeroExtend8_ofNat (by have := bgsCap_le_5 (5 - h); omega)
      have hst7 := symRun_reloc bboSymGrSvPost bboIndepGrSvPost (bboSub 179 1 (by omega)) s7 rfl trivial
      set s8 := bboSymGrSvPost.res.st.toState s7
        (bboSymGrSvPost.res.pc.eval s7 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 179) - 0x1000#64))
      have hpc8 : s8.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 180) := by
        simp only [s8, SymState.toState_pc, bboSymGrSvPost.res, E.eval]; decide
      have hr7 : RegsPreserved [.x17] s7 s8 := SymState.regsPreserved bboPresGrSvPost s7 _
      have hm7 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil bboMemNilGrSvPost s7 _
      have hs7_20 : s7.getReg .x20 = BitVec.ofNat 64 sigBase := by
        rw [hr6 .x20 (by decide), hr5 .x20 (by decide), hr_s_s5 .x20 (by decide), hs4_reg]
      have hs7_26 : s7.getReg .x26 = BitVec.ofNat 64 (5 - h) := by
        rw [hr6 .x26 (by decide), hr5 .x26 (by decide), hs5_26]
      have hs8_17 : s8.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h)) := by
        simp only [s8, SymState.toState_getReg, bboSymGrSvPost.res, RegFile.get, E.eval, BinOp.eval,
          hs7_20, hs7_26, bv_ofNat_add]
      have hstC := bboCallBegRight s8 hpc8
      set t := (s8.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 181))).setPC SG_PC_bgs_edge_guard
      have hrC : RegsPreserved [.x1] s8 t :=
        (setReg_regsPreserved (by decide) s8 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hr5t : RegsPreserved [.x1, .x5, .x13, .x17] s5 t :=
        (rpApp (rpApp (rpApp hr5 hr6) hr7) hrC).mono (by decide)
      have hm5t : ∀ a, t.getMem a = s5.getMem a := fun a => by
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm7 a, hm6 a, hm5 a]
      have hms_eq : mergeSaveR h base (some tl) (some d) = some (d ⟨5 - h, by omega⟩).val := by
        simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hmatch, ↓reduceIte]
      rw [hms_eq]
      refine ⟨30, t, by simp,
        Steps.of_eq ((((((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7).trans hstC)
          rfl rfl,
        rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
        by rw [hr5t .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hs3_10],
        by rw [hr5t .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide), hs3_11],
        by rw [hr5t .x12 (by decide), hr4 .x12 (by decide), hs4_12],
        by rw [hr5t .x14 (by decide), hr4 .x14 (by decide), hr3 .x14 (by decide), hr2 .x14 (by decide), hs2_14],
        by rw [hr5t .x15 (by decide), hr4 .x15 (by decide), hr3 .x15 (by decide), hr2 .x15 (by decide), hs2_15],
        by rw [hr5t .x16 (by decide), hr4 .x16 (by decide), hr3 .x16 (by decide), hr2 .x16 (by decide), hs2_16],
        ⟨hdv,
         by rw [hrC .x13 (by decide), hr7 .x13 (by decide), hs7_13],
         by rw [hrC .x17 (by decide), hs8_17]⟩,
        ⟨by rw [hm5t, hm_s1_s5, htsk_s1.1], by rw [hm5t, hm_s1_s5, htsk_s1.2.1], by rw [hm5t, hm_s1_s5, htsk_s1.2.2]⟩,
        hr_s_s5.trans hr5t (by decide) (by decide),
        fun a ha => by rw [hm5t a, hm_s1_s5 a, hm0 a ha]⟩
    · refine finishNoSave ?_ (by simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hmatch, ↓reduceIte])
      simp only [s5, SymState.toState_pc, bboSymGrChk.res, E.eval, CmpOp.eval, hs4_25, hs4_27, bboMergeS11]
      have hne_nat : (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) ≠ 2 * base + 1 :=
        fun h => hmatch ((sib_eq_odd_iff _ _).mp h)
      have hne : BitVec.ofNat 64 (2 * base + 1) ≠
          BitVec.ofNat 64 (if (tl / 2 ^ h) % 2 = 0 then tl / 2 ^ h + 1 else tl / 2 ^ h - 1) := by
        intro heq; apply hne_nat
        have := (bv_ofNat_eq_iff_small (by omega) (by have := Nat.div_le_self tl (2 ^ h); split_ifs <;> omega)).mp heq
        exact this.symm
      rw [if_pos (bne_true_of_ne hne)]; decide

/-- Phase 3c: `idx 181..214` (33 steps) loads `gL` from `TSTACK[h]`, shifts `s9 := base`,
    and packs `wireBgsNode pos 0 layer owner (5 - h) base gL gR` into `ADDR_HBUF`. -/
private theorem bboMergeNodePack_spec
    (pos layer owner h base : Nat) (gL gR : Node)
    (hl : layer < 16) (hh : h ≤ 5) (hbn : 2 * base + 1 < 64)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 181))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * base + 1))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (5 - h))
    (ha4 : s.getReg .x14 = nodeLo0 gR)
    (ha5 : s.getReg .x15 = nodeLo1 gR)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gR))
    (htsk : TStackSlot s h gL) :
    ∃ t : MachineState,
      Steps signImage s 33 33 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 214) ∧
      t.getReg .x5 = 0#64 ∧
      t.getReg .x10 = ADDR_HBUF ∧
      t.getReg .x11 = 64#64 ∧
      t.getReg .x12 = ADDR_HOUT ∧
      t.getReg .x25 = BitVec.ofNat 64 base ∧
      hashArgumentsValid t = true ∧
      hashInput t = wireBgsNode pos 0 layer owner (5 - h) base gL gR ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x25, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1040)] s t := by
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  -- 1. bboBlkNodeA (181..189, 8 steps)
  have hoblA : bboSymNodeA.res.obligs s := by
    simp only [Result.obligs, bboSymNodeA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs8, hsh5]
    exact ⟨by rw [bbo_tstack_16]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_8]; exact tstack_accessValid_off (by omega) rfl (by omega),
           by rw [bbo_tstack_0]; simpa using tstack_accessValid_off (slot := h) (off := 0) (by omega) rfl (by omega)⟩
  have hstA := symRun_reloc bboSymNodeA bboIndepNodeA (bboSub 181 8 (by omega)) s hpc hoblA
  set s1 := bboSymNodeA.res.st.toState s
    (bboSymNodeA.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 181) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 189) := by
    simp only [s1, SymState.toState_pc, bboSymNodeA.res, E.eval]; decide
  have hrA : RegsPreserved [.x6, .x7, .x25, .x28, .x29, .x30] s s1 := SymState.regsPreserved bboPresNodeA s _
  have hmA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilNodeA s _
  have hs1_25 : s1.getReg .x25 = BitVec.ofNat 64 base := by
    simp only [s1, SymState.toState_getReg, bboSymNodeA.res, RegFile.get, E.eval, BinOp.eval, hs9]
    change BitVec.ofNat 64 (2 * base + 1) >>> 1 = BitVec.ofNat 64 base
    rw [bv_ofNat_shr (by omega)]; congr 1; omega
  have hs1_28 : s1.getReg .x28 = nodeLo0 gL := by
    simp only [s1, SymState.toState_getReg, bboSymNodeA.res, RegFile.get, E.eval, BinOp.eval,
      hs8, hsh5]; rw [bbo_tstack_0]; exact htsk.1
  have hs1_29 : s1.getReg .x29 = nodeLo1 gL := by
    simp only [s1, SymState.toState_getReg, bboSymNodeA.res, RegFile.get, E.eval, BinOp.eval,
      hs8, hsh5]; rw [bbo_tstack_8]; exact htsk.2.1
  have hs1_30 : s1.getReg .x30 = BitVec.ofNat 64 (nodeHiBit gL) := by
    simp only [s1, SymState.toState_getReg, bboSymNodeA.res, RegFile.get, E.eval, BinOp.eval,
      hs8, hsh5]; rw [bbo_tstack_16]; exact htsk.2.2
  -- 2. bboBlkNodeB (189..201, 12 steps)
  have hstB := symRun_reloc bboSymNodeB bboIndepNodeB (bboSub 189 12 (by omega)) s1 hpc1 trivial
  set s2 := bboSymNodeB.res.st.toState s1
    (bboSymNodeB.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 189) - 0x1000#64))
  have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 201) := by
    simp only [s2, SymState.toState_pc, bboSymNodeB.res, E.eval]; decide
  have hrB : RegsPreserved [.x5, .x6, .x7, .x30] s1 s2 := SymState.regsPreserved bboPresNodeB s1 _
  have hmB : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil bboMemNilNodeB s1 _
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 layer := by rw [hrA .x8 (by decide), hs0]
  have hs1_26 : s1.getReg .x26 = BitVec.ofNat 64 (5 - h) := by rw [hrA .x26 (by decide), hs10]
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gR) := by rw [hrA .x16 (by decide), ha6]
  have hs2_5 : s2.getReg .x5 = packHdr0 TAG_CIRCUIT KIND_BGS_NODE layer base (5 - h) 0 (hiMaskOf [gL, gR]) := by
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
    have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
    have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
    have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
    simp only [s2, SymState.toState_getReg, bboSymNodeB.res, RegFile.get, E.eval, BinOp.eval,
      hs1_8, hs1_25, hs1_26, hs1_30, hs1_16, hsh12, hsh16, hsh28, hsh40, hsh41]
    exact packHdr0_bgsNode layer base (5 - h) gL gR hl (by omega) (by omega)
  have hs2_6 : s2.getReg .x6 = ADDR_HBUF := by
    simp only [s2, SymState.toState_getReg, bboSymNodeB.res, RegFile.get, E.eval, ADDR_HBUF]
  -- 3. bboBlkNodeC (201..214, 13 steps)
  have hoblC : bboSymNodeC.res.obligs s2 := by
    simp only [Result.obligs, bboSymNodeC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_6, ADDR_HBUF]; decide
  have hstC := symRun_reloc bboSymNodeC bboIndepNodeC (bboSub 201 13 (by omega)) s2 hpc2 hoblC
  set t := bboSymNodeC.res.st.toState s2
    (bboSymNodeC.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 201) - 0x1000#64))
  have hpcT : t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 214) := by
    simp only [t, SymState.toState_pc, bboSymNodeC.res, E.eval]; decide
  have ht5 : t.getReg .x5 = 0#64 := by simp only [t, SymState.toState_getReg, bboSymNodeC.res, RegFile.get, E.eval]
  have ht10 : t.getReg .x10 = ADDR_HBUF := by
    simp only [t, SymState.toState_getReg, bboSymNodeC.res, RegFile.get, E.eval, ADDR_HBUF]
  have ht11 : t.getReg .x11 = 64#64 := by simp only [t, SymState.toState_getReg, bboSymNodeC.res, RegFile.get, E.eval]
  have ht12 : t.getReg .x12 = ADDR_HOUT := by
    simp only [t, SymState.toState_getReg, bboSymNodeC.res, RegFile.get, E.eval, ADDR_HOUT]
  have hrC : RegsPreserved [.x5, .x10, .x11, .x12] s2 t := SymState.regsPreserved bboPresNodeC s2 _
  have hmC : MemEqOutside [(0x1000, 0x1040)] s2 t := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [bboSymNodeC.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [Addr.eval, E.eval]; rw [hs2_6]; intro heq; rw [heq] at h1; simp [ADDR_HBUF] at h1)
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hrB .x9 (by decide), hrA .x9 (by decide), hs1]
  have hs2_28 : s2.getReg .x28 = nodeLo0 gL := by rw [hrB .x28 (by decide), hs1_28]
  have hs2_29 : s2.getReg .x29 = nodeLo1 gL := by rw [hrB .x29 (by decide), hs1_29]
  have hs2_14 : s2.getReg .x14 = nodeLo0 gR := by rw [hrB .x14 (by decide), hrA .x14 (by decide), ha4]
  have hs2_15 : s2.getReg .x15 = nodeLo1 gR := by rw [hrB .x15 (by decide), hrA .x15 (by decide), ha5]
  have hval : hashArgumentsValid t = true :=
    hashArgumentsValid_of t ADDR_HBUF ADDR_HOUT 1 ht10 (ht11.trans rfl) ht12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput t = wireBgsNode pos 0 layer owner (5 - h) base gL gR := by
    rw [hashInput_eq_mkQuery t ADDR_HBUF 1 le_rfl ht10 (ht11.trans rfl) (by decide) (by decide)]
    unfold wireBgsNode wireCircuit
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [SymState.toState_getMem]; dsimp only [bboSymNodeC.res, memEval, Addr.eval, E.eval]
       simp [hs2_6, ADDR_HBUF, hs2_5, hs2_9, hs2_28, hs2_29, hs2_14, hs2_15, nodesPayloadWord])
  refine ⟨t, Steps.of_eq ((hstA.trans hstB).trans hstC) rfl rfl,
    hpcT, ht5, ht10, ht11, ht12, by rw [hrC .x25 (by decide), hrB .x25 (by decide), hs1_25],
    hval, hq, (rpApp (rpApp hrA hrB) hrC).mono (by decide),
    fun a ha => (hmC a ha).trans ((hmB a).trans (hmA a))⟩

/-- Phase 3d: `idx 215..223` → `111` (8 steps) loads `(a4, a5, a6) = ansNode ans`, increments `s8`,
    and jumps back to `bbo_climb` (`idx 111`). -/
private theorem bboMergeNodePost_spec (ans : BitVec 256) (h : Nat)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 215))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (h0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (h1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (h2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t : MachineState,
      Steps signImage s 8 8 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
      t.getReg .x14 = nodeLo0 (ansNode ans) ∧
      t.getReg .x15 = nodeLo1 (ansNode ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
      RegsPreserved [.x6, .x14, .x15, .x16, .x24] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : bboSymNodePost.res.obligs s := by
    simp only [Result.obligs, bboSymNodePost.res, Oblig.all]
  have hst := symRun_reloc bboSymNodePost bboIndepNodePost (bboSub 215 8 (by omega)) s hpc hobl
  refine ⟨_, hst,
    by simp only [SymState.toState_pc, bboSymNodePost.res, E.eval]; decide,
    by simp only [SymState.toState_getReg, bboSymNodePost.res, RegFile.get, E.eval]
       rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, h0]
       apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [nodeLo0, ansNode, hi],
    by simp only [SymState.toState_getReg, bboSymNodePost.res, RegFile.get, E.eval]
       rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, h1]
       apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [nodeLo1, ansNode, hi],
    by simp only [SymState.toState_getReg, bboSymNodePost.res, RegFile.get, E.eval, BinOp.eval]
       rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by decide, h2]
       exact nodeHiBit_eq_and1 ans,
    by simp only [SymState.toState_getReg, bboSymNodePost.res, RegFile.get, E.eval, BinOp.eval, hs8]
       rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
    SymState.regsPreserved bboPresNodePost s _,
    SymState.memEq_of_nil bboMemNilNodePost s _⟩

/-- Exact lockstep simulation of one `bbo_climb` merge iteration (`idx 111..223` → `111`)
    against `Scheme.bgsMergeEdgeM`. -/
theorem bboMergeEdge_spec
    (pos layer owner h base sigBase : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits)
    (left right : Node) (svL svR : List Node) (sp1 : Word)
    (hl : layer < 16) (hh : h ≤ 5) (hbn : 2 * base + 1 < 64)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp1.toNat) (hsp_hi : sp1.toNat + 80 ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111))
    (hsp : s.getReg .x2 = sp1)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * base + 1))
    (ha4 : s.getReg .x14 = nodeLo0 right)
    (ha5 : s.getReg .x15 = nodeLo1 right)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right))
    (htsk : TStackSlot s h left)
    (hccap : CCapAt s)
    (htgt : match (generalizing := false) targetLeaf with
      | none => s.getReg .x19 = 0xffffffffffffffff#64
      | some tl =>
          tl < 64 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧ s.getReg .x20 = BitVec.ofNat 64 sigBase ∧
          sigBase + 7 ≤ TOTAL_NODES ∧
          (tl / 2 ^ (h + 1) = base → SigHiZero s (sigBase + (5 - h)) (sigBase + (5 - h) + 1)) ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d)) :
    SimRun signImage s (bgsMergeEdgeM pos layer owner h base targetLeaf cw left right svL svR)
      (bboMergeMaxSteps h)
      (fun t res cost =>
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 base ∧
        RegsPreserved bboMergeClob s t ∧
        (match targetLeaf with
          | none =>
              res.2 = [] ∧
              SigRegionPreserved sigBase sigBase s t ∧
              MemEqOutside (bboMergeMem sp1 h) s t
          | some tl =>
              if tl / 2 ^ (h + 1) = base then
                ∃ m, res.2 = m :: (if tl / 2 ^ h = 2 * base then svL else svR) ∧
                SigNodeAt t (sigBase + (5 - h)) m ∧
                SigRegionPreserved (sigBase + (5 - h)) (sigBase + (5 - h) + 1) s t ∧
                MemAlignedEqOutside ((0x0060, 0x0bf8) :: bboMergeMem sp1 h) s t
              else
                res.2 = [] ∧
                SigRegionPreserved sigBase sigBase s t ∧
                MemEqOutside (bboMergeMem sp1 h) s t) ∧
        cost.steps ≤ bboMergeMaxSteps h ∧
        cost.cycles ≤ bboMergeMaxCycles h ∧
        cost.blocks = bboMergeQueries h ∧
        cost.calls = bboMergeQueries h) := by
  have hmem_const : MEMORY_BYTES = 0x1000000 := rfl
  have hsp_hi0 : sp1.toNat ≤ MEMORY_BYTES := by omega
  have hcap_le : bgsCap (5 - h) ≤ 128 := le_trans (bgsCap_le_5 (5 - h)) (by decide)
  have hmer_excl : ¬ ((mergeSaveL h base targetLeaf cw).isSome ∧ (mergeSaveR h base targetLeaf cw).isSome) := by
    cases targetLeaf with
    | none => simp [mergeSaveL]
    | some tl =>
      cases cw with
      | none => simp [mergeSaveL]
      | some d =>
        simp only [mergeSaveL, mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte]
        split_ifs <;> first | omega | simp
  have htgt_pre : match (generalizing := false) targetLeaf with
      | none => s.getReg .x19 = 0xffffffffffffffff#64
      | some tl =>
          tl < 64 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧ s.getReg .x20 = BitVec.ofNat 64 sigBase ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d) := by
    cases targetLeaf with
    | none => exact htgt
    | some tl => rcases htgt with ⟨h1, h2, h3, _, _, h6⟩; exact ⟨h1, h2, h3, h6⟩
  -- 1. PreLeft (111..150)
  obtain ⟨kL, s1, hkL_le, hstL, hs1_pc, hs1_ra, hs1_26, hs1_27, hs1_10, hs1_11, hs1_12, hs1_14, hs1_15, hs1_16,
    hs1_svL, hs1_sp56, hs1_sp64, hs1_sp72, hrL, hmL⟩ :=
    bboMergePreLeft_spec pos layer owner h base sigBase targetLeaf cw left right sp1
      hl hh hbn hsp_al hsp_lo hsp_hi s hpc hsp hs0 hs1 hs8 hs9 ha4 ha5 ha6 htsk hccap htgt_pre
  have hs1_sp : s1.getReg .x2 = sp1 := by rw [hrL .x2 (by decide), hsp]
  have hsaveL_eg : match (generalizing := false) mergeSaveL h base targetLeaf cw with
      | none => s1.getReg .x13 = 0xffffffffffffffff#64
      | some v =>
          v ≤ bgsCap (5 - h) ∧ s1.getReg .x13 = BitVec.ofNat 64 v ∧
          s1.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h)) ∧ sigBase + (5 - h) < TOTAL_NODES ∧
          SigHiZero s1 (sigBase + (5 - h)) (sigBase + (5 - h) + 1) ∧ TabsAt s1 := by
    cases targetLeaf with
    | none => simpa [mergeSaveL] using hs1_svL
    | some tl =>
      rcases htgt with ⟨_, _, _, hsb_le, hhz, d, hcw, _⟩
      subst hcw
      by_cases hm : tl / 2 ^ h = 2 * base + 1
      · simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hm, ↓reduceIte] at hs1_svL ⊢
        rcases hs1_svL with ⟨hv, h13, h17⟩
        have hhz' := hhz ((div_pow_succ_eq_iff tl h base).mpr (Or.inr hm))
        refine ⟨hv, h13, h17, by omega, fun idx h1 h2 => ⟨(hhz' idx h1 h2).1, ?_⟩,
          TabsAt.of_memEqOutside hmL (fun r hr => by simp at hr; subst hr; right; omega) hccap.2⟩
        have hp := hiPos_le idx (by omega)
        have hb : s1.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8)) =
            s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8)) := by
          have ha_lt : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8)).toNat < sp1.toNat + 56 := by
            rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega)]
            simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega
          unfold MachineState.getByte
          rw [hmL _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
        rw [hb]; exact (hhz' idx h1 h2).2
      · simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hm, ↓reduceIte] at hs1_svL ⊢
        exact hs1_svL
  have hEGL := bgsEdgeGuard_clean pos layer owner (5 - h) (2 * base) (bgsCap (5 - h)) (sigBase + (5 - h))
    (mergeSaveL h base targetLeaf cw) left hl (by omega) (by omega) hcap_le s1 hs1_pc
    (by rw [hs1_sp]; exact hsp_al) (by rw [hs1_sp]; exact hsp_lo) (by rw [hs1_sp]; exact hsp_hi0)
    hs1_10 hs1_11 hs1_12 hs1_14 hs1_15 hs1_16 hsaveL_eg
  have hRunL := SimRun.steps_then hstL hEGL
  unfold bgsMergeEdgeM
  change SimRun signImage s (do
    let gpL ← bgsGuardWithSave pos layer owner (5 - h) (2 * base) (bgsCap (5 - h)) (mergeSaveL h base targetLeaf cw) left
    let gpR ← bgsGuardWithSave pos layer owner (5 - h) (2 * base + 1) (bgsCap (5 - h)) (mergeSaveR h base targetLeaf cw) right
    let ans ← hQuery (wireBgsNode pos 0 layer owner (5 - h) base gpL.1 gpR.1)
    let root := ansNode ans
    match targetLeaf with
    | none => pure (root, [])
    | some tl =>
        if tl / 2 ^ h = 2 * base then pure (root, (match gpR.2 with | some m => m :: svL | none => svL))
        else if tl / 2 ^ h = 2 * base + 1 then pure (root, (match gpL.2 with | some m => m :: svR | none => svR))
        else pure (root, [])) (bboMergeMaxSteps h) _
  -- Outer bind after left guard
  set mRest := (if (mergeSaveR h base targetLeaf cw).isSome then 30 else 25) +
    (if (mergeSaveR h base targetLeaf cw).isNone then 23 + 18 * bgsCap (5 - h) else 66 + 18 * bgsCap (5 - h)) + 42
  refine (SimRun.bind
    (ideal₂ := fun gpL => do
      let gpR ← bgsGuardWithSave pos layer owner (5 - h) (2 * base + 1) (bgsCap (5 - h)) (mergeSaveR h base targetLeaf cw) right
      let ans ← hQuery (wireBgsNode pos 0 layer owner (5 - h) base gpL.1 gpR.1)
      let root := ansNode ans
      match targetLeaf with
      | none => pure (root, [])
      | some tl =>
          if tl / 2 ^ h = 2 * base then pure (root, (match gpR.2 with | some m => m :: svL | none => svL))
          else if tl / 2 ^ h = 2 * base + 1 then pure (root, (match gpL.2 with | some m => m :: svR | none => svR))
          else pure (root, []))
    (m₂ := mRest)
    (P₂ := fun _ gpL _ t res cRest =>
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
      t.getReg .x14 = nodeLo0 res.1 ∧
      t.getReg .x15 = nodeLo1 res.1 ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
      t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 base ∧
      RegsPreserved bboMergeClob s t ∧
      (match targetLeaf with
        | none =>
            res.2 = [] ∧
            SigRegionPreserved sigBase sigBase s t ∧
            MemEqOutside (bboMergeMem sp1 h) s t
        | some tl =>
            if tl / 2 ^ (h + 1) = base then
              ∃ m, res.2 = m :: (if tl / 2 ^ h = 2 * base then svL else svR) ∧
              SigNodeAt t (sigBase + (5 - h)) m ∧
              SigRegionPreserved (sigBase + (5 - h)) (sigBase + (5 - h) + 1) s t ∧
              MemAlignedEqOutside ((0x0060, 0x0bf8) :: bboMergeMem sp1 h) s t
            else
              res.2 = [] ∧
              SigRegionPreserved sigBase sigBase s t ∧
              MemEqOutside (bboMergeMem sp1 h) s t) ∧
      cRest.steps ≤ (if (mergeSaveR h base targetLeaf cw).isSome then 30 else 25) +
          (if (mergeSaveR h base targetLeaf cw).isNone then 23 + 18 * bgsCap (5 - h) else 66 + 18 * bgsCap (5 - h)) + 42 ∧
      cRest.cycles ≤ (if (mergeSaveR h base targetLeaf cw).isSome then 30 else 25) +
          (if (mergeSaveR h base targetLeaf cw).isNone then 23 + 147 * bgsCap (5 - h) else 66 + 147 * bgsCap (5 - h)) + 171 ∧
      cRest.blocks = bgsCap (5 - h) + 1 ∧
      cRest.calls = bgsCap (5 - h) + 1)
    hRunL (fun u1 gpL _ ⟨cEGL, ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hrEGL, hmEGL, _, _, _, _⟩, _, _⟩ _ => by
      have hu1_pc' : u1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151) := by
        rw [hu1_pc, hs1_ra]; exact bv_and_not1_even (by decide)
      have hr_s_u1 : RegsPreserved bboMergeClob s u1 :=
        hrL.trans hrEGL (by decide) (by decide)
      have hu1_ma_s1 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp1) s1 u1 := by
        rw [hs1_sp] at hmEGL
        cases hse : mergeSaveL h base targetLeaf cw with
        | none =>
          rw [hse] at hmEGL
          exact (MemAlignedEqOutside.of_memEqOutside hmEGL.2.1).mono_ranges (fun r hr a ha => ha r (by simp [hr]))
        | some v =>
          rw [hse] at hmEGL; obtain ⟨_, _, _, _, hma⟩ := hmEGL; exact hma
      have hma_s_u1 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bboMergeMem sp1 h) s u1 := by
        have h1 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bboMergeMem sp1 h) s s1 :=
          (MemAlignedEqOutside.of_memEqOutside hmL).mono_ranges (fun r hr a ha => by
            simp at hr; subst hr; exact ha (sp1.toNat + 56, sp1.toNat + 80) (by simp [bboMergeMem]))
        have h2 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bboMergeMem sp1 h) s1 u1 :=
          hu1_ma_s1.mono_ranges (fun r hr a ha => by
            simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · exact ha (0x0060, 0x0bf8) (by simp)
            · exact ha (0x1000, 0x1040) (by simp [bboMergeMem])
            · exact ha (0x1200, 0x1220) (by simp [bboMergeMem])
            · exact ha (sp1.toNat - 48, sp1.toNat) (by simp [bboMergeMem]))
        exact h1.trans h2
      have hu1_keep_hi : ∀ a : Word, a.toNat % 8 = 0 →
          (∀ rng ∈ ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp1), a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) →
          u1.getMem a = s1.getMem a := fun a hal ha => hu1_ma_s1 a hal ha
      have hu1_sp_slot : ∀ off ∈ ([56, 64, 72] : List Nat),
          u1.getMem (sp1 + BitVec.ofNat 64 off) = s1.getMem (sp1 + BitVec.ofNat 64 off) := fun off hoff => by
        have hoff_p : off % 8 = 0 ∧ off ≤ 72 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
          rcases hoff with rfl | rfl | rfl <;> omega
        apply hu1_keep_hi _ (by rw [bv_add_small_toNat (by omega)]; omega)
        intro r hr; simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [bv_add_small_toNat (by omega)]
        rcases hr with rfl | rfl | rfl | rfl <;> omega
      have hu1_ccap : CCapAt u1 := ⟨fun j hj => by
        have hba : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320 + j := by
          rw [bv_add_small_toNat (by simp [ADDR_CCAP]; omega)]; simp [ADDR_CCAP]
        have h1 : u1.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s1.getByte (ADDR_CCAP + BitVec.ofNat 64 j) :=
          hu1_ma_s1.getByte (fun r hr => by
            simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl <;> omega) _ (fun r hr => by
            simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
            rw [hba]; rcases hr with rfl | rfl | rfl | rfl <;> omega)
        have h2 : s1.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) := by
          unfold MachineState.getByte
          rw [hmL _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat, hba]; omega)]
        rw [h1, h2]; exact hccap.1 j hj,
        TabsAt.of_getMem (fun a hal ha1 ha2 => by
          rw [hu1_ma_s1 a hal (fun r hr => by
              simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl <;> omega),
            hmL _ (fun r hr => by simp at hr; subst hr; first | (left; omega) | (right; omega))]) hccap.2⟩
      have hu1_tgt : match (generalizing := false) targetLeaf with
          | none => True
          | some tl => tl < 64 ∧ u1.getReg .x20 = BitVec.ofNat 64 sigBase ∧
              (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt u1 d) := by
        cases targetLeaf with
        | none => trivial
        | some tl =>
          rcases htgt with ⟨htl_lt, _, hs4_reg, _, _, d, hcw, hdb, hdig⟩
          refine ⟨htl_lt, by rw [hr_s_u1 .x20 (by decide), hs4_reg], d, hcw, hdb, fun j hj => ?_⟩
          have hba : (ADDR_DIGITS + BitVec.ofNat 64 j).toNat = 0x1300 + j := by
            rw [bv_add_small_toNat (by simp [ADDR_DIGITS]; omega)]; simp [ADDR_DIGITS]
          have h1 : u1.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) :=
            hu1_ma_s1.getByte (fun r hr => by
              simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl <;> omega) _ (fun r hr => by
              simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
              rw [hba]; rcases hr with rfl | rfl | rfl | rfl <;> omega)
          have h2 : s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) := by
            unfold MachineState.getByte
            rw [hmL _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat, hba]; omega)]
          rw [h1, h2]; exact hdig j hj
      -- 2. MidRight (151..180)
      obtain ⟨kR, u2, hkR_le, hstR, hu2_pc, hu2_ra, hu2_10, hu2_11, hu2_12, hu2_14, hu2_15, hu2_16,
        hu2_svR, hu2_tsk, hrR, hmR⟩ :=
        bboMergeMidRight_spec pos layer owner h base sigBase targetLeaf cw gpL.1 right sp1
          hl hh hbn hsp_al hsp_lo hsp_hi u1 hu1_pc'
          (by rw [hr_s_u1 .x2 (by decide), hsp])
          (by rw [hr_s_u1 .x8 (by decide), hs0])
          (by rw [hr_s_u1 .x9 (by decide), hs1])
          (by rw [hrEGL .x24 (by decide), hrL .x24 (by decide), hs8])
          (by rw [hrEGL .x25 (by decide), hrL .x25 (by decide), hs9])
          (by rw [hrEGL .x26 (by decide), hs1_26])
          (by rw [hrEGL .x27 (by decide), hs1_27])
          hu1_14 hu1_15 hu1_16
          ((hu1_sp_slot 56 (by simp)).trans hs1_sp56)
          ((hu1_sp_slot 64 (by simp)).trans hs1_sp64)
          ((hu1_sp_slot 72 (by simp)).trans hs1_sp72)
          hu1_ccap hu1_tgt
      have hu2_sp : u2.getReg .x2 = sp1 := by rw [hrR .x2 (by decide), hr_s_u1 .x2 (by decide), hsp]
      have hsaveR_eg : match (generalizing := false) mergeSaveR h base targetLeaf cw with
          | none => u2.getReg .x13 = 0xffffffffffffffff#64
          | some v =>
              v ≤ bgsCap (5 - h) ∧ u2.getReg .x13 = BitVec.ofNat 64 v ∧
              u2.getReg .x17 = BitVec.ofNat 64 (sigBase + (5 - h)) ∧ sigBase + (5 - h) < TOTAL_NODES ∧
              SigHiZero u2 (sigBase + (5 - h)) (sigBase + (5 - h) + 1) ∧ TabsAt u2 := by
        cases htl : targetLeaf with
        | none => simpa [mergeSaveR, htl] using hu2_svR
        | some tl =>
          rw [htl] at htgt
          rcases htgt with ⟨_, _, _, hsb_le, hhz, d, hcw, _⟩
          subst hcw
          by_cases hm : tl / 2 ^ h = 2 * base
          · simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, htl, hm, ↓reduceIte] at hu2_svR ⊢
            rcases hu2_svR with ⟨hv, h13, h17⟩
            have hhz' := hhz ((div_pow_succ_eq_iff tl h base).mpr (Or.inl hm))
            have hseL_none : mergeSaveL h base (some tl) (some d) = none := by
              simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte,
                show ¬ (tl / 2 ^ h = 2 * base + 1) by omega, ↓reduceIte]
            rw [hs1_sp, htl, hseL_none] at hmEGL
            have hm_s1_u1 := hmEGL.2.1
            refine ⟨hv, h13, h17, by omega, fun idx h1 h2 => ⟨(hhz' idx h1 h2).1, ?_⟩,
              TabsAt.of_getMem (fun a hal ha1 ha2 => by
                rw [hmR _ (fun r hr => by simp at hr; subst hr; first | (left; omega) | (right; omega)),
                  hm_s1_u1 _ (fun r hr => by
                    simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl <;> omega),
                  hmL _ (fun r hr => by simp at hr; subst hr; first | (left; omega) | (right; omega))]) hccap.2⟩
            have hp := hiPos_le idx (by omega)
            have hlt_lo : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8)).toNat < 0x1000 := by
              rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega)]
              simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega
            have hb : u2.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8)) =
                s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8)) := by
              unfold MachineState.getByte
              rw [hmR _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega),
                  hm_s1_u1 _ (fun r hr => by
                    simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
                    left; rw [alignToDword_toNat]; rcases hr with rfl | rfl | rfl <;> omega),
                  hmL _ (fun r hr => by simp at hr; subst hr; left; rw [alignToDword_toNat]; omega)]
            rw [hb]; exact (hhz' idx h1 h2).2
          · simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, htl, hm, ↓reduceIte] at hu2_svR ⊢
            exact hu2_svR
      have hEGR := bgsEdgeGuard_clean pos layer owner (5 - h) (2 * base + 1) (bgsCap (5 - h)) (sigBase + (5 - h))
        (mergeSaveR h base targetLeaf cw) right hl (by omega) (by omega) hcap_le u2 hu2_pc
        (by rw [hu2_sp]; exact hsp_al) (by rw [hu2_sp]; exact hsp_lo) (by rw [hu2_sp]; exact hsp_hi0)
        hu2_10 hu2_11 hu2_12 hu2_14 hu2_15 hu2_16 hsaveR_eg
      have hRunR := SimRun.steps_then hstR hEGR
      -- Inner bind after right guard → NodePack + Hash + NodePost
      refine (SimRun.bind
        (ideal₂ := fun gpR => do
          let ans ← hQuery (wireBgsNode pos 0 layer owner (5 - h) base gpL.1 gpR.1)
          let root := ansNode ans
          match targetLeaf with
          | none => pure (root, [])
          | some tl =>
              if tl / 2 ^ h = 2 * base then pure (root, (match gpR.2 with | some m => m :: svL | none => svL))
              else if tl / 2 ^ h = 2 * base + 1 then pure (root, (match gpL.2 with | some m => m :: svR | none => svR))
              else pure (root, []))
        (m₂ := 42)
        (P₂ := fun _ gpR _ t res cN =>
          t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
          t.getReg .x25 = BitVec.ofNat 64 base ∧
          RegsPreserved bboMergeClob s t ∧
          (match targetLeaf with
            | none =>
                res.2 = [] ∧ SigRegionPreserved sigBase sigBase s t ∧ MemEqOutside (bboMergeMem sp1 h) s t
            | some tl =>
                if tl / 2 ^ (h + 1) = base then
                  ∃ m, res.2 = m :: (if tl / 2 ^ h = 2 * base then svL else svR) ∧
                  SigNodeAt t (sigBase + (5 - h)) m ∧
                  SigRegionPreserved (sigBase + (5 - h)) (sigBase + (5 - h) + 1) s t ∧
                  MemAlignedEqOutside ((0x0060, 0x0bf8) :: bboMergeMem sp1 h) s t
                else
                  res.2 = [] ∧ SigRegionPreserved sigBase sigBase s t ∧ MemEqOutside (bboMergeMem sp1 h) s t) ∧
          cN = ⟨42, 171, 1, 1⟩)
        hRunR (fun u3 gpR _ ⟨cEGR, ⟨hu3_pc, hu3_14, hu3_15, hu3_16, hrEGR, hmEGR, _, _, _, _⟩, _, _⟩ _ => by
          have hu3_pc' : u3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 181) := by
            rw [hu3_pc, hu2_ra]; exact bv_and_not1_even (by decide)
          have hr_u1_u3 : RegsPreserved bboMergeClob u1 u3 :=
            hrR.trans hrEGR (by decide) (by decide)
          have hr_s_u3 : RegsPreserved bboMergeClob s u3 :=
            hr_s_u1.trans hr_u1_u3 (fun _ h => h) (fun _ h => h)
          have hu3_ma_u2 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp1) u2 u3 := by
            rw [hu2_sp] at hmEGR
            cases hse : mergeSaveR h base targetLeaf cw with
            | none =>
              rw [hse] at hmEGR
              exact (MemAlignedEqOutside.of_memEqOutside hmEGR.2.1).mono_ranges (fun r hr a ha => ha r (by simp [hr]))
            | some v =>
              rw [hse] at hmEGR; obtain ⟨_, _, _, _, hma⟩ := hmEGR; exact hma
          have hu3_tsk : TStackSlot u3 h gpL.1 := by
            have hkeep : ∀ off ≤ 16, off % 8 = 0 →
                u3.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + off)) =
                u2.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + off)) := fun off hoff hoff8 => by
              have ha : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + off)).toNat = 0x1600 + 32 * h + off := by
                rw [bv_add_small_toNat (by simp [ADDR_TSTACK]; omega)]; simp [ADDR_TSTACK]; omega
              exact hu3_ma_u2 _ (by rw [ha]; omega) (fun r hr => by
                simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
                rw [ha]; rcases hr with rfl | rfl | rfl | rfl <;> omega)
            exact ⟨by simpa using (hkeep 0 (by omega) rfl).trans hu2_tsk.1,
                   (hkeep 8 (by omega) rfl).trans hu2_tsk.2.1,
                   (hkeep 16 (by omega) rfl).trans hu2_tsk.2.2⟩
          obtain ⟨u4, hstNP, hu4_pc, hu4_5, hu4_10, hu4_11, hu4_12, hu4_25, hvalN, hqN, hrNP, hmNP⟩ :=
            bboMergeNodePack_spec pos layer owner h base gpL.1 gpR.1 hl hh hbn u3 hu3_pc'
              (by rw [hr_s_u3 .x8 (by decide), hs0])
              (by rw [hr_s_u3 .x9 (by decide), hs1])
              (by rw [hrEGR .x24 (by decide), hrR .x24 (by decide), hrEGL .x24 (by decide), hrL .x24 (by decide), hs8])
              (by rw [hrEGR .x25 (by decide), hrR .x25 (by decide), hrEGL .x25 (by decide), hrL .x25 (by decide), hs9])
              (by rw [hrEGR .x26 (by decide), hrR .x26 (by decide), hrEGL .x26 (by decide), hs1_26])
              hu3_14 hu3_15 hu3_16 hu3_tsk
          have hfEc : fetch signImage u4 = some (.base .ECALL) := by
            rw [CodeAt.fetch_at codeAt_bboH_sign 214 0x00000073#32 bboEcallNode u4 hu4_pc, decode_ecall]
          have hHashN := SimRun.steps_then hstNP (SimRun.of_hash hfEc hu4_5 hvalN hqN)
          have hPostN := SimRun.then_exists
            (Q := fun w ans _ t =>
              t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
              t.getReg .x14 = nodeLo0 (ansNode ans) ∧
              t.getReg .x15 = nodeLo1 (ansNode ans) ∧
              t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) ∧
              t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
              RegsPreserved [.x6, .x14, .x15, .x16, .x24] w t ∧
              (∀ a, t.getMem a = w.getMem a))
            (k := 8) (cyc := 8) hHashN
            (fun w ans _ ⟨_, ⟨hw_eq, _⟩, _, _⟩ _ => by
              subst hw_eq
              have hpcW : (writeHash u4 ans).pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 215) := by
                rw [writeHash_pc, hu4_pc]; decide
              have hww := writeHash_getMem_words u4 ans
              rw [hu4_12] at hww
              exact bboMergeNodePost_spec ans h (writeHash u4 ans) hpcW
                (by rw [writeHash_regsPreserved [] u4 ans .x24 (by simp), hrNP .x24 (by decide),
                        hrEGR .x24 (by decide), hrR .x24 (by decide), hrEGL .x24 (by decide), hrL .x24 (by decide), hs8])
                hww.1 hww.2.1 hww.2.2.1)
          let mkRes : BitVec 256 → Node × List Node := fun ans =>
            let root := ansNode ans
            match (generalizing := false) targetLeaf with
            | none => (root, [])
            | some tl =>
                if tl / 2 ^ h = 2 * base then (root, (match gpR.2 with | some m => m :: svL | none => svL))
                else if tl / 2 ^ h = 2 * base + 1 then (root, (match gpL.2 with | some m => m :: svR | none => svR))
                else (root, [])
          have hmap_eq : (do
              let ans ← hQuery (wireBgsNode pos 0 layer owner (5 - h) base gpL.1 gpR.1)
              let root := ansNode ans
              match targetLeaf with
              | none => pure (root, [])
              | some tl =>
                  if tl / 2 ^ h = 2 * base then pure (root, (match gpR.2 with | some m => m :: svL | none => svL))
                  else if tl / 2 ^ h = 2 * base + 1 then pure (root, (match gpL.2 with | some m => m :: svR | none => svR))
                  else pure (root, [])) =
              mkRes <$> hQuery (wireBgsNode pos 0 layer owner (5 - h) base gpL.1 gpR.1) := by
            rw [map_eq_pure_bind]
            congr 1; funext ans; dsimp only [mkRes]
            cases targetLeaf with
            | none => rfl
            | some tl => dsimp only; split_ifs <;> rfl
          rw [hmap_eq]
          refine (SimRun.map mkRes hPostN).conseq (m₂ := 42) (by omega) ?_
          rintro t res cN ⟨ans, ⟨w, cNa, ⟨cH, ⟨rfl, rfl⟩, _, rfl⟩, _,
            ⟨htpc, ht14, ht15, ht16, ht24, hrPostN, hmPostN⟩, rfl⟩, rfl⟩ _
          have hmem_u3_t : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u3 t := fun a ha => by
            have h1 := ha (0x1000, 0x1040) (by simp)
            have h2 := ha (0x1200, 0x1220) (by simp)
            rw [hmPostN a,
              writeHash_getMem_ne u4 ans a
                (by rw [hu4_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
                (by rw [hu4_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
                (by rw [hu4_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
                (by rw [hu4_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2),
              hmNP a (fun r hr => by simp at hr; rwa [hr])]
          have hsr_u3_t0 : SigRegionPreserved 0 0 u3 t :=
            SigRegionPreserved.of_memEqOutside hmem_u3_t (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> omega)
          have hsr_u1_u2_0 : SigRegionPreserved 0 0 u1 u2 :=
            SigRegionPreserved.of_memEqOutside hmR (fun r hr => by simp at hr; subst hr; omega)
          have hsr_s_s1_0 : SigRegionPreserved 0 0 s s1 :=
            SigRegionPreserved.of_memEqOutside hmL (fun r hr => by simp at hr; subst hr; omega)
          have hma_u1_t : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bboMergeMem sp1 h) u1 t := by
            have h1 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bboMergeMem sp1 h) u1 u2 :=
              (MemAlignedEqOutside.of_memEqOutside hmR).mono_ranges (fun r hr a ha => by
                simp at hr; subst hr; exact ha (0x1600 + 32 * h, 0x1600 + 32 * h + 24) (by simp [bboMergeMem]))
            have h2 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bboMergeMem sp1 h) u2 u3 :=
              hu3_ma_u2.mono_ranges (fun r hr a ha => by
                simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl
                · exact ha (0x0060, 0x0bf8) (by simp)
                · exact ha (0x1000, 0x1040) (by simp [bboMergeMem])
                · exact ha (0x1200, 0x1220) (by simp [bboMergeMem])
                · exact ha (sp1.toNat - 48, sp1.toNat) (by simp [bboMergeMem]))
            have h3 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bboMergeMem sp1 h) u3 t :=
              (MemAlignedEqOutside.of_memEqOutside hmem_u3_t).mono_ranges (fun r hr a ha => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact ha (0x1000, 0x1040) (by simp [bboMergeMem])
                · exact ha (0x1200, 0x1220) (by simp [bboMergeMem]))
            exact (h1.trans h2).trans h3
          have hma_s_t : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bboMergeMem sp1 h) s t :=
            hma_s_u1.trans hma_u1_t
          have hr_u3_t : RegsPreserved bboMergeClob u3 t :=
            (rpApp (rpApp hrNP (writeHash_regsPreserved [] u4 ans)) hrPostN).mono (by decide)
          have hres1 : (mkRes ans).1 = ansNode ans := by
            dsimp only [mkRes]
            cases targetLeaf with
            | none => rfl
            | some tl => dsimp only; split_ifs <;> rfl
          refine ⟨htpc, by rw [hres1]; exact ht14, by rw [hres1]; exact ht15, by rw [hres1]; exact ht16,
            ht24, by rw [hrPostN .x25 (by decide), writeHash_regsPreserved [] u4 ans .x25 (by simp), hu4_25],
            hr_s_u3.trans hr_u3_t (fun _ h => h) (fun _ h => h), ?_,
            by simp [ExecCost.add, blocks_wireBgsNode, ORACLE_QUERY_RISCV_CYCLES]⟩
          rw [hs1_sp] at hmEGL; rw [hu2_sp] at hmEGR
          -- Helper for both-none MemEqOutside
          have hboth_none : mergeSaveL h base targetLeaf cw = none → mergeSaveR h base targetLeaf cw = none →
              MemEqOutside (bboMergeMem sp1 h) s t := by
            intro hnL hnR a ha
            rw [hnL] at hmEGL; rw [hnR] at hmEGR
            have h1 := hmEGL.2.1; have h2 := hmEGR.2.1
            have hsubEG : ∀ r ∈ bgsEdgeGuardMem sp1, a.toNat < r.1 ∨ r.2 ≤ a.toNat := fun r hr => by
              simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact ha (0x1000, 0x1040) (by simp [bboMergeMem])
              · exact ha (0x1200, 0x1220) (by simp [bboMergeMem])
              · exact ha (sp1.toNat - 48, sp1.toNat) (by simp [bboMergeMem])
            rw [hmem_u3_t a (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl
                  · exact ha (0x1000, 0x1040) (by simp [bboMergeMem])
                  · exact ha (0x1200, 0x1220) (by simp [bboMergeMem])),
                h2 a hsubEG,
                hmR a (fun r hr => by simp at hr; subst hr; exact ha (0x1600 + 32 * h, 0x1600 + 32 * h + 24) (by simp [bboMergeMem])),
                h1 a hsubEG,
                hmL a (fun r hr => by simp at hr; subst hr; exact ha (sp1.toNat + 56, sp1.toNat + 80) (by simp [bboMergeMem]))]
          cases htl : targetLeaf with
          | none =>
            have hm_all := hboth_none (by simp [mergeSaveL, htl]) (by simp [mergeSaveR, htl])
            refine ⟨by simp [mkRes, htl],
              SigRegionPreserved.of_memEqOutside hm_all (fun r hr => by
                simp only [bboMergeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega),
              hm_all⟩
          | some tl =>
            rw [htl] at htgt
            rcases htgt with ⟨_, _, _, hsb_le, _, d, hcw, _⟩
            by_cases hsub : tl / 2 ^ (h + 1) = base
            · simp only [hsub, ↓reduceIte]
              rcases (div_pow_succ_eq_iff tl h base).mp hsub with hLcase | hRcase
              · -- tl / 2^h = 2 * base → saveL = none, saveR = some
                have hnL : mergeSaveL h base (some tl) (some d) = none := by
                  simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte,
                    show ¬ (tl / 2 ^ h = 2 * base + 1) by omega, ↓reduceIte]
                have hsR : mergeSaveR h base (some tl) (some d) = some (d ⟨5 - h, by omega⟩).val := by
                  simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hLcase, ↓reduceIte]
                rw [htl, hcw, hnL] at hmEGL; rw [htl, hcw, hsR] at hmEGR
                rcases hmEGR with ⟨m, hm_eq, hsig_u3, hsr_u2_u3, _⟩
                have hsr_s1_u1 : SigRegionPreserved (sigBase + (5 - h)) (sigBase + (5 - h) + 1) s1 u1 :=
                  SigRegionPreserved.of_memEqOutside hmEGL.2.1 (fun r hr => by
                    simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl <;> omega)
                refine ⟨m, by simp only [mkRes, htl, hLcase, ↓reduceIte, hm_eq],
                  hsr_u3_t0.preserves_sigNodeAt (by omega) (by omega) hsig_u3,
                  ((((hsr_s_s1_0.mono (by omega)).trans hsr_s1_u1).trans
                    (hsr_u1_u2_0.mono (by omega))).trans hsr_u2_u3).trans (hsr_u3_t0.mono (by omega)),
                  hma_s_t⟩
              · -- tl / 2^h = 2 * base + 1 → saveL = some, saveR = none
                have hsL : mergeSaveL h base (some tl) (some d) = some (d ⟨5 - h, by omega⟩).val := by
                  simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, hRcase, ↓reduceIte]
                have hnR : mergeSaveR h base (some tl) (some d) = none := by
                  simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte,
                    show ¬ (tl / 2 ^ h = 2 * base) by omega, ↓reduceIte]
                rw [htl, hcw, hsL] at hmEGL; rw [htl, hcw, hnR] at hmEGR
                rcases hmEGL with ⟨m, hm_eq, hsig_u1, hsr_s1_u1, _⟩
                have hsr_u2_u3_0 : SigRegionPreserved 0 0 u2 u3 :=
                  SigRegionPreserved.of_memEqOutside hmEGR.2.1 (fun r hr => by
                    simp only [bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl <;> omega)
                have hsr_u1_t_0 : SigRegionPreserved 0 0 u1 t :=
                  (hsr_u1_u2_0.trans hsr_u2_u3_0).trans hsr_u3_t0
                refine ⟨m, by simp only [mkRes, htl, hRcase, show ¬ (2 * base + 1 = 2 * base) by omega,
                    ↓reduceIte, hm_eq],
                  hsr_u1_t_0.preserves_sigNodeAt (by omega) (by omega) hsig_u1,
                  ((hsr_s_s1_0.mono (by omega)).trans hsr_s1_u1).trans (hsr_u1_t_0.mono (by omega)),
                  hma_s_t⟩
            · simp only [hsub, ↓reduceIte]
              have hn0 : tl / 2 ^ h ≠ 2 * base := fun h0 => hsub ((div_pow_succ_eq_iff tl h base).mpr (Or.inl h0))
              have hn1 : tl / 2 ^ h ≠ 2 * base + 1 := fun h1 => hsub ((div_pow_succ_eq_iff tl h base).mpr (Or.inr h1))
              have hm_all := hboth_none
                (by simp only [mergeSaveL, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, htl, hcw, hn1, ↓reduceIte])
                (by simp only [mergeSaveR, bgs_j_eq, show 5 - h < 7 by omega, ↓reduceDIte, htl, hcw, hn0, ↓reduceIte])
              refine ⟨by simp only [mkRes, htl, hn0, hn1, ↓reduceIte],
                SigRegionPreserved.of_memEqOutside hm_all (fun r hr => by
                  simp only [bboMergeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega),
                hm_all⟩)).conseq (m₂ := mRest) (by dsimp only [mRest]; omega) ?_
      rintro t res cRest ⟨u3, gpR, c1, c2, ⟨cEGR, ⟨_, _, _, _, _, _, hcR_st, hcR_cy, hcR_bl, hcR_ca⟩, _, rfl⟩, _,
        ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, hsig, rfl⟩, _, rfl⟩ _
      refine ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, hsig,
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add, hcR_bl, Nat.zero_add],
        by simp only [ExecCost.add, hcR_ca, Nat.zero_add]⟩)).conseq (m₂ := bboMergeMaxSteps h) (by
    dsimp only [mRest, bboMergeMaxSteps]
    cases hL : (mergeSaveL h base targetLeaf cw) <;> cases hR : (mergeSaveR h base targetLeaf cw)
    · simp only [hL, Option.isNone_none, Option.isSome_none, ↓reduceIte, Bool.false_eq_true] at hkL_le ⊢
      omega
    · simp only [hL, Option.isNone_none, Option.isSome_none, Option.isNone_some, Option.isSome_some,
        ↓reduceIte, Bool.false_eq_true] at hkL_le ⊢
      omega
    · simp only [hL, Option.isNone_none, Option.isSome_none, Option.isNone_some, Option.isSome_some,
        ↓reduceIte, Bool.false_eq_true] at hkL_le ⊢
      omega
    · exfalso; exact hmer_excl ⟨by simp [hL], by simp [hR]⟩) ?_
  rintro t res cost ⟨u1, gpL, c1, cRest, ⟨cEGL, ⟨_, _, _, _, _, _, hcL_st, hcL_cy, hcL_bl, hcL_ca⟩, _, rfl⟩, _,
    ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, hsig, hR_st, hR_cy, hR_bl, hR_ca⟩, _, rfl⟩ _
  refine ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, by cases targetLeaf <;> exact hsig, ?_, ?_, ?_, ?_⟩
  · simp only [ExecCost.add, bboMergeMaxSteps]
    cases hL : (mergeSaveL h base targetLeaf cw) <;> cases hR : (mergeSaveR h base targetLeaf cw)
    · simp only [hL, Option.isNone_none, Option.isSome_none, ↓reduceIte, Bool.false_eq_true] at hkL_le hcL_st
      simp only [hR, Option.isNone_none, Option.isSome_none, ↓reduceIte, Bool.false_eq_true] at hR_st
      omega
    · simp only [hL, Option.isNone_none, Option.isSome_none, ↓reduceIte, Bool.false_eq_true] at hkL_le hcL_st
      simp only [hR, Option.isNone_some, Option.isSome_some, ↓reduceIte, Bool.false_eq_true] at hR_st
      omega
    · simp only [hL, Option.isNone_some, Option.isSome_some, ↓reduceIte, Bool.false_eq_true] at hkL_le hcL_st
      simp only [hR, Option.isNone_none, Option.isSome_none, ↓reduceIte, Bool.false_eq_true] at hR_st
      omega
    · exfalso; exact hmer_excl ⟨by simp [hL], by simp [hR]⟩
  · simp only [ExecCost.add, bboMergeMaxCycles]
    cases hL : (mergeSaveL h base targetLeaf cw) <;> cases hR : (mergeSaveR h base targetLeaf cw)
    · simp only [hL, Option.isNone_none, Option.isSome_none, ↓reduceIte, Bool.false_eq_true] at hkL_le hcL_cy
      simp only [hR, Option.isNone_none, Option.isSome_none, ↓reduceIte, Bool.false_eq_true] at hR_cy
      omega
    · simp only [hL, Option.isNone_none, Option.isSome_none, ↓reduceIte, Bool.false_eq_true] at hkL_le hcL_cy
      simp only [hR, Option.isNone_some, Option.isSome_some, ↓reduceIte, Bool.false_eq_true] at hR_cy
      omega
    · simp only [hL, Option.isNone_some, Option.isSome_some, ↓reduceIte, Bool.false_eq_true] at hkL_le hcL_cy
      simp only [hR, Option.isNone_none, Option.isSome_none, ↓reduceIte, Bool.false_eq_true] at hR_cy
      omega
    · exfalso; exact hmer_excl ⟨by simp [hL], by simp [hR]⟩
  · simp only [ExecCost.add, hcL_bl, hR_bl, bboMergeQueries]; omega
  · simp only [ExecCost.add, hcL_ca, hR_ca, bboMergeQueries]; omega

end ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerMerge
