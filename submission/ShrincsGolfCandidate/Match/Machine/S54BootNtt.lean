import ShrincsGolfCandidate.Match.Machine.NttRun
import ShrincsGolfCandidate.Match.Machine.TreeLeafField
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.KeygenTopOk
import ShrincsGolfCandidate.Match.Machine.LzKg
-- Modified 2026-12-16 (Yukon, packed data): the key generator's data segment is stored packed and unpacked in place by a 32-word stage before the boot code; base hashsmasher420 PR 979, itself from matejbester PR 974.

/-! # Barrett `Ntt.data` Boot Synthesizer (`S54BootNtt`)

Proves that the 199-word Barrett `Ntt.data` boot synthesizer generates `Ntt.data` (`109,400 B`)
byte-for-byte at `nttBase` (`0xfe4b30` for Keygen, `0xfb1340` for Sign) while preserving all
memory outside `[nttBase .. nttBase + 109400)`. Also proves `kg_boot_run` for `bootKgImage`.

Fully proved and kernel-typechecked.
-/

namespace ShrincsGolfCandidate.S2769.Machine.BootNtt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.RodInit (load_ne load_word load_bytes seed_lo seed_hi len_bytes dataSt)
open ShrincsGolfCandidate.S2769.Machine.TreeField (modulus high correction radix radixWords)
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)
open ShrincsGolfCandidate.S2769.Machine.Survive.Keygen (table_size)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-! ### 1. Generic Helpers & Constants -/

abbrev W := BitVec.ofNat 64

def NTT_RECIP : Nat := 0xf2b9d6480f2b9d64
def NTT_SUB1 : Nat := 14 * 2 ^ 56

theorem ntt_recip_mul_le : NTT_RECIP * modulus ≤ 2 ^ 192 := by decide
theorem ntt_recip_succ_mul_gt : 2 ^ 192 < (NTT_RECIP + 1) * modulus := by decide
theorem ntt_modulus_parts : modulus + correction = 135 * 2 ^ 121 := by decide
theorem ntt_high_parts : 135 * 2 ^ 121 = 2 ^ 128 + NTT_SUB1 * 2 ^ 64 := by decide
theorem ntt_corr_val : correction = 2 ^ 21 - 1 := by decide
theorem ntt_root1024_lt : Ntt.root1024 < 2 ^ 128 := by decide
theorem ntt_root1024_prod_lt : modulus * Ntt.root1024 < 2 ^ 256 := by decide
theorem ntt_radix_prod_lt : modulus * radix < 2 ^ 256 := by decide
theorem ntt_two_prod_lt : modulus * 2 < 2 ^ 256 := by decide
theorem ntt_mod_gt_128 : 2 ^ 128 < modulus := by decide
theorem ntt_mod_lt_2_129 : modulus < 2 * 2 ^ 128 := by decide
theorem ntt_4mod_lt_131 : 4 * modulus < 2 ^ 131 := by decide
theorem ntt_mod_pos : 0 < modulus := by decide
theorem ntt_radix_val : radix = 2 ^ 43 := by decide
theorem ntt_high_val : high = 135 * 2 ^ 35 := by decide

theorem bv_add_inj_nat {b : Word} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hne : x ≠ y) :
    b + W x ≠ b + W y := by
  intro h
  have hxy : W x = W y := add_left_cancel h
  have hn := congrArg BitVec.toNat hxy
  rw [bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy] at hn
  exact hne hn

theorem slt_zero_iff_ge63 (x : Word) : x.slt 0#64 = decide (2 ^ 63 ≤ x.toNat) := by
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide]

theorem sltu_carry_eq (u v : Word) :
    (if (u + v).ult v then 1#64 else 0#64).toNat = (u.toNat + v.toNat) / 2 ^ 64 := by
  rw [bv_ult_eq, BitVec.toNat_add]
  by_cases h : u.toNat + v.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h, decide_eq_false (by omega), if_neg (by decide), Nat.div_eq_of_lt h]
    rfl
  · have hlt := u.isLt
    have hvt := v.isLt
    have hsub_lt : u.toNat + v.toNat - 2 ^ 64 < 2 ^ 64 := by omega
    have h1 : u.toNat + v.toNat = (u.toNat + v.toNat - 2 ^ 64) + 2 ^ 64 := by omega
    have hmod : (u.toNat + v.toNat) % 2 ^ 64 = u.toNat + v.toNat - 2 ^ 64 := by
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    have hdiv : (u.toNat + v.toNat) / 2 ^ 64 = 1 := by
      rw [Nat.div_eq_sub_div (by omega) (by omega), Nat.div_eq_of_lt (by omega)]
    rw [hmod, decide_eq_true (by omega), if_pos rfl, hdiv]
    rfl

theorem add_sltu_eq (u v : Word) :
    (u + v).toNat + 2 ^ 64 * (if (u + v).ult v then 1#64 else 0#64).toNat = u.toNat + v.toNat := by
  rw [sltu_carry_eq, BitVec.toNat_add]
  exact Nat.mod_add_div (u.toNat + v.toNat) (2 ^ 64)

theorem sltu_borrow_eq (u v : Word) :
    (if u.ult v then 1#64 else 0#64).toNat = (if u.toNat < v.toNat then 1 else 0) := by
  rw [bv_ult_eq]
  by_cases h : u.toNat < v.toNat <;> simp [h]

theorem mul_wide_toNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (W x * W y).toNat + 2 ^ 64 * (rv64_mulhu (W x) (W y)).toNat = x * y := by
  rw [BitVec.toNat_mul, rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy]
  exact Nat.mod_add_div (x * y) (2 ^ 64)

theorem neg_bit_and {b : Nat} (hb : b ≤ 1) (x : Word) :
    (0#64 - W b) &&& x = W (b * x.toNat) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · simp [W]
  · rw [show (0#64 - W 1) = BitVec.allOnes 64 from rfl, BitVec.allOnes_and, Nat.one_mul]
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt x.isLt]

theorem bv_sub_toInt (u v : Word) :
    ((u - v).toNat : Int) = (u.toNat : Int) - v.toNat +
      (if u.toNat < v.toNat then (2 ^ 64 : Int) else 0) := by
  rw [BitVec.toNat_sub]
  have hu := u.isLt
  have hv := v.isLt
  split_ifs with hlt
  · have : 2 ^ 64 - v.toNat + u.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]; omega
  · have : 2 ^ 64 - v.toNat + u.toNat = (u.toNat - v.toNat) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

theorem Steps.of_jal_reg {im : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch im s = some (.base (.JAL rd off))) :
    Steps im s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_jalr_reg {im : Image} {s : MachineState} {rs1 : Reg}
    (hf : fetch im s = some (.base (.JALR .x0 rs1 0#12))) :
    Steps im s 1 1 (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs1 0#12)) =
      some (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem even_and_not_one {a : Word} (ha : a.toNat % 2 = 0) : a &&& ~~~1#64 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hi]
  by_cases e : i = 0
  · subst e
    have hz : a.getLsbD 0 = false := Nat.mod_two_eq_zero_iff_testBit_zero.mp ha
    change (a.getLsbD 0 && (true && !(1#64).getLsbD 0)) = a.getLsbD 0
    simp only [hz, Bool.false_and]
  · have ho : (1#64).getLsbD i = false := by
      change Nat.testBit 1 i = false
      cases hbit : Nat.testBit 1 i
      · rfl
      · exact (e (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit)).elim
    simp only [ho, Bool.not_false, Bool.and_true]

theorem base_add_4k_even {base : Word} (h4 : base.toNat % 4 = 0) (k : Nat) (hk : 4 * k < 2 ^ 64) :
    (base + W (4 * k)).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hk]
  have : (base.toNat + 4 * k) % 2 ^ 64 % 2 = (base.toNat + 4 * k) % 2 := by
    have hd : (2 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 63, by decide⟩
    exact Nat.mod_mod_of_dvd _ hd
  rw [this]; omega

private theorem reg_not_mem_of_subset {xs ys : List Reg} (hsub : ∀ r ∈ xs, r ∈ ys)
    {r : Reg} (h : r ∉ ys) : r ∉ xs := fun hx => h (hsub r hx)

private theorem reg_mem_of_subset {xs ys : List Reg} (hsub : ∀ r ∈ xs, r ∈ ys)
    {r : Reg} (h : r ∈ xs) : r ∈ ys := hsub r h

/-! ### 2. NTT Synthesizer Machine Code & Symbolic Blocks -/

def nttInitACode : List (BitVec 32) := [
  0x00796437#32, 0xceb40413#32, 0x00d41413#32, 0x48140413#32, 0x00f41413#32, 0x95d40413#32, 0x00d41413#32, 0xd6440413#32,
  0x002004b7#32, 0xfff48493#32, 0x08700913#32, 0x00e00993#32, 0x03899993#32, 0x00100a93#32, 0x02ba9a93#32, 0xfffa8a13#32
]

def li32S6Code : Nat → List (BitVec 32)
  | 0xfe4b30 => [
  0x00fe5b37#32, 0xb30b0b13#32
]
  | 0xfb1340 => [
  0x00fb1b37#32, 0x340b0b13#32
]
  | _ => [0x00000013#32, 0x00000013#32]

def nttBodyCode : List (BitVec 32) := [
  0x014b3023#32, 0x1e5742b7#32, 0xac928293#32, 0x01029293#32, 0x1e528293#32, 0x00c29293#32, 0x73a28293#32, 0x005b3423#32,
  0x02391293#32, 0x005b3823#32, 0x009b3c23#32, 0x409a8333#32, 0x00631313#32, 0x026b3023#32, 0x006a1313#32, 0x026b3423#32,
  0x00629293#32, 0xfc028293#32, 0x025b3823#32, 0x038b0b13#32, 0x00200b93#32, 0x00000c13#32, 0x27300c93#32, 0x05000d6f#32,
  0x0512fbb7#32, 0x7a5b8b93#32, 0x00db9b93#32, 0x54fb8b93#32, 0x00cb9b93#32, 0xda7b8b93#32, 0x00cb9b93#32, 0xdc7b8b93#32,
  0x0010ec37#32, 0x3d5c0c13#32, 0x00cc1c13#32, 0xa3bc0c13#32, 0x010c1c13#32, 0xcadc0c13#32, 0x00fc1c13#32, 0x22cc0c13#32,
  0x20000c93#32, 0x00800d6f#32, 0x22c0006f#32, 0x00100793#32, 0x00000813#32, 0x00000893#32, 0x00078e13#32, 0x00080e93#32,
  0x00088f13#32, 0x00000d93#32, 0x014e72b3#32, 0x005b3023#32, 0x02be5293#32, 0x015e9313#32, 0x0062e2b3#32, 0x0142f2b3#32,
  0x005b3423#32, 0x016ed293#32, 0x02af1313#32, 0x0062e2b3#32, 0x005b3823#32, 0x00000513#32, 0x000e0593#32, 0x000e8613#32,
  0x000f0693#32, 0x120000ef#32, 0x004d9293#32, 0x405b02b3#32, 0x04a2b423#32, 0x018b0b13#32, 0x001d8d93#32, 0x00300293#32,
  0x025d8663#32, 0x000e0513#32, 0x000e8593#32, 0x000f0613#32, 0x000a8693#32, 0x00000713#32, 0x04c000ef#32, 0x00050e13#32,
  0x00058e93#32, 0x00060f13#32, 0xf81ff06f#32, 0x018b0b13#32, 0xfffc8c93#32, 0x020c8663#32, 0x00078513#32, 0x00080593#32,
  0x00088613#32, 0x000b8693#32, 0x000c0713#32, 0x018000ef#32, 0x00050793#32, 0x00058813#32, 0x00060893#32, 0xf3dff06f#32,
  0x000d0067#32, 0x00008193#32, 0x02d50233#32, 0x02d532b3#32, 0x02e50333#32, 0x02e533b3#32, 0x02d58fb3#32, 0x006282b3#32,
  0x0062b333#32, 0x01f282b3#32, 0x01f2bfb3#32, 0x01f30333#32, 0x02d5bfb3#32, 0x01f30333#32, 0x01f33533#32, 0x00730333#32,
  0x007333b3#32, 0x00750533#32, 0x02e583b3#32, 0x00730333#32, 0x007333b3#32, 0x00750533#32, 0x40c00fb3#32, 0x00dff3b3#32,
  0x00730333#32, 0x007333b3#32, 0x00750533#32, 0x02e5b3b3#32, 0x00750533#32, 0x00efffb3#32, 0x01f50633#32, 0x00028513#32,
  0x00030593#32, 0x00000693#32, 0x01c000ef#32, 0x00020513#32, 0x014000ef#32, 0x00058513#32, 0x00060593#32, 0x00068613#32,
  0x00018067#32, 0x028632b3#32, 0x40d00333#32, 0x00837333#32, 0x006282b3#32, 0x02928333#32, 0x0292b3b3#32, 0x00650533#32,
  0x00653333#32, 0x007585b3#32, 0x0075b3b3#32, 0x006585b3#32, 0x0065b333#32, 0x00760633#32, 0x00660633#32, 0x03228333#32,
  0x0322b3b3#32, 0x03931f93#32, 0x00735313#32, 0x03939393#32, 0x00736333#32, 0x01f5b3b3#32, 0x41f585b3#32, 0x40660633#32,
  0x40760633#32, 0x00950333#32, 0x009333b3#32, 0x00758fb3#32, 0x007fb733#32, 0x00e606b3#32, 0x013fb3b3#32, 0x413f8fb3#32,
  0xfff68693#32, 0x407686b3#32, 0x0006cc63#32, 0x00030513#32, 0x000f8593#32, 0x00068613#32, 0x00128293#32, 0xfc9ff06f#32,
  0x00060693#32, 0x00058613#32, 0x00050593#32, 0x00028513#32, 0x00008067#32
]

def nttSynthCode (nttBase : Nat) : List (BitVec 32) :=
  nttInitACode ++ li32S6Code nttBase ++ nttBodyCode

def kgCleanupCode : List (BitVec 32) := [
  0x00000093#32, 0x00000193#32, 0x00000213#32, 0x00000293#32, 0x00000313#32, 0x00000393#32, 0x00000413#32, 0x00000493#32,
  0x00000513#32, 0x00000593#32, 0x00000613#32, 0x00000693#32, 0x00000713#32, 0x00000793#32, 0x00000813#32, 0x00000893#32,
  0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32,
  0x00000d13#32, 0x00000d93#32, 0x00000e13#32, 0x00000e93#32, 0x00000f13#32, 0x00000f93#32, 0x00fe5137#32, 0xb3010113#32,
  0xd09fd06f#32
]

def kgBootCode : List (BitVec 32) := nttSynthCode 0xfe4b30 ++ kgCleanupCode

theorem nttSynthCode_length (nttBase : Nat) (h : nttBase = 0xfe4b30 ∨ nttBase = 0xfb1340) :
    (nttSynthCode nttBase).length = 199 := by
  rcases h with rfl | rfl <;> rfl

theorem kgBootCode_length : kgBootCode.length = 232 := rfl

abbrev nttInitBCode : List (BitVec 32) := nttBodyCode.take 23
abbrev nttInitCCode : List (BitVec 32) := (nttBodyCode.drop 24).take 17
abbrev nttTableInitCode : List (BitVec 32) := (nttBodyCode.drop 43).take 3
abbrev nttRowHeadCode : List (BitVec 32) := (nttBodyCode.drop 46).take 4
abbrev nttPassPreCode : List (BitVec 32) := (nttBodyCode.drop 50).take 15
abbrev nttPassMidCode : List (BitVec 32) := (nttBodyCode.drop 66).take 7
abbrev nttPassMulCode : List (BitVec 32) := (nttBodyCode.drop 73).take 5
abbrev nttPassPostCode : List (BitVec 32) := (nttBodyCode.drop 79).take 4
abbrev nttNextWHeadCode : List (BitVec 32) := (nttBodyCode.drop 83).take 3
abbrev nttNextWMulCode : List (BitVec 32) := (nttBodyCode.drop 86).take 5
abbrev nttNextWPostCode : List (BitVec 32) := (nttBodyCode.drop 92).take 4
abbrev mulmodPre1Code : List (BitVec 32) := (nttBodyCode.drop 97).take 6
abbrev mulmodPre2Code : List (BitVec 32) := (nttBodyCode.drop 103).take 5
abbrev mulmodPre3Code : List (BitVec 32) := (nttBodyCode.drop 108).take 6
abbrev mulmodPre4Code : List (BitVec 32) := (nttBodyCode.drop 114).take 4
abbrev mulmodPre5Code : List (BitVec 32) := (nttBodyCode.drop 118).take 5
abbrev mulmodPre6Code : List (BitVec 32) := (nttBodyCode.drop 123).take 7
abbrev mulmodMidCode : List (BitVec 32) := (nttBodyCode.drop 131).take 1
abbrev mulmodPostCode : List (BitVec 32) := (nttBodyCode.drop 133).take 3
abbrev bdPre1aCode : List (BitVec 32) := (nttBodyCode.drop 137).take 4
abbrev bdPre1bCode : List (BitVec 32) := (nttBodyCode.drop 141).take 4
abbrev bdPre2Code : List (BitVec 32) := (nttBodyCode.drop 145).take 6
abbrev bdPre3Code : List (BitVec 32) := (nttBodyCode.drop 151).take 6
abbrev bdPre4Code : List (BitVec 32) := (nttBodyCode.drop 157).take 4
abbrev bdLoopCondCode : List (BitVec 32) := (nttBodyCode.drop 161).take 10
abbrev bdLoopStepCode : List (BitVec 32) := (nttBodyCode.drop 171).take 5
abbrev bdRetPreCode : List (BitVec 32) := (nttBodyCode.drop 176).take 4

shrincs_block nttInitABlock := symRun {} nttInitACode 0x1000#64 16
shrincs_block li32S6KgBlock := symRun {} (li32S6Code 0xfe4b30) 0x1000#64 2
shrincs_block li32S6SgBlock := symRun {} (li32S6Code 0xfb1340) 0x1000#64 2
shrincs_block nttInitBBlock := symRun {} nttInitBCode 0x1000#64 23
shrincs_block nttInitCBlock := symRun {} nttInitCCode 0x1000#64 17
shrincs_block nttTableInitBlock := symRun {} nttTableInitCode 0x1000#64 3
shrincs_block nttRowHeadBlock := symRun {} nttRowHeadCode 0x1000#64 4
shrincs_block nttPassPreBlock := symRun {} nttPassPreCode 0x1000#64 15
shrincs_block nttPassMidBlock := symRun {} nttPassMidCode 0x1000#64 7
shrincs_block nttPassMulBlock := symRun {} nttPassMulCode 0x1000#64 5
shrincs_block nttPassPostBlock := symRun {} nttPassPostCode 0x1000#64 4
shrincs_block nttNextWHeadBlock := symRun {} nttNextWHeadCode 0x1000#64 3
shrincs_block nttNextWMulBlock := symRun {} nttNextWMulCode 0x1000#64 5
shrincs_block nttNextWPostBlock := symRun {} nttNextWPostCode 0x1000#64 4
shrincs_block mulmodPre1Block := symRun {} mulmodPre1Code 0x1000#64 6
shrincs_block mulmodPre2Block := symRun {} mulmodPre2Code 0x1000#64 5
shrincs_block mulmodPre3Block := symRun {} mulmodPre3Code 0x1000#64 6
shrincs_block mulmodPre4Block := symRun {} mulmodPre4Code 0x1000#64 4
shrincs_block mulmodPre5Block := symRun {} mulmodPre5Code 0x1000#64 5
shrincs_block mulmodPre6Block := symRun {} mulmodPre6Code 0x1000#64 7
shrincs_block mulmodMidBlock := symRun {} mulmodMidCode 0x1000#64 1
shrincs_block mulmodPostBlock := symRun {} mulmodPostCode 0x1000#64 3
shrincs_block bdPre1aBlock := symRun {} bdPre1aCode 0x1000#64 4
shrincs_block bdPre1bBlock := symRun {} bdPre1bCode 0x1000#64 4
shrincs_block bdPre2Block := symRun {} bdPre2Code 0x1000#64 6
shrincs_block bdPre3Block := symRun {} bdPre3Code 0x1000#64 6
shrincs_block bdPre4Block := symRun {} bdPre4Code 0x1000#64 4
shrincs_block bdLoopCondBlock := symRun {} bdLoopCondCode 0x1000#64 10
shrincs_block bdLoopStepBlock := symRun {} bdLoopStepCode 0x1000#64 5
shrincs_block bdRetPreBlock := symRun {} bdRetPreCode 0x1000#64 4
shrincs_block kgCleanupBlock := symRun {} kgCleanupCode 0x3654#64 33

/-! ### 3. `Ntt.data` Word-Level Bridge -/

private def myWordBytes (w : Nat) : List Byte :=
  (List.range 8).map fun i => BitVec.ofNat 8 (w / 2 ^ (8 * i))

private theorem myWordBytes_length (w : Nat) : (myWordBytes w).length = 8 := by
  simp [myWordBytes]

private theorem myWordBytes_read (n : Nat) :
    bytesToWordLE (myWordBytes n) = W n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : i / 8 < 8 := by omega
  have h := congrArg (fun w : Byte => w.getLsbD (i % 8))
    (extractByte_bytesToWordLE (myWordBytes n) (i / 8) hj)
  rw [extractByte_getLsbD, decide_eq_true (by omega), Bool.true_and,
    show i / 8 * 8 + i % 8 = i by omega] at h
  rw [h, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  rw [myWordBytes, List.getElem?_eq_getElem (by simpa using hj), Option.getD_some,
    List.getElem_map, List.getElem_range, BitVec.getLsbD_ofNat, decide_eq_true (by omega),
    Bool.true_and, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  congr 1
  omega

private theorem my_flatMap_length {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ a, (f a).length = k) (xs : List α) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [hf, ih, Nat.succ_mul, Nat.add_comm]

private theorem my_word_slice (ws : List Nat) (j : Nat) (hj : j < ws.length) :
    ((ws.flatMap myWordBytes).drop (8 * j)).take 8 = myWordBytes ws[j] := by
  have len : ((ws.take j).flatMap myWordBytes).length = 8 * j := by
    rw [my_flatMap_length _ 8 myWordBytes_length, List.length_take, Nat.min_eq_left hj.le, Nat.mul_comm]
  conv_lhs => rw [← List.take_append_drop j ws, List.drop_eq_getElem_cons hj]
  rw [List.flatMap_append, List.flatMap_cons, ← len, List.drop_append_length,
    ← myWordBytes_length ws[j], List.take_append_length]

theorem matrixWords_length (weight : Nat) : (Ntt.matrixWords weight).length = 12 := rfl
private theorem headerWords_len : Ntt.headerWords.length = 7 := rfl

theorem dataAt_ntt_of_sections {ro : Nat} {s : MachineState}
    (hhdr : ∀ i (hi : i < 7), s.getMem (W (ro + 8 * i)) = W (Ntt.headerWords[i]' (by rw [headerWords_len]; exact hi)))
    (htw : ∀ i < 627, ∀ j (hj : j < 12),
      s.getMem (W (ro + 56 + 96 * i + 8 * j)) =
        W ((Ntt.matrixWords (2 ^ i % modulus))[j]' (by rw [matrixWords_length]; exact hj)))
    (htd : ∀ i < 512, ∀ j (hj : j < 12),
      s.getMem (W (ro + Ntt.twiddleOffset + 96 * i + 8 * j)) =
        W ((Ntt.matrixWords (Ntt.root1024 ^ i % modulus))[j]' (by rw [matrixWords_length]; exact hj))) :
    DataAt Ntt.data ro s := by
  intro k hk
  rw [Ntt.data_length] at hk
  by_cases h0 : k < 7
  · rw [hhdr k h0, Ntt.header_read k h0]; rfl
  · by_cases h1 : 8 * k < 56 + 627 * 96
    · have hk_ge : 7 ≤ k := Nat.le_of_not_lt h0
      let i := (k - 7) / 12
      let j := (k - 7) % 12
      have hi : i < 627 := by omega
      have hj : j < 12 := Nat.mod_lt _ (by decide)
      have hrow : (Ntt.data.drop (56 + 96 * i)).take 96 =
          (Ntt.matrixWords (2 ^ i % modulus)).flatMap myWordBytes :=
        Ntt.twist_data_row i hi
      have hslice : (Ntt.data.drop (8 * k)).take 8 =
          (((Ntt.data.drop (56 + 96 * i)).take 96).drop (8 * j)).take 8 := by
        rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega : 8 ≤ 96 - 8 * j),
          show 56 + 96 * i + 8 * j = 8 * k by omega]
      rw [hslice, hrow, my_word_slice _ j (by rw [matrixWords_length]; exact hj), myWordBytes_read,
        show ro + 8 * k = ro + 56 + 96 * i + 8 * j by omega]
      exact htw i hi j hj
    · let k' := k - (7 + 627 * 12)
      let i := k' / 12
      let j := k' % 12
      have hi : i < 512 := by omega
      have hj : j < 12 := Nat.mod_lt _ (by decide)
      have htw_off : Ntt.twiddleOffset = 56 + 96 * 627 := rfl
      have hrow : (Ntt.data.drop (Ntt.twiddleOffset + 96 * i)).take 96 =
          (Ntt.matrixWords (Ntt.root1024 ^ i % modulus)).flatMap myWordBytes :=
        Ntt.twiddle_data_row i hi
      have hslice : (Ntt.data.drop (8 * k)).take 8 =
          (((Ntt.data.drop (Ntt.twiddleOffset + 96 * i)).take 96).drop (8 * j)).take 8 := by
        rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega : 8 ≤ 96 - 8 * j),
          show Ntt.twiddleOffset + 96 * i + 8 * j = 8 * k by omega]
      rw [hslice, hrow, my_word_slice _ j (by rw [matrixWords_length]; exact hj), myWordBytes_read,
        show ro + 8 * k = ro + Ntt.twiddleOffset + 96 * i + 8 * j by omega]
      exact htd i hi j hj

/-! ### 4. Barrett Division-Remainder (`barrett_divmod`) -/

def SynthConsts (s : MachineState) : Prop :=
  s.getReg .x8 = W NTT_RECIP ∧
  s.getReg .x9 = W correction ∧
  s.getReg .x18 = 135#64 ∧
  s.getReg .x19 = W NTT_SUB1 ∧
  s.getReg .x20 = W (radix - 1) ∧
  s.getReg .x21 = W radix

theorem barrett_divmod_math (r0 r1 r2 r3 : Nat)
    (hr0 : r0 < 2 ^ 64) (hr1 : r1 < 2 ^ 64) (hr2 : r2 < 2 ^ 64) (hr3 : r3 ≤ 1)
    (hR : r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 + 2 ^ 192 * r3 < modulus * 2 ^ 64) :
    let R := r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 + 2 ^ 192 * r3
    let q := (r2 * NTT_RECIP) / 2 ^ 64 + r3 * NTT_RECIP
    q * modulus ≤ R ∧ R - q * modulus < 4 * modulus ∧ q < 2 ^ 64 := by
  intro R q
  let hi := r2 + 2 ^ 64 * r3
  have hq_eq : q = (hi * NTT_RECIP) / 2 ^ 64 := by
    dsimp only [q, hi]
    rw [Nat.add_mul, show 2 ^ 64 * r3 * NTT_RECIP = (r3 * NTT_RECIP) * 2 ^ 64 by ring,
      Nat.add_mul_div_right _ _ (by positivity)]
  have hhi_bound : hi * 2 ^ 128 ≤ R ∧ R < (hi + 1) * 2 ^ 128 := by
    dsimp only [R, hi]
    constructor <;> nlinarith
  have hlo : q * modulus ≤ R := by
    rw [hq_eq]
    have h1 : (hi * NTT_RECIP) / 2 ^ 64 * modulus ≤ (hi * NTT_RECIP * modulus) / 2 ^ 64 := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      calc (hi * NTT_RECIP) / 2 ^ 64 * modulus * 2 ^ 64
          = (hi * NTT_RECIP) / 2 ^ 64 * 2 ^ 64 * modulus := by ring
        _ ≤ hi * NTT_RECIP * modulus := Nat.mul_le_mul_right modulus (Nat.div_mul_le_self _ _)
    have h2 : hi * NTT_RECIP * modulus ≤ hi * 2 ^ 192 := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left hi ntt_recip_mul_le
    have h3 : (hi * 2 ^ 192) / 2 ^ 64 = hi * 2 ^ 128 := by
      rw [show (2 : Nat) ^ 192 = 2 ^ 128 * 2 ^ 64 by decide, ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (by positivity)]
    exact le_trans h1 (le_trans (Nat.div_le_div_right h2) (le_of_eq_of_le h3 hhi_bound.1))
  have hq64 : q < 2 ^ 64 := by
    by_contra! hge
    have : modulus * 2 ^ 64 ≤ q * modulus := by
      rw [Nat.mul_comm modulus]
      exact Nat.mul_le_mul_right modulus hge
    exact absurd (le_trans this hlo) (not_le_of_gt hR)
  have hhi_lt : hi < 2 * 2 ^ 64 := by
    have : hi * 2 ^ 128 < 2 * 2 ^ 64 * 2 ^ 128 := by
      have hm := ntt_mod_lt_2_129
      calc hi * 2 ^ 128 ≤ R := hhi_bound.1
        _ < modulus * 2 ^ 64 := hR
        _ < (2 * 2 ^ 128) * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hm (by decide)
        _ = 2 * 2 ^ 64 * 2 ^ 128 := by ring
    exact (Nat.mul_lt_mul_right (by decide : 0 < 2 ^ 128)).mp this
  have hhi_upper : R - q * modulus < 4 * modulus := by
    have h2192 : (2 : Nat) ^ 192 < (NTT_RECIP + 1) * modulus := ntt_recip_succ_mul_gt
    have hq_div : hi * NTT_RECIP < (q + 1) * 2 ^ 64 := by
      rw [hq_eq, Nat.mul_comm (hi * NTT_RECIP / 2 ^ 64 + 1)]
      exact Nat.lt_mul_div_succ _ (by decide : 0 < 2 ^ 64)
    have hq_mul : hi * NTT_RECIP * modulus < (q + 1) * 2 ^ 64 * modulus :=
      Nat.mul_lt_mul_of_pos_right hq_div ntt_mod_pos
    have hr64 : R * 2 ^ 64 < (hi + 1) * 2 ^ 192 := by
      have : (hi + 1) * 2 ^ 128 * 2 ^ 64 = (hi + 1) * 2 ^ 192 := by
        rw [Nat.mul_assoc]; congr 1
      rw [← this]
      exact Nat.mul_lt_mul_of_pos_right hhi_bound.2 (by decide)
    have h_mod192 : hi * 2 ^ 192 ≤ hi * NTT_RECIP * modulus + hi * modulus := by
      have hle : (2 : Nat) ^ 192 ≤ (NTT_RECIP + 1) * modulus := Nat.le_of_lt h2192
      calc hi * 2 ^ 192 ≤ hi * ((NTT_RECIP + 1) * modulus) := Nat.mul_le_mul_left hi hle
        _ = hi * NTT_RECIP * modulus + hi * modulus := by ring
    have h2192_mod : (2 : Nat) ^ 192 < 2 ^ 64 * modulus := by
      have := ntt_mod_gt_128
      calc (2 : Nat) ^ 192 = 2 ^ 64 * 2 ^ 128 := by decide
        _ < 2 ^ 64 * modulus := Nat.mul_lt_mul_of_pos_left this (by decide)
    have h_hi_mod : hi * modulus < 2 * 2 ^ 64 * modulus :=
      Nat.mul_lt_mul_of_pos_right hhi_lt ntt_mod_pos
    have h_tot : R * 2 ^ 64 < q * modulus * 2 ^ 64 + 4 * modulus * 2 ^ 64 := by
      have h1 : (hi + 1) * 2 ^ 192 = hi * 2 ^ 192 + 2 ^ 192 := by ring
      have h2 : (q + 1) * 2 ^ 64 * modulus = q * modulus * 2 ^ 64 + 2 ^ 64 * modulus := by ring
      have h3 : 2 * 2 ^ 64 * modulus = 2 * (modulus * 2 ^ 64) := by ring
      have h4 : 2 ^ 64 * modulus = modulus * 2 ^ 64 := by ring
      linarith [hr64, h_mod192, hq_mul, h_hi_mod, h2192_mod]
    have hqm : q * modulus * 2 ^ 64 ≤ R * 2 ^ 64 := Nat.mul_le_mul_right _ hlo
    have h_sum : (R - q * modulus) * 2 ^ 64 < 4 * modulus * 2 ^ 64 := by
      rw [Nat.sub_mul]
      omega
    exact (Nat.mul_lt_mul_right (by decide : 0 < 2 ^ 64)).mp h_sum
  exact ⟨hlo, hhi_upper, hq64⟩

private theorem bdPre_math_core (r0 r1 r2 r3 q R rem corr : Nat)
    (qc0 qc1 s0 c0 s1a c1a s1 c1b s2 p0 p1 sub1 sub2 b rem1 rem2 : Word)
    (hR : R = r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 + 2 ^ 192 * r3)
    (hrem_def : rem + q * (135 * 2 ^ 121) = R + q * corr)
    (hrem_lt : rem < 2 ^ 192)
    (hqc : qc0.toNat + 2 ^ 64 * qc1.toNat = q * corr)
    (hs0 : s0.toNat + 2 ^ 64 * c0.toNat = r0 + qc0.toNat)
    (hs1a : s1a.toNat + 2 ^ 64 * c1a.toNat = r1 + qc1.toNat)
    (hs1 : s1.toNat + 2 ^ 64 * c1b.toNat = s1a.toNat + c0.toNat)
    (hk2a : s2.toNat + 2 ^ 64 * ((r2 + c1a.toNat + c1b.toNat) / 2 ^ 64) = r2 + c1a.toNat + c1b.toNat)
    (hsub_id : 2 ^ 64 * sub1.toNat + 2 ^ 128 * sub2.toNat + 2 ^ 192 * (p1.toNat / 128) = (q * 135) * 2 ^ 121)
    (hb_eq : b = if s1.ult sub1 then 1#64 else 0#64)
    (hrem1_def : rem1 = s1 - sub1)
    (hrem2_def : rem2 = s2 - sub2 - b) :
    s0.toNat + 2 ^ 64 * rem1.toNat + 2 ^ 128 * rem2.toNat = rem := by
  let k2a := (r2 + c1a.toNat + c1b.toNat) / 2 ^ 64
  have hrem1_int : (rem1.toNat : Int) = (s1.toNat : Int) - sub1.toNat + 2 ^ 64 * b.toNat := by
    rw [hrem1_def, hb_eq, sltu_borrow_eq s1 sub1, bv_sub_toInt]
    by_cases h : s1.toNat < sub1.toNat <;> simp only [h, ↓reduceIte, Nat.cast_one, Nat.cast_zero] <;> ring
  let kb1 := if s2.toNat < sub2.toNat then (1 : Int) else 0
  let kb2 := if (s2 - sub2).toNat < b.toNat then (1 : Int) else 0
  have hrem2_int : (rem2.toNat : Int) = (s2.toNat : Int) - sub2.toNat - b.toNat + 2 ^ 64 * (kb1 + kb2) := by
    have hA := bv_sub_toInt (s2 - sub2) b
    have hB := bv_sub_toInt s2 sub2
    dsimp only [kb1, kb2]
    rw [hrem2_def]
    by_cases h1 : s2.toNat < sub2.toNat <;> by_cases h2 : (s2 - sub2).toNat < b.toNat <;>
      simp only [h1, h2, ↓reduceIte] at hA hB ⊢ <;> linarith
  have hrem_int : (rem : Int) = (R : Int) + (q * corr : Nat) - ((q * 135 : Nat) : Int) * 2 ^ 121 := by
    have h1 : (rem : Int) + ((q * 135 : Nat) : Int) * 2 ^ 121 = (R : Int) + (q * corr : Nat) := by
      have h := congrArg (fun n : Nat => (n : Int)) hrem_def
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_ofNat, ← mul_assoc] at h
      exact h
    exact eq_sub_of_add_eq h1
  have hK_lin : (s0.toNat : Int) + 2 ^ 64 * rem1.toNat + 2 ^ 128 * rem2.toNat =
      (rem : Int) + 2 ^ 192 * ((kb1 + kb2) - k2a - r3 + ((p1.toNat / 128 : Nat) : Int)) := by
    have hR_def : (R : Int) = (r0 : Int) + 2 ^ 64 * r1 + 2 ^ 128 * r2 + 2 ^ 192 * r3 := by
      have h := congrArg (fun n : Nat => (n : Int)) hR
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
      exact h
    have hs0' : (s0.toNat : Int) + 2 ^ 64 * c0.toNat = r0 + qc0.toNat := by exact_mod_cast hs0
    have hs1a' : (s1a.toNat : Int) + 2 ^ 64 * c1a.toNat = r1 + qc1.toNat := by exact_mod_cast hs1a
    have hs1' : (s1.toNat : Int) + 2 ^ 64 * c1b.toNat = s1a.toNat + c0.toNat := by exact_mod_cast hs1
    have hs2' : (s2.toNat : Int) + 2 ^ 64 * k2a = r2 + c1a.toNat + c1b.toNat := by exact_mod_cast hk2a
    have hqc' : (qc0.toNat : Int) + 2 ^ 64 * qc1.toNat = (q * corr : Nat) := by exact_mod_cast hqc
    have hsub' : (2 ^ 64 : Int) * sub1.toNat + 2 ^ 128 * sub2.toNat + 2 ^ 192 * ((p1.toNat / 128 : Nat) : Int) =
        ((q * 135 : Nat) : Int) * 2 ^ 121 := by exact_mod_cast hsub_id
    have hs0_r : (s0.toNat : Int) = (r0 : Int) + qc0.toNat - 2 ^ 64 * c0.toNat :=
      eq_sub_of_add_eq hs0'
    have hs1_r : (s1.toNat : Int) = (s1a.toNat : Int) + c0.toNat - 2 ^ 64 * c1b.toNat :=
      eq_sub_of_add_eq hs1'
    have hs1a_r : (s1a.toNat : Int) = (r1 : Int) + qc1.toNat - 2 ^ 64 * c1a.toNat :=
      eq_sub_of_add_eq hs1a'
    have hs2_r : (s2.toNat : Int) = (r2 : Int) + c1a.toNat + c1b.toNat - 2 ^ 64 * k2a :=
      eq_sub_of_add_eq hs2'
    rw [hrem1_int, hrem2_int, hs0_r, hs1_r, hs1a_r, hs2_r, hrem_int, hR_def, ← hqc', ← hsub']
    ring
  have hlhs_lt : (s0.toNat : Int) + 2 ^ 64 * rem1.toNat + 2 ^ 128 * rem2.toNat < 2 ^ 192 := by
    have h0 : (s0.toNat : Int) ≤ 2 ^ 64 - 1 := by have := s0.isLt; omega
    have h1 : (rem1.toNat : Int) ≤ 2 ^ 64 - 1 := by have := rem1.isLt; omega
    have h2 : (rem2.toNat : Int) ≤ 2 ^ 64 - 1 := by have := rem2.isLt; omega
    have hm1 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 2 ^ 64)
    have hm2 := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 2 ^ 128)
    have h192 : (2 ^ 64 - 1 : Int) + 2 ^ 64 * (2 ^ 64 - 1) + 2 ^ 128 * (2 ^ 64 - 1) < 2 ^ 192 := by decide
    linarith
  have hlhs_ge : (0 : Int) ≤ s0.toNat + 2 ^ 64 * rem1.toNat + 2 ^ 128 * rem2.toNat := by positivity
  have hrem_int_lt : (rem : Int) < 2 ^ 192 := by exact_mod_cast hrem_lt
  have hrem_int_ge : (0 : Int) ≤ rem := Int.natCast_nonneg rem
  set K := (kb1 + kb2) - k2a - r3 + ((p1.toNat / 128 : Nat) : Int)
  have hK0 : K = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hle : K ≤ -1 := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hle (by decide : (0 : Int) ≤ 2 ^ 192)
      rw [mul_neg_one] at hmul
      have h2 := add_lt_add_of_lt_of_le hrem_int_lt hmul
      rw [add_neg_cancel, ← hK_lin] at h2
      exact absurd hlhs_ge (not_le_of_gt h2)
    · have hge : 1 ≤ K := by omega
      have hmul := Int.mul_le_mul_of_nonneg_left hge (by decide : (0 : Int) ≤ 2 ^ 192)
      rw [mul_one] at hmul
      have h2 := le_add_of_nonneg_of_le hrem_int_ge hmul
      rw [← hK_lin] at h2
      exact absurd h2 (not_le_of_gt hlhs_lt)
  have heq_int : (s0.toNat : Int) + 2 ^ 64 * rem1.toNat + 2 ^ 128 * rem2.toNat = rem := by
    rw [hK_lin, hK0]; ring
  have heq_nat : ((s0.toNat + 2 ^ 64 * rem1.toNat + 2 ^ 128 * rem2.toNat : Nat) : Int) = (rem : Int) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact heq_int
  exact Int.ofNat.inj heq_nat

theorem limbs3_eq {x0 x1 x2 : Word} {rem : Nat}
    (h : x0.toNat + 2 ^ 64 * x1.toNat + 2 ^ 128 * x2.toNat = rem) :
    x0 = W (rem % 2 ^ 64) ∧ x1 = W ((rem / 2 ^ 64) % 2 ^ 64) ∧ x2 = W (rem / 2 ^ 128) := by
  have h0 := x0.isLt; have h1 := x1.isLt; have h2 := x2.isLt
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), ← h]; omega
  · rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), ← h]; omega
  · have : rem / 2 ^ 128 < 2 ^ 64 := by rw [← h]; omega
    rw [bv_ofNat_toNat_of_lt this, ← h]; omega

private theorem bdPre_arith (r0 r1 r2 r3 : Nat)
    (hr0 : r0 < 2 ^ 64) (hr1 : r1 < 2 ^ 64) (hr2 : r2 < 2 ^ 64) (hr3 : r3 ≤ 1)
    (hR_lt : r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 + 2 ^ 192 * r3 < modulus * 2 ^ 64)
    (qc0 qc1 s0 c0 s1a c1a s1 c1b s2 p0 p1 sub1 sub2 b rem1 rem2 : Word)
    (hqc0 : qc0 = W ((r2 * NTT_RECIP) / 2 ^ 64 + r3 * NTT_RECIP) * W correction)
    (hqc1 : qc1 = rv64_mulhu (W ((r2 * NTT_RECIP) / 2 ^ 64 + r3 * NTT_RECIP)) (W correction))
    (hs0_def : s0 = W r0 + qc0)
    (hc0_def : c0 = if s0.ult qc0 then 1#64 else 0#64)
    (hs1a_def : s1a = W r1 + qc1)
    (hc1a_def : c1a = if s1a.ult qc1 then 1#64 else 0#64)
    (hs1_def : s1 = s1a + c0)
    (hc1b_def : c1b = if s1.ult c0 then 1#64 else 0#64)
    (hs2_def : s2 = W r2 + c1a + c1b)
    (hp0_def : p0 = W ((r2 * NTT_RECIP) / 2 ^ 64 + r3 * NTT_RECIP) * 135#64)
    (hp1_def : p1 = rv64_mulhu (W ((r2 * NTT_RECIP) / 2 ^ 64 + r3 * NTT_RECIP)) 135#64)
    (hsub1_def : sub1 = p0 <<< 57)
    (hsub2_def : sub2 = (p0 >>> 7) ||| (p1 <<< 57))
    (hb_def : b = if s1.ult sub1 then 1#64 else 0#64)
    (hrem1_def : rem1 = s1 - sub1)
    (hrem2_def : rem2 = s2 - sub2 - b) :
    let R := r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 + 2 ^ 192 * r3
    let q := (r2 * NTT_RECIP) / 2 ^ 64 + r3 * NTT_RECIP
    let rem := R - q * modulus
    s0 = W (rem % 2 ^ 64) ∧ rem1 = W ((rem / 2 ^ 64) % 2 ^ 64) ∧ rem2 = W (rem / 2 ^ 128) := by
  intro R q rem
  have hm := barrett_divmod_math r0 r1 r2 r3 hr0 hr1 hr2 hr3 hR_lt
  have hrem_lt : rem < 2 ^ 192 := lt_trans hm.2.1 (lt_trans ntt_4mod_lt_131 (by decide))
  have hcorr : correction < 2 ^ 64 := by decide
  have h135 : (135 : Nat) < 2 ^ 64 := by decide
  have hqc : qc0.toNat + 2 ^ 64 * qc1.toNat = q * correction := by
    rw [hqc0, hqc1]; exact mul_wide_toNat hm.2.2 hcorr
  have hs0 : s0.toNat + 2 ^ 64 * c0.toNat = r0 + qc0.toNat := by
    simpa [hs0_def, hc0_def, bv_ofNat_toNat_of_lt hr0] using add_sltu_eq (W r0) qc0
  have hs1a : s1a.toNat + 2 ^ 64 * c1a.toNat = r1 + qc1.toNat := by
    simpa [hs1a_def, hc1a_def, bv_ofNat_toNat_of_lt hr1] using add_sltu_eq (W r1) qc1
  have hs1 : s1.toNat + 2 ^ 64 * c1b.toNat = s1a.toNat + c0.toNat := by
    rw [hc1b_def, hs1_def]; exact add_sltu_eq s1a c0
  have hk2a : s2.toNat + 2 ^ 64 * ((r2 + c1a.toNat + c1b.toNat) / 2 ^ 64) = r2 + c1a.toNat + c1b.toNat := by
    rw [hs2_def, BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt hr2]
    have : ((r2 + c1a.toNat) % 2 ^ 64 + c1b.toNat) % 2 ^ 64 = (r2 + c1a.toNat + c1b.toNat) % 2 ^ 64 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [this]; exact Nat.mod_add_div _ (2 ^ 64)
  have hp_wide : p0.toNat + 2 ^ 64 * p1.toNat = q * 135 := by
    rw [hp0_def, hp1_def]; exact mul_wide_toNat hm.2.2 h135
  have hsub1 : sub1.toNat = (p0.toNat % 128) * 2 ^ 57 := by
    rw [hsub1_def, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h64 : (2 : Nat) ^ 64 = 128 * 2 ^ 57 := by decide
    rw [h64, Nat.mul_mod_mul_right]
  have hsub2 : sub2.toNat = p0.toNat / 128 + (p1.toNat % 128) * 2 ^ 57 := by
    rw [hsub2_def, BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hdiv_lt : p0.toNat / 2 ^ 7 < 2 ^ 57 := by have := p0.isLt; omega
    have hsplit : (p1.toNat * 2 ^ 57) % 2 ^ 64 = (p1.toNat % 128) * 2 ^ 57 := by
      have h64 : (2 : Nat) ^ 64 = 128 * 2 ^ 57 := by decide
      rw [h64, Nat.mul_mod_mul_right]
    rw [hsplit]
    have hlor := nat_lor_eq_add_of_shift (b := p1.toNat % 128) hdiv_lt
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 7 = 128 by decide] at hlor
    exact hlor
  have hsub_id : 2 ^ 64 * sub1.toNat + 2 ^ 128 * sub2.toNat + 2 ^ 192 * (p1.toNat / 128) =
      (q * 135) * 2 ^ 121 := by
    rw [hsub1, hsub2, ← hp_wide]
    have hp0_sp : p0.toNat = p0.toNat % 128 + 128 * (p0.toNat / 128) := (Nat.mod_add_div _ 128).symm
    have hp1_sp : p1.toNat = p1.toNat % 128 + 128 * (p1.toNat / 128) := (Nat.mod_add_div _ 128).symm
    conv_rhs => rw [hp0_sp, hp1_sp]
    ring
  have hrem_def : rem + q * (135 * 2 ^ 121) = R + q * correction := by
    dsimp only [rem]
    calc R - q * modulus + q * (135 * 2 ^ 121)
        = R - q * modulus + q * (modulus + correction) := by rw [← ntt_modulus_parts]
      _ = R - q * modulus + q * modulus + q * correction := by ring
      _ = R + q * correction := by rw [Nat.sub_add_cancel hm.1]
  have hval_nat := bdPre_math_core r0 r1 r2 r3 q R rem correction qc0 qc1 s0 c0 s1a c1a s1 c1b s2 p0 p1 sub1 sub2 b rem1 rem2
    rfl hrem_def hrem_lt hqc hs0 hs1a hs1 hk2a hsub_id hb_def hrem1_def hrem2_def
  exact limbs3_eq hval_nat

private theorem bdPre1a_spec {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    {s : MachineState} (hp : s.pc = base + 4 * 137)
    (hrc0 : s.getReg .x8 = W NTT_RECIP)
    {r2 r3 : Nat} (hr2 : r2 < 2 ^ 64) (hr3 : r3 ≤ 1)
    (hq64 : (r2 * NTT_RECIP) / 2 ^ 64 + r3 * NTT_RECIP < 2 ^ 64)
    (ha2 : s.getReg .x12 = W r2) (ha3 : s.getReg .x13 = W r3) :
    ∃ t, Steps im s 4 7 t ∧ t.pc = base + 4 * 141 ∧
      t.getReg .x5 = W ((r2 * NTT_RECIP) / 2 ^ 64 + r3 * NTT_RECIP) ∧
      RegsPreserved [.x5, .x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hcode : CodeAt im (base + 4 * 137) bdPre1aCode := CodeAt.sub hc 137 4 (by decide)
  let t := bdPre1aBlock.res.st.toState s (bdPre1aBlock.res.pc.eval s + ((base + 4 * 137) - 0x1000#64))
  have hrun : Steps im s 4 7 t :=
    symRun_reloc bdPre1aBlock (by decide) hcode s hp (by simp [Result.obligs, bdPre1aBlock.res, Oblig.all])
  have hpc : t.pc = base + 4 * 141 := by
    simp only [t, SymState.toState_pc, bdPre1aBlock.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hx5 : t.getReg .x5 = W ((r2 * NTT_RECIP) / 2 ^ 64 + r3 * NTT_RECIP) := by
    simp only [t, SymState.toState_getReg, bdPre1aBlock.res, RegFile.get, E.eval, BinOp.eval, ha2, ha3, hrc0]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, rv64_mulhu_toNat, neg_bit_and hr3,
      bv_ofNat_toNat_of_lt hr2, bv_ofNat_toNat_of_lt (by decide : NTT_RECIP < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : r3 * NTT_RECIP < 2 ^ 64),
      bv_ofNat_toNat_of_lt hq64, Nat.mod_eq_of_lt hq64]
  exact ⟨t, hrun, hpc, hx5, SymState.regsPreserved (st := bdPre1aBlock.res.st) rfl s _,
    SymState.memEq_of_nil (st := bdPre1aBlock.res.st) rfl s _⟩

private theorem bdPre1b_spec {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    {s : MachineState} (hp : s.pc = base + 4 * 141)
    {qW : Word} {r0 : Nat} (hx5 : s.getReg .x5 = qW) (hx9 : s.getReg .x9 = W correction)
    (hx10 : s.getReg .x10 = W r0) :
    ∃ t qc0 qc1 s0 c0, Steps im s 4 10 t ∧ t.pc = base + 4 * 145 ∧
      qc0 = qW * W correction ∧ qc1 = rv64_mulhu qW (W correction) ∧
      s0 = W r0 + qc0 ∧ c0 = (if s0.ult qc0 then 1#64 else 0#64) ∧
      t.getReg .x10 = s0 ∧ t.getReg .x6 = c0 ∧ t.getReg .x7 = qc1 ∧
      RegsPreserved [.x6, .x7, .x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hcode : CodeAt im (base + 4 * 141) bdPre1bCode := CodeAt.sub hc 141 4 (by decide)
  let t := bdPre1bBlock.res.st.toState s (bdPre1bBlock.res.pc.eval s + ((base + 4 * 141) - 0x1000#64))
  have hrun : Steps im s 4 10 t :=
    symRun_reloc bdPre1bBlock (by decide) hcode s hp (by simp [Result.obligs, bdPre1bBlock.res, Oblig.all])
  have hpc : t.pc = base + 4 * 145 := by
    simp only [t, SymState.toState_pc, bdPre1bBlock.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  refine ⟨t, qW * W correction, rv64_mulhu qW (W correction), W r0 + qW * W correction,
    if (W r0 + qW * W correction).ult (qW * W correction) then 1#64 else 0#64,
    hrun, hpc, rfl, rfl, rfl, rfl, ?_, ?_, ?_,
    SymState.regsPreserved (st := bdPre1bBlock.res.st) rfl s _,
    SymState.memEq_of_nil (st := bdPre1bBlock.res.st) rfl s _⟩
  · simp only [t, SymState.toState_getReg, bdPre1bBlock.res, RegFile.get, E.eval, BinOp.eval, hx5, hx9, hx10]
  · simp only [t, SymState.toState_getReg, bdPre1bBlock.res, RegFile.get, E.eval, BinOp.eval, hx5, hx9, hx10]; rfl
  · simp only [t, SymState.toState_getReg, bdPre1bBlock.res, RegFile.get, E.eval, BinOp.eval, hx5, hx9]

private theorem bdPre2_spec {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    {s : MachineState} (hp : s.pc = base + 4 * 145)
    {c0 qc1 : Word} {r1 r2 : Nat} (hx6 : s.getReg .x6 = c0) (hx7 : s.getReg .x7 = qc1)
    (hx11 : s.getReg .x11 = W r1) (hx12 : s.getReg .x12 = W r2) :
    ∃ t s1a c1a s1 c1b s2, Steps im s 6 6 t ∧ t.pc = base + 4 * 151 ∧
      s1a = W r1 + qc1 ∧ c1a = (if s1a.ult qc1 then 1#64 else 0#64) ∧
      s1 = s1a + c0 ∧ c1b = (if s1.ult c0 then 1#64 else 0#64) ∧
      s2 = W r2 + c1a + c1b ∧
      t.getReg .x11 = s1 ∧ t.getReg .x12 = s2 ∧
      RegsPreserved [.x6, .x7, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hcode : CodeAt im (base + 4 * 145) bdPre2Code := CodeAt.sub hc 145 6 (by decide)
  let t := bdPre2Block.res.st.toState s (bdPre2Block.res.pc.eval s + ((base + 4 * 145) - 0x1000#64))
  have hrun : Steps im s 6 6 t :=
    symRun_reloc bdPre2Block (by decide) hcode s hp (by simp [Result.obligs, bdPre2Block.res, Oblig.all])
  have hpc : t.pc = base + 4 * 151 := by
    simp only [t, SymState.toState_pc, bdPre2Block.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  let s1a := W r1 + qc1
  let c1a := if s1a.ult qc1 then 1#64 else 0#64
  let s1 := s1a + c0
  let c1b := if s1.ult c0 then 1#64 else 0#64
  let s2 := W r2 + c1a + c1b
  refine ⟨t, s1a, c1a, s1, c1b, s2, hrun, hpc, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
    SymState.regsPreserved (st := bdPre2Block.res.st) rfl s _,
    SymState.memEq_of_nil (st := bdPre2Block.res.st) rfl s _⟩
  · simp only [t, SymState.toState_getReg, bdPre2Block.res, RegFile.get, E.eval, BinOp.eval, hx6, hx7, hx11]; rfl
  · simp only [t, SymState.toState_getReg, bdPre2Block.res, RegFile.get, E.eval, BinOp.eval, hx6, hx7, hx11, hx12]; rfl

private theorem bdPre3_spec {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    {s : MachineState} (hp : s.pc = base + 4 * 151)
    {qW : Word} (hx5 : s.getReg .x5 = qW) (hx18 : s.getReg .x18 = 135#64) :
    ∃ t p0 p1 sub1 sub2, Steps im s 6 12 t ∧ t.pc = base + 4 * 157 ∧
      p0 = qW * 135#64 ∧ p1 = rv64_mulhu qW 135#64 ∧
      sub1 = p0 <<< 57 ∧ sub2 = ((p0 >>> 7) ||| (p1 <<< 57)) ∧
      t.getReg .x31 = sub1 ∧ t.getReg .x6 = sub2 ∧
      RegsPreserved [.x6, .x7, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hcode : CodeAt im (base + 4 * 151) bdPre3Code := CodeAt.sub hc 151 6 (by decide)
  let t := bdPre3Block.res.st.toState s (bdPre3Block.res.pc.eval s + ((base + 4 * 151) - 0x1000#64))
  have hrun : Steps im s 6 12 t :=
    symRun_reloc bdPre3Block (by decide) hcode s hp (by simp [Result.obligs, bdPre3Block.res, Oblig.all])
  have hpc : t.pc = base + 4 * 157 := by
    simp only [t, SymState.toState_pc, bdPre3Block.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  let p0 := qW * 135#64
  let p1 := rv64_mulhu qW 135#64
  let sub1 := p0 <<< 57
  let sub2 := (p0 >>> 7) ||| (p1 <<< 57)
  refine ⟨t, p0, p1, sub1, sub2, hrun, hpc, rfl, rfl, rfl, rfl, ?_, ?_,
    SymState.regsPreserved (st := bdPre3Block.res.st) rfl s _,
    SymState.memEq_of_nil (st := bdPre3Block.res.st) rfl s _⟩
  · simp only [t, SymState.toState_getReg, bdPre3Block.res, RegFile.get, E.eval, BinOp.eval, hx5, hx18]; rfl
  · simp only [t, SymState.toState_getReg, bdPre3Block.res, RegFile.get, E.eval, BinOp.eval, hx5, hx18]; rfl

private theorem bdPre4_spec {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    {s : MachineState} (hp : s.pc = base + 4 * 157)
    {s1 s2 sub1 sub2 : Word} (hx11 : s.getReg .x11 = s1) (hx12 : s.getReg .x12 = s2)
    (hx31 : s.getReg .x31 = sub1) (hx6 : s.getReg .x6 = sub2) :
    ∃ t b rem1 rem2, Steps im s 4 4 t ∧ t.pc = base + 4 * 161 ∧
      b = (if s1.ult sub1 then 1#64 else 0#64) ∧ rem1 = s1 - sub1 ∧ rem2 = s2 - sub2 - b ∧
      t.getReg .x11 = rem1 ∧ t.getReg .x12 = rem2 ∧
      RegsPreserved [.x7, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hcode : CodeAt im (base + 4 * 157) bdPre4Code := CodeAt.sub hc 157 4 (by decide)
  let t := bdPre4Block.res.st.toState s (bdPre4Block.res.pc.eval s + ((base + 4 * 157) - 0x1000#64))
  have hrun : Steps im s 4 4 t :=
    symRun_reloc bdPre4Block (by decide) hcode s hp (by simp [Result.obligs, bdPre4Block.res, Oblig.all])
  have hpc : t.pc = base + 4 * 161 := by
    simp only [t, SymState.toState_pc, bdPre4Block.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  let b := if s1.ult sub1 then 1#64 else 0#64
  let rem1 := s1 - sub1
  let rem2 := s2 - sub2 - b
  refine ⟨t, b, rem1, rem2, hrun, hpc, rfl, rfl, rfl, ?_, ?_,
    SymState.regsPreserved (st := bdPre4Block.res.st) rfl s _,
    SymState.memEq_of_nil (st := bdPre4Block.res.st) rfl s _⟩
  · simp only [t, SymState.toState_getReg, bdPre4Block.res, RegFile.get, E.eval, BinOp.eval, hx11, hx31]; rfl
  · simp only [t, SymState.toState_getReg, bdPre4Block.res, RegFile.get, E.eval, BinOp.eval, hx6, hx11, hx12, hx31]; rfl

theorem bdPre_spec {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    {s : MachineState} (hp : s.pc = base + 4 * 137) (hconst : SynthConsts s)
    {r0 r1 r2 r3 : Nat} (hr0 : r0 < 2 ^ 64) (hr1 : r1 < 2 ^ 64) (hr2 : r2 < 2 ^ 64) (hr3 : r3 ≤ 1)
    (hR : r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 + 2 ^ 192 * r3 < modulus * 2 ^ 64)
    (ha0 : s.getReg .x10 = W r0) (ha1 : s.getReg .x11 = W r1)
    (ha2 : s.getReg .x12 = W r2) (ha3 : s.getReg .x13 = W r3) :
    let R := r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 + 2 ^ 192 * r3
    let q := (r2 * NTT_RECIP) / 2 ^ 64 + r3 * NTT_RECIP
    let rem := R - q * modulus
    ∃ t, Steps im s 24 39 t ∧ t.pc = base + 4 * 161 ∧
      t.getReg .x5 = W q ∧
      t.getReg .x10 = W (rem % 2 ^ 64) ∧
      t.getReg .x11 = W ((rem / 2 ^ 64) % 2 ^ 64) ∧
      t.getReg .x12 = W (rem / 2 ^ 128) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  intro R q rem
  have hm := barrett_divmod_math r0 r1 r2 r3 hr0 hr1 hr2 hr3 hR
  obtain ⟨hrc0, hrc1, hrc2, _, _, _⟩ := hconst
  obtain ⟨t1a, hrun1a, ht1a_pc, ht1a_5, hpres1a, ht1a_mem⟩ :=
    bdPre1a_spec hc hp hrc0 hr2 hr3 hm.2.2 ha2 ha3
  obtain ⟨t1b, qc0, qc1, s0, c0, hrun1b, ht1b_pc, hqc0, hqc1, hs0_def, hc0_def,
      ht1b_10, ht1b_6, ht1b_7, hpres1b, ht1b_mem⟩ :=
    bdPre1b_spec hc ht1a_pc ht1a_5 ((hpres1a .x9 (by decide)).trans hrc1) ((hpres1a .x10 (by decide)).trans ha0)
  have ht1b_5 : t1b.getReg .x5 = W q := (hpres1b .x5 (by decide)).trans ht1a_5
  have ht1b_11 : t1b.getReg .x11 = W r1 := (hpres1b .x11 (by decide)).trans ((hpres1a .x11 (by decide)).trans ha1)
  have ht1b_12 : t1b.getReg .x12 = W r2 := (hpres1b .x12 (by decide)).trans ((hpres1a .x12 (by decide)).trans ha2)
  have ht1b_18 : t1b.getReg .x18 = 135#64 := (hpres1b .x18 (by decide)).trans ((hpres1a .x18 (by decide)).trans hrc2)
  obtain ⟨t2, s1a, c1a, s1, c1b, s2, hrun2, ht2_pc, hs1a_def, hc1a_def, hs1_def, hc1b_def, hs2_def,
      ht2_11, ht2_12, hpres2, ht2_mem⟩ :=
    bdPre2_spec hc ht1b_pc ht1b_6 ht1b_7 ht1b_11 ht1b_12
  have ht2_5 : t2.getReg .x5 = W q := (hpres2 .x5 (by decide)).trans ht1b_5
  have ht2_10 : t2.getReg .x10 = s0 := (hpres2 .x10 (by decide)).trans ht1b_10
  have ht2_18 : t2.getReg .x18 = 135#64 := (hpres2 .x18 (by decide)).trans ht1b_18
  obtain ⟨t3, p0, p1, sub1, sub2, hrun3, ht3_pc, hp0_def, hp1_def, hsub1_def, hsub2_def,
      ht3_31, ht3_6, hpres3, ht3_mem⟩ :=
    bdPre3_spec hc ht2_pc ht2_5 ht2_18
  have ht3_5 : t3.getReg .x5 = W q := (hpres3 .x5 (by decide)).trans ht2_5
  have ht3_10 : t3.getReg .x10 = s0 := (hpres3 .x10 (by decide)).trans ht2_10
  have ht3_11 : t3.getReg .x11 = s1 := (hpres3 .x11 (by decide)).trans ht2_11
  have ht3_12 : t3.getReg .x12 = s2 := (hpres3 .x12 (by decide)).trans ht2_12
  obtain ⟨t4, b, rem1, rem2, hrun4, ht4_pc, hb_def, hrem1_def, hrem2_def,
      ht4_11, ht4_12, hpres4, ht4_mem⟩ :=
    bdPre4_spec hc ht3_pc ht3_11 ht3_12 ht3_31 ht3_6
  have ht4_5 : t4.getReg .x5 = W q := (hpres4 .x5 (by decide)).trans ht3_5
  have ht4_10 : t4.getReg .x10 = s0 := (hpres4 .x10 (by decide)).trans ht3_10
  obtain ⟨h10_eq, h11_eq, h12_eq⟩ :=
    bdPre_arith r0 r1 r2 r3 hr0 hr1 hr2 hr3 hR qc0 qc1 s0 c0 s1a c1a s1 c1b s2 p0 p1 sub1 sub2 b rem1 rem2
      hqc0 hqc1 hs0_def hc0_def hs1a_def hc1a_def hs1_def hc1b_def hs2_def hp0_def hp1_def hsub1_def hsub2_def
      hb_def hrem1_def hrem2_def
  have hpres_all : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x31] s t4 := fun _ hr =>
    (hpres4 _ (reg_not_mem_of_subset (by decide) hr)).trans
      ((hpres3 _ (reg_not_mem_of_subset (by decide) hr)).trans
        ((hpres2 _ (reg_not_mem_of_subset (by decide) hr)).trans
          ((hpres1b _ (reg_not_mem_of_subset (by decide) hr)).trans
            (hpres1a _ (reg_not_mem_of_subset (by decide) hr)))))
  have hmem_all : ∀ a, t4.getMem a = s.getMem a := fun a => by
    rw [ht4_mem a, ht3_mem a, ht2_mem a, ht1b_mem a, ht1a_mem a]
  exact ⟨t4, (((hrun1a.trans hrun1b).trans hrun2).trans hrun3).trans hrun4, ht4_pc, ht4_5,
    ht4_10.trans h10_eq, ht4_11.trans h11_eq, ht4_12.trans h12_eq, hpres_all, hmem_all⟩

private theorem bdLoop_cond_arith {rem : Nat} (hge_mod : modulus ≤ rem) (ha2_lt : rem / 2 ^ 128 < 8) :
    let a0 := rem % 2 ^ 64
    let a1 := (rem / 2 ^ 64) % 2 ^ 64
    let a2 := rem / 2 ^ 128
    let t1W := W a0 + W correction
    let c0W := if t1W.ult (W correction) then 1#64 else 0#64
    let t6W := W a1 + c0W
    let c1W := if t6W.ult c0W then 1#64 else 0#64
    let b1W := if t6W.ult (W NTT_SUB1) then 1#64 else 0#64
    let u2W := W a2 + c1W + 18446744073709551615#64 - b1W
    u2W.slt 0#64 = false ∧
      t1W.toNat + 2 ^ 64 * (t6W - W NTT_SUB1).toNat + 2 ^ 128 * u2W.toNat = rem - modulus := by
  intro a0 a1 a2 t1W c0W t6W c1W b1W u2W
  have ha0_eq : (W a0).toNat = a0 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))
  have ha1_eq : (W a1).toNat = a1 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))
  have ha2_eq : (W a2).toNat = a2 := bv_ofNat_toNat_of_lt (by omega)
  have ht1 : t1W.toNat + 2 ^ 64 * c0W.toNat = a0 + correction := by
    have hcorr : correction < 2 ^ 64 := by decide
    have h := add_sltu_eq (W a0) (W correction)
    rw [ha0_eq, bv_ofNat_toNat_of_lt hcorr] at h
    exact h
  have ht6 : t6W.toNat + 2 ^ 64 * c1W.toNat = a1 + c0W.toNat := by
    have h := add_sltu_eq (W a1) c0W
    rw [ha1_eq] at h
    exact h
  have hb1 : b1W.toNat = (if t6W.toNat < NTT_SUB1 then 1 else 0) := sltu_borrow_eq t6W (W NTT_SUB1)
  have ht6_sub : ((t6W - W NTT_SUB1).toNat : Int) = (t6W.toNat : Int) - NTT_SUB1 + 2 ^ 64 * b1W.toNat := by
    rw [bv_sub_toInt, hb1, bv_ofNat_toNat_of_lt (by decide : NTT_SUB1 < 2 ^ 64)]
    by_cases h : t6W.toNat < NTT_SUB1 <;> simp only [h, ↓reduceIte, Nat.cast_one, Nat.cast_zero] <;> ring
  have heq_sum : (t1W.toNat : Int) + 2 ^ 64 * (t6W - W NTT_SUB1).toNat +
      2 ^ 128 * ((a2 : Int) + c1W.toNat - 1 - b1W.toNat) = (rem : Int) - modulus := by
    have hrem_eq : (a0 : Int) + 2 ^ 64 * a1 + 2 ^ 128 * a2 = rem := by
      have h0 : a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 = rem := by dsimp only [a0, a1, a2]; omega
      have h := congrArg (fun n : Nat => (n : Int)) h0
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_ofNat] at h
      exact h
    have hmod_nat : (modulus : Int) + correction = 2 ^ 128 + NTT_SUB1 * 2 ^ 64 := by
      have h := congrArg (fun n : Nat => (n : Int)) (ntt_modulus_parts.trans ntt_high_parts)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
      exact h
    have ht1' : (t1W.toNat : Int) + 2 ^ 64 * c0W.toNat = a0 + correction := by
      have h := congrArg (fun n : Nat => (n : Int)) ht1
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h; exact h
    have ht6' : (t6W.toNat : Int) + 2 ^ 64 * c1W.toNat = a1 + c0W.toNat := by
      have h := congrArg (fun n : Nat => (n : Int)) ht6
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h; exact h
    have ht1_r := eq_sub_of_add_eq ht1'
    have ht6_r : (t6W.toNat : Int) = a1 + c0W.toNat - 2 ^ 64 * c1W.toNat := eq_sub_of_add_eq ht6'
    have hmod_r : (modulus : Int) = 2 ^ 128 + NTT_SUB1 * 2 ^ 64 - correction := eq_sub_of_add_eq hmod_nat
    rw [ht6_sub, ht1_r, ht6_r, hmod_r, ← hrem_eq]; ring
  have hge0 : 0 ≤ (a2 : Int) + c1W.toNat - 1 - b1W.toNat := by
    have ht1_lt : (t1W.toNat : Int) < 2 ^ 64 := Int.ofNat_lt.mpr t1W.isLt
    have hu1_lt : ((t6W - W NTT_SUB1).toNat : Int) ≤ 2 ^ 64 - 1 := by
      have h := Int.ofNat_lt.mpr (t6W - W NTT_SUB1).isLt; omega
    have hmul_hi := Int.mul_le_mul_of_nonneg_left hu1_lt (by decide : (0 : Int) ≤ 2 ^ 64)
    have hhi_sum : (t1W.toNat : Int) + 2 ^ 64 * (t6W - W NTT_SUB1).toNat < 2 ^ 128 := by
      have h128 : (2 : Int) ^ 64 + 2 ^ 64 * (2 ^ 64 - 1) = 2 ^ 128 := by decide
      linarith
    by_contra! hneg
    have hneg1 : (a2 : Int) + c1W.toNat - 1 - b1W.toNat ≤ -1 := by omega
    have h128 : 2 ^ 128 * ((a2 : Int) + c1W.toNat - 1 - b1W.toNat) ≤ -(2 ^ 128) := by
      have h := Int.mul_le_mul_of_nonneg_left hneg1 (by decide : (0 : Int) ≤ 2 ^ 128)
      rw [mul_neg_one] at h; exact h
    have hlt_sub : (rem : Int) - modulus < 0 := by
      have h := add_lt_add_of_lt_of_le hhi_sum h128
      rw [add_neg_cancel, heq_sum] at h
      exact h
    have hlt_nat : rem < modulus := Int.ofNat_lt.mp (sub_lt_zero.mp hlt_sub)
    exact absurd hlt_nat (not_lt_of_ge hge_mod)
  have hc1_le : c1W.toNat ≤ 1 := by dsimp only [c1W]; split_ifs <;> decide
  have hb1_le : b1W.toNat ≤ 1 := by dsimp only [b1W]; split_ifs <;> decide
  have hge1 : 1 ≤ a2 + c1W.toNat := by
    have hsub1 : (0 : Int) ≤ (a2 : Int) + c1W.toNat - 1 := by linarith
    exact Int.ofNat_le.mp (sub_nonneg.mp hsub1)
  have hge2 : b1W.toNat ≤ a2 + c1W.toNat - 1 := by
    have h1 : (b1W.toNat : Int) ≤ (a2 : Int) + c1W.toNat - 1 := sub_nonneg.mp hge0
    rw [← Nat.cast_add, ← Nat.cast_one, ← Int.ofNat_sub hge1] at h1
    exact Int.ofNat_le.mp h1
  have hu2_nat : u2W.toNat = a2 + c1W.toNat - 1 - b1W.toNat := by
    have ha2c1 : (W a2 + c1W).toNat = a2 + c1W.toNat := by
      rw [BitVec.toNat_add, ha2_eq, Nat.mod_eq_of_lt (by omega)]
    have hpre : (W a2 + c1W + 18446744073709551615#64).toNat = a2 + c1W.toNat - 1 := by
      rw [BitVec.toNat_add, ha2c1, show (18446744073709551615#64 : Word).toNat = 2 ^ 64 - 1 from rfl]
      have hmod1 : a2 + c1W.toNat + (2 ^ 64 - 1) = (a2 + c1W.toNat - 1) + 2 ^ 64 := by omega
      rw [hmod1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    dsimp only [u2W]
    rw [BitVec.toNat_sub, hpre]
    have hmod2 : 2 ^ 64 - b1W.toNat + (a2 + c1W.toNat - 1) = (a2 + c1W.toNat - 1 - b1W.toNat) + 2 ^ 64 := by omega
    rw [hmod2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hu2_slt : u2W.slt 0#64 = false := by
    rw [slt_zero_iff_ge63, decide_eq_false_iff_not, hu2_nat]
    omega
  refine ⟨hu2_slt, ?_⟩
  have hsum_int : ((t1W.toNat + 2 ^ 64 * (t6W - W NTT_SUB1).toNat + 2 ^ 128 * u2W.toNat : Nat) : Int) =
      ((rem - modulus : Nat) : Int) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, hu2_nat, Int.ofNat_sub hge2, Int.ofNat_sub hge1, Nat.cast_add, Nat.cast_one,
      heq_sum, Int.ofNat_sub hge_mod]
  exact Int.ofNat.inj hsum_int

theorem bdLoop_run {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    (k : Nat) (hk : k ≤ 3) :
    ∀ (s : MachineState) (q rem : Nat),
      s.pc = base + 4 * 161 → SynthConsts s →
      rem / modulus = k → rem < 4 * modulus → q + rem / modulus < 2 ^ 64 →
      s.getReg .x5 = W q →
      s.getReg .x10 = W (rem % 2 ^ 64) →
      s.getReg .x11 = W ((rem / 2 ^ 64) % 2 ^ 64) →
      s.getReg .x12 = W (rem / 2 ^ 128) →
      ∃ t steps cyc, steps ≤ 10 + 15 * k ∧ cyc ≤ 10 + 15 * k ∧
        Steps im s steps cyc t ∧ t.pc = base + 4 * 176 ∧
        t.getReg .x5 = W (q + rem / modulus) ∧
        t.getReg .x10 = W ((rem % modulus) % 2 ^ 64) ∧
        t.getReg .x11 = W (((rem % modulus) / 2 ^ 64) % 2 ^ 64) ∧
        t.getReg .x12 = W ((rem % modulus) / 2 ^ 128) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x31] s t ∧
        ∀ a, t.getMem a = s.getMem a := by
  induction k with
  | zero =>
    intro s q rem hp hconst hdiv hrem hq64 hx5 hx10 hx11 hx12
    have hlt_mod : rem < modulus := by
      have hdiv_mod := Nat.div_add_mod rem modulus
      rw [hdiv, Nat.mul_zero, Nat.zero_add] at hdiv_mod
      rw [← hdiv_mod]
      exact Nat.mod_lt _ ntt_mod_pos
    have hmod_eq : rem % modulus = rem := Nat.mod_eq_of_lt hlt_mod
    have ha2_lt : rem / 2 ^ 128 < 8 := by
      have h4m := ntt_4mod_lt_131
      have hlt8 : rem < 8 * 2 ^ 128 := lt_trans hrem (by simpa [show (2 : Nat) ^ 131 = 8 * 2 ^ 128 by decide] using h4m)
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt8)
    have hcode : CodeAt im (base + 4 * 161) bdLoopCondCode :=
      CodeAt.sub hc 161 10 (by decide)
    let u := bdLoopCondBlock.res.st.toState s (bdLoopCondBlock.res.pc.eval s + ((base + 4 * 161) - 0x1000#64))
    have hrun : Steps im s 10 10 u :=
      symRun_reloc bdLoopCondBlock (by decide) hcode s hp (by simp [Result.obligs, bdLoopCondBlock.res, Oblig.all])
    have hrc1 := hconst.2.1
    have hrc3 := hconst.2.2.2.1
    let a0 := rem % 2 ^ 64
    let a1 := (rem / 2 ^ 64) % 2 ^ 64
    let a2 := rem / 2 ^ 128
    have ha0_eq : (W a0).toNat = a0 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))
    have ha1_eq : (W a1).toNat = a1 := bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide))
    have ha2_eq : (W a2).toNat = a2 := bv_ofNat_toNat_of_lt (by omega)
    let t1W := W a0 + W correction
    let c0W := if t1W.ult (W correction) then 1#64 else 0#64
    let t6W := W a1 + c0W
    let c1W := if t6W.ult c0W then 1#64 else 0#64
    let b1W := if t6W.ult (W NTT_SUB1) then 1#64 else 0#64
    let u2W := W a2 + c1W + 18446744073709551615#64 - b1W
    have ht1 : t1W.toNat + 2 ^ 64 * c0W.toNat = a0 + correction := by
      have hcorr : correction < 2 ^ 64 := by decide
      have h := add_sltu_eq (W a0) (W correction)
      rw [ha0_eq, bv_ofNat_toNat_of_lt hcorr] at h
      exact h
    have ht6 : t6W.toNat + 2 ^ 64 * c1W.toNat = a1 + c0W.toNat := by
      have h := add_sltu_eq (W a1) c0W
      rw [ha1_eq] at h
      exact h
    have hb1 : b1W.toNat = (if t6W.toNat < NTT_SUB1 then 1 else 0) := sltu_borrow_eq t6W (W NTT_SUB1)
    have ht6_sub : ((t6W - W NTT_SUB1).toNat : Int) = (t6W.toNat : Int) - NTT_SUB1 + 2 ^ 64 * b1W.toNat := by
      rw [bv_sub_toInt, hb1, bv_ofNat_toNat_of_lt (by decide : NTT_SUB1 < 2 ^ 64)]
      by_cases h : t6W.toNat < NTT_SUB1 <;> simp only [h, ↓reduceIte, Nat.cast_one, Nat.cast_zero] <;> ring
    have hc1_le : c1W.toNat ≤ 1 := by
      rw [sltu_carry_eq]; have := (W a1).isLt; have := c0W.isLt
      have : c0W.toNat ≤ 1 := by rw [sltu_carry_eq]; have := (W a0).isLt; have := (W correction).isLt; omega
      omega
    have ha2_8 : a2 < 8 := ha2_lt
    have hu2_int : (u2W.toNat : Int) = 2 ^ 64 + ((a2 : Int) + c1W.toNat - 1 - b1W.toNat) := by
      have hle : ((a2 : Int) + c1W.toNat - 1 - b1W.toNat) < 0 := by
        have heq_sum : (t1W.toNat : Int) + 2 ^ 64 * (t6W - W NTT_SUB1).toNat +
            2 ^ 128 * ((a2 : Int) + c1W.toNat - 1 - b1W.toNat) = (rem : Int) - modulus := by
          have hrem_eq : (a0 : Int) + 2 ^ 64 * a1 + 2 ^ 128 * a2 = rem := by
            have h0 : a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 = rem := by dsimp only [a0, a1, a2]; omega
            have h := congrArg (fun n : Nat => (n : Int)) h0
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
              Nat.cast_ofNat] at h
            exact h
          have hmod_nat : (modulus : Int) + correction = 2 ^ 128 + NTT_SUB1 * 2 ^ 64 := by
            have h := congrArg (fun n : Nat => (n : Int)) (ntt_modulus_parts.trans ntt_high_parts)
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h
            exact h
          have ht1' : (t1W.toNat : Int) + 2 ^ 64 * c0W.toNat = a0 + correction := by exact_mod_cast ht1
          have ht6' : (t6W.toNat : Int) + 2 ^ 64 * c1W.toNat = a1 + c0W.toNat := by exact_mod_cast ht6
          have ht1_r := eq_sub_of_add_eq ht1'
          have ht6_r : (t6W.toNat : Int) = a1 + c0W.toNat - 2 ^ 64 * c1W.toNat := eq_sub_of_add_eq ht6'
          have hmod_r : (modulus : Int) = 2 ^ 128 + NTT_SUB1 * 2 ^ 64 - correction := eq_sub_of_add_eq hmod_nat
          rw [ht6_sub, ht1_r, ht6_r, hmod_r, ← hrem_eq]; ring
        have hpos1 : (0 : Int) ≤ t1W.toNat + 2 ^ 64 * (t6W - W NTT_SUB1).toNat :=
          add_nonneg (Int.natCast_nonneg _) (mul_nonneg (by decide) (Int.natCast_nonneg _))
        by_contra! hge
        have hpos2 : (0 : Int) ≤ 2 ^ 128 * ((a2 : Int) + c1W.toNat - 1 - b1W.toNat) :=
          mul_nonneg (by decide) hge
        have hle_rem : (0 : Int) ≤ (rem : Int) - modulus := by
          rw [← heq_sum]; exact add_nonneg hpos1 hpos2
        have : (modulus : Int) ≤ rem := sub_nonneg.mp hle_rem
        exact absurd (by exact_mod_cast this : modulus ≤ rem) (not_le_of_gt hlt_mod)
      have hge : (-2 : Int) ≤ (a2 : Int) + c1W.toNat - 1 - b1W.toNat := by
        have : b1W.toNat ≤ 1 := by rw [hb1]; split_ifs <;> omega
        omega
      have ha2c1 : (W a2 + c1W).toNat = a2 + c1W.toNat := by
        rw [BitVec.toNat_add, ha2_eq, Nat.mod_eq_of_lt (by omega)]
      have hpre : (W a2 + c1W + 18446744073709551615#64).toNat =
          if a2 + c1W.toNat = 0 then 2 ^ 64 - 1 else a2 + c1W.toNat - 1 := by
        rw [BitVec.toNat_add, ha2c1, show (18446744073709551615#64 : Word).toNat = 2 ^ 64 - 1 from rfl]
        by_cases hz : a2 + c1W.toNat = 0
        · rw [if_pos hz, hz, Nat.zero_add, Nat.mod_eq_of_lt (by decide)]
        · rw [if_neg hz, show a2 + c1W.toNat + (2 ^ 64 - 1) = (a2 + c1W.toNat - 1) + 2 ^ 64 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hb1_le : b1W.toNat ≤ 1 := by rw [hb1]; split_ifs <;> omega
      dsimp only [u2W]
      rw [BitVec.toNat_sub, hpre]
      by_cases hz : a2 + c1W.toNat = 0
      · rw [if_pos hz]
        have hu2_val : (2 ^ 64 - b1W.toNat + (2 ^ 64 - 1)) % 2 ^ 64 = 2 ^ 64 - 1 - b1W.toNat := by omega
        rw [hu2_val]; omega
      · rw [if_neg hz]
        have hu2_val : (2 ^ 64 - b1W.toNat + (a2 + c1W.toNat - 1)) % 2 ^ 64 =
            2 ^ 64 + a2 + c1W.toNat - 1 - b1W.toNat := by omega
        rw [hu2_val]; omega
    have hu2_slt : u2W.slt 0#64 = true := by
      rw [slt_zero_iff_ge63, decide_eq_true_iff]
      have : b1W.toNat ≤ 1 := by rw [hb1]; split_ifs <;> omega
      omega
    have hpc : u.pc = base + 4 * 176 := by
      have hbr : bdLoopCondBlock.res.pc.eval s =
          if u2W.slt 0#64 then 0x1000#64 + 4 * 15 else 0x1000#64 + 4 * 10 := by
        simp only [bdLoopCondBlock.res, E.eval, CmpOp.eval, BinOp.eval, hx10, hx11, hx12, hrc1, hrc3]
        rfl
      dsimp only [u]
      rw [SymState.toState_pc, hbr, hu2_slt, if_pos rfl]
      exact bv_reloc_off base _ _ _ rfl
    refine ⟨u, 10, 10, by omega, by omega, hrun, hpc, ?_, ?_, ?_, ?_,
      SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
    · simp only [u, SymState.toState_getReg, bdLoopCondBlock.res, RegFile.get, E.eval, hx5, hdiv, Nat.add_zero]
    · simp only [u, SymState.toState_getReg, bdLoopCondBlock.res, RegFile.get, E.eval, hx10, hmod_eq]
    · simp only [u, SymState.toState_getReg, bdLoopCondBlock.res, RegFile.get, E.eval, hx11, hmod_eq]
    · simp only [u, SymState.toState_getReg, bdLoopCondBlock.res, RegFile.get, E.eval, hx12, hmod_eq]
  | succ k ih =>
    intro s q rem hp hconst hdiv hrem hq64 hx5 hx10 hx11 hx12
    have hge_mod : modulus ≤ rem := by
      have hmul : (k + 1) * modulus ≤ (rem / modulus) * modulus := Nat.mul_le_mul_right modulus (by omega)
      have hdiv_le : (rem / modulus) * modulus ≤ rem := Nat.div_mul_le_self rem modulus
      have h1m : modulus ≤ (k + 1) * modulus := Nat.le_mul_of_pos_left modulus (Nat.succ_pos k)
      exact le_trans h1m (le_trans hmul hdiv_le)
    have ha2_lt : rem / 2 ^ 128 < 8 := by
      have h4m := ntt_4mod_lt_131
      have hlt8 : rem < 8 * 2 ^ 128 := lt_trans hrem (by simpa [show (2 : Nat) ^ 131 = 8 * 2 ^ 128 by decide] using h4m)
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt8)
    have hcodeC : CodeAt im (base + 4 * 161) bdLoopCondCode :=
      CodeAt.sub hc 161 10 (by decide)
    have hcodeS : CodeAt im (base + 4 * 171) bdLoopStepCode :=
      CodeAt.sub hc 171 5 (by decide)
    let u := bdLoopCondBlock.res.st.toState s (bdLoopCondBlock.res.pc.eval s + ((base + 4 * 161) - 0x1000#64))
    have hrunC : Steps im s 10 10 u :=
      symRun_reloc bdLoopCondBlock (by decide) hcodeC s hp (by simp [Result.obligs, bdLoopCondBlock.res, Oblig.all])
    have hrc1 := hconst.2.1
    have hrc3 := hconst.2.2.2.1
    let a0 := rem % 2 ^ 64
    let a1 := (rem / 2 ^ 64) % 2 ^ 64
    let a2 := rem / 2 ^ 128
    let t1W := W a0 + W correction
    let c0W := if t1W.ult (W correction) then 1#64 else 0#64
    let t6W := W a1 + c0W
    let c1W := if t6W.ult c0W then 1#64 else 0#64
    let b1W := if t6W.ult (W NTT_SUB1) then 1#64 else 0#64
    let u2W := W a2 + c1W + 18446744073709551615#64 - b1W
    have ⟨hu2_slt, hv_sum⟩ := bdLoop_cond_arith hge_mod ha2_lt
    have hupc : u.pc = base + 4 * 171 := by
      have hbr : bdLoopCondBlock.res.pc.eval s =
          if u2W.slt 0#64 then 0x1000#64 + 4 * 15 else 0x1000#64 + 4 * 10 := by
        simp only [bdLoopCondBlock.res, E.eval, CmpOp.eval, BinOp.eval, hx10, hx11, hx12, hrc1, hrc3]
        rfl
      dsimp only [u]
      rw [SymState.toState_pc, hbr, hu2_slt, if_neg Bool.false_ne_true]
      exact bv_reloc_off base _ _ _ rfl
    let v := bdLoopStepBlock.res.st.toState u (bdLoopStepBlock.res.pc.eval u + ((base + 4 * 171) - 0x1000#64))
    have hrunS : Steps im u 5 5 v :=
      symRun_reloc bdLoopStepBlock (by decide) hcodeS u hupc (by simp [Result.obligs, bdLoopStepBlock.res, Oblig.all])
    have hvpc : v.pc = base + 4 * 161 := by
      simp only [v, SymState.toState_pc, bdLoopStepBlock.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    have hru : RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x31] s u :=
      SymState.regsPreserved rfl s _
    have hrv : RegsPreserved [.x5, .x10, .x11, .x12] u v := SymState.regsPreserved rfl u _
    have hv_const : SynthConsts v :=
      ⟨(hrv _ (by decide)).trans ((hru _ (by decide)).trans hconst.1),
       (hrv _ (by decide)).trans ((hru _ (by decide)).trans hconst.2.1),
       (hrv _ (by decide)).trans ((hru _ (by decide)).trans hconst.2.2.1),
       (hrv _ (by decide)).trans ((hru _ (by decide)).trans hconst.2.2.2.1),
       (hrv _ (by decide)).trans ((hru _ (by decide)).trans hconst.2.2.2.2.1),
       (hrv _ (by decide)).trans ((hru _ (by decide)).trans hconst.2.2.2.2.2)⟩
    let rem' := rem - modulus
    have hdiv_orig : rem / modulus = k + 1 := hdiv
    have hdiv' : rem' / modulus = k := by
      rw [Nat.div_eq_sub_div ntt_mod_pos hge_mod] at hdiv
      exact Nat.add_right_cancel hdiv
    have hrem'_lt : rem' < 4 * modulus := by omega
    have hv_x5 : v.getReg .x5 = W (q + 1) := by
      have hu_x5 : u.getReg .x5 = W q := (hru .x5 (by decide)).trans hx5
      simp only [v, SymState.toState_getReg, bdLoopStepBlock.res, RegFile.get, E.eval, BinOp.eval, hu_x5]
      rw [← BitVec.ofNat_add]
    have hlimbs := limbs3_eq hv_sum
    have hv_x10 : v.getReg .x10 = W (rem' % 2 ^ 64) := by
      have hu6 : u.getReg .x6 = t1W := by
        simp only [u, SymState.toState_getReg, bdLoopCondBlock.res, RegFile.get, E.eval, BinOp.eval, hx10, hrc1]; rfl
      simp only [v, SymState.toState_getReg, bdLoopStepBlock.res, RegFile.get, E.eval, hu6]
      exact hlimbs.1
    have hv_x11 : v.getReg .x11 = W ((rem' / 2 ^ 64) % 2 ^ 64) := by
      have hu31 : u.getReg .x31 = t6W - W NTT_SUB1 := by
        simp only [u, SymState.toState_getReg, bdLoopCondBlock.res, RegFile.get, E.eval, BinOp.eval, hx10, hx11, hrc1, hrc3]; rfl
      simp only [v, SymState.toState_getReg, bdLoopStepBlock.res, RegFile.get, E.eval, hu31]
      exact hlimbs.2.1
    have hv_x12 : v.getReg .x12 = W (rem' / 2 ^ 128) := by
      have hu13 : u.getReg .x13 = u2W := by
        simp only [u, SymState.toState_getReg, bdLoopCondBlock.res, RegFile.get, E.eval, BinOp.eval, hx10, hx11, hx12, hrc1, hrc3]; rfl
      simp only [v, SymState.toState_getReg, bdLoopStepBlock.res, RegFile.get, E.eval, hu13]
      exact hlimbs.2.2
    have hq_next : q + 1 + rem' / modulus < 2 ^ 64 := by
      have hq64' := hq64
      rw [hdiv_orig] at hq64'
      rw [hdiv']
      omega
    obtain ⟨t, st_t, cyc_t, hst_t, hcyc_t, hsteps_t, htpc, htx5, htx10, htx11, htx12, htregs, htmem⟩ :=
      ih (by omega) v (q + 1) rem' hvpc hv_const hdiv' hrem'_lt hq_next hv_x5 hv_x10 hv_x11 hv_x12
    have hrem_mod : rem' % modulus = rem % modulus := by
      have h0 : rem = rem' + modulus := (Nat.sub_add_cancel hge_mod).symm
      rw [h0, Nat.add_mod_right]
    have hq_add : q + 1 + rem' / modulus = q + rem / modulus := by rw [hdiv_orig, hdiv']; omega
    have hsv : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x31] s v :=
      hru.trans hrv (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ hr => reg_mem_of_subset (by decide) hr)
    refine ⟨t, 10 + 5 + st_t, 10 + 5 + cyc_t, by omega, by omega,
      (hrunC.trans hrunS).trans hsteps_t, htpc, ?_, ?_, ?_, ?_,
      hsv.trans htregs (fun _ h => h) (fun _ h => h),
      fun a => (htmem a).trans ?_⟩
    · have h := htx5; rw [hq_add] at h; exact h
    · have h := htx10; rw [hrem_mod] at h; exact h
    · have h := htx11; rw [hrem_mod] at h; exact h
    · have h := htx12; rw [hrem_mod] at h; exact h
    · rw [SymState.memEq_of_nil (st := bdLoopStepBlock.res.st) rfl u _ a,
        SymState.memEq_of_nil (st := bdLoopCondBlock.res.st) rfl s _ a]

theorem barrett_divmod_run {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    (h4 : base.toNat % 4 = 0) (hb64 : base.toNat + 4 * 181 < 2 ^ 64)
    {s : MachineState} (hp : s.pc = base + 4 * 137) (hconst : SynthConsts s)
    (hra : (s.getReg .x1).toNat % 2 = 0)
    {r0 r1 r2 r3 : Nat} (hr0 : r0 < 2 ^ 64) (hr1 : r1 < 2 ^ 64) (hr2 : r2 < 2 ^ 64) (hr3 : r3 ≤ 1)
    (hR : r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 + 2 ^ 192 * r3 < modulus * 2 ^ 64)
    (ha0 : s.getReg .x10 = W r0) (ha1 : s.getReg .x11 = W r1)
    (ha2 : s.getReg .x12 = W r2) (ha3 : s.getReg .x13 = W r3) :
    let R := r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 + 2 ^ 192 * r3
    ∃ t steps cyc, steps ≤ 84 ∧ cyc ≤ 99 ∧
      Steps im s steps cyc t ∧ t.pc = s.getReg .x1 ∧
      t.getReg .x10 = W (R / modulus) ∧
      t.getReg .x11 = W ((R % modulus) % 2 ^ 64) ∧
      t.getReg .x12 = W (((R % modulus) / 2 ^ 64) % 2 ^ 64) ∧
      t.getReg .x13 = W ((R % modulus) / 2 ^ 128) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  intro R
  obtain ⟨u, hu_steps, hupc, hu5, hu10, hu11, hu12, huregs, humem⟩ :=
    bdPre_spec hc hp hconst hr0 hr1 hr2 hr3 hR ha0 ha1 ha2 ha3
  let q := (r2 * NTT_RECIP) / 2 ^ 64 + r3 * NTT_RECIP
  let rem := R - q * modulus
  have hm := barrett_divmod_math r0 r1 r2 r3 hr0 hr1 hr2 hr3 hR
  have hk_le : rem / modulus ≤ 3 :=
    Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm.2.1))
  have hR_eq : R = q * modulus + rem := (Nat.add_sub_cancel' hm.1).symm
  have hq_full : q + rem / modulus = R / modulus := by
    rw [hR_eq, Nat.add_comm (q * modulus), Nat.mul_comm q modulus,
      Nat.add_mul_div_left _ _ ntt_mod_pos, Nat.add_comm]
  have hrem_full : rem % modulus = R % modulus := by
    rw [hR_eq, Nat.add_comm (q * modulus), Nat.mul_comm q modulus, Nat.add_mul_mod_self_left]
  have hq_lt64 : q + rem / modulus < 2 ^ 64 := by
    rw [hq_full]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hR)
  have hu_const : SynthConsts u :=
    ⟨(huregs _ (by decide)).trans hconst.1, (huregs _ (by decide)).trans hconst.2.1,
     (huregs _ (by decide)).trans hconst.2.2.1, (huregs _ (by decide)).trans hconst.2.2.2.1,
     (huregs _ (by decide)).trans hconst.2.2.2.2.1, (huregs _ (by decide)).trans hconst.2.2.2.2.2⟩
  obtain ⟨v, st_l, cyc_l, hst_l, hcyc_l, hsteps_l, hvpc, hv5, hv10, hv11, hv12, hvregs, hvmem⟩ :=
    bdLoop_run hc (rem / modulus) hk_le u q rem hupc hu_const rfl hm.2.1 hq_lt64 hu5 hu10 hu11 hu12
  have hcodeR : CodeAt im (base + 4 * 176) bdRetPreCode :=
    CodeAt.sub hc 176 4 (by decide)
  let w := bdRetPreBlock.res.st.toState v (bdRetPreBlock.res.pc.eval v + ((base + 4 * 176) - 0x1000#64))
  have hrunR : Steps im v 4 4 w :=
    symRun_reloc bdRetPreBlock (by decide) hcodeR v hvpc (by simp [Result.obligs, bdRetPreBlock.res, Oblig.all])
  have hwpc : w.pc = base + 4 * 180 := by
    simp only [w, SymState.toState_pc, bdRetPreBlock.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hw_ret : Steps im w 1 1 (w.setPC (w.getReg .x1 &&& ~~~1#64)) := by
    have hret_code : CodeAt im (base + 4 * 180) [0x00008067#32] :=
      CodeAt.sub hc 180 1 (by decide)
    have hf : fetch im w = some (.base (.JALR .x0 .x1 0#12)) := by
      rw [CodeAt.fetch_at hret_code 0 0x00008067#32 rfl w (hwpc.trans (BitVec.add_zero _).symm)]; rfl
    exact Steps.of_jalr_reg hf
  have hregs_sv : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x31] s v :=
    huregs.trans hvregs (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ h => h)
  have hvw : RegsPreserved [.x10, .x11, .x12, .x13] v w := SymState.regsPreserved rfl v _
  have hregs_sw : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x31] s w :=
    hregs_sv.trans hvw (fun _ h => h) (fun _ hr => reg_mem_of_subset (by decide) hr)
  have hw_x1 : w.getReg .x1 = s.getReg .x1 := hregs_sw .x1 (by decide)
  have hpc_final : w.getReg .x1 &&& ~~~1#64 = s.getReg .x1 := by
    rw [hw_x1, even_and_not_one hra]
  refine ⟨w.setPC (w.getReg .x1 &&& ~~~1#64), 24 + st_l + 4 + 1, 39 + cyc_l + 4 + 1,
    by omega, by omega, ((hu_steps.trans hsteps_l).trans hrunR).trans hw_ret,
    hpc_final, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [MachineState.getReg_setPC, w, SymState.toState_getReg, bdRetPreBlock.res,
      RegFile.get, E.eval, hv5, hq_full]
  · simp only [MachineState.getReg_setPC, w, SymState.toState_getReg, bdRetPreBlock.res,
      RegFile.get, E.eval, hv10, hrem_full]
  · simp only [MachineState.getReg_setPC, w, SymState.toState_getReg, bdRetPreBlock.res,
      RegFile.get, E.eval, hv11, hrem_full]
  · simp only [MachineState.getReg_setPC, w, SymState.toState_getReg, bdRetPreBlock.res,
      RegFile.get, E.eval, hv12, hrem_full]
  · exact hregs_sw.trans (setPC_regsPreserved _ w _) (fun _ h => h) (fun _ h => h)
  · intro a
    rw [MachineState.getMem_setPC, SymState.memEq_of_nil rfl v _ a, hvmem a, humem a]

/-! ### 5. Modular Multiplication (`mulmod`) -/

theorem mulmodPre_math {a b : Nat} (ha : a < modulus) (hb : b < 2 ^ 128) (hbm : modulus * b < 2 ^ 256) :
    let a0 := a % 2 ^ 64
    let a1 := (a / 2 ^ 64) % 2 ^ 64
    let a2 := a / 2 ^ 128
    let b0 := b % 2 ^ 64
    let b1 := b / 2 ^ 64
    let m00l := W a0 * W b0
    let m00h := rv64_mulhu (W a0) (W b0)
    let m01l := W a0 * W b1
    let m01h := rv64_mulhu (W a0) (W b1)
    let m10l := W a1 * W b0
    let m10h := rv64_mulhu (W a1) (W b0)
    let m11l := W a1 * W b1
    let m11h := rv64_mulhu (W a1) (W b1)
    let s1a := m00h + m01l
    let c1a := if s1a.ult m01l then 1#64 else 0#64
    let s1 := s1a + m10l
    let c1b := if s1.ult m10l then 1#64 else 0#64
    let c1 := c1a + c1b
    let s2b := c1 + m10h
    let c2b := if s2b.ult m10h then 1#64 else 0#64
    let s2c := s2b + m01h
    let c2c := if s2c.ult m01h then 1#64 else 0#64
    let s2d := s2c + m11l
    let c2d := if s2d.ult m11l then 1#64 else 0#64
    let t2_b0 := (0#64 - W a2) &&& W b0
    let s2 := s2d + t2_b0
    let c2e := if s2.ult t2_b0 then 1#64 else 0#64
    let t2_b1 := (0#64 - W a2) &&& W b1
    let s3 := c2b + c2c + c2d + c2e + m11h + t2_b1
    m00l = W ((a * b) % 2 ^ 64) ∧
    s1 = W (((a * b) / 2 ^ 64) % 2 ^ 64) ∧
    s2 = W ((((a * b) / 2 ^ 64) / 2 ^ 64) % 2 ^ 64) ∧
    s3 = W (((a * b) / 2 ^ 64) / 2 ^ 128) := by
  intro a0 a1 a2 b0 b1 m00l m00h m01l m01h m10l m10h m11l m11h
    s1a c1a s1 c1b c1 s2b c2b s2c c2c s2d c2d t2_b0 s2 c2e t2_b1 s3
  have ha_lt_129 : a < 2 * 2 ^ 128 := lt_trans ha ntt_mod_lt_2_129
  have ha0_lt : a0 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have ha1_lt : a1 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have ha2_le : a2 ≤ 1 := by omega
  have hb0_lt : b0 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hb1_lt : b1 < 2 ^ 64 := by omega
  have hm00 : m00l.toNat + 2 ^ 64 * m00h.toNat = a0 * b0 := mul_wide_toNat ha0_lt hb0_lt
  have hm01 : m01l.toNat + 2 ^ 64 * m01h.toNat = a0 * b1 := mul_wide_toNat ha0_lt hb1_lt
  have hm10 : m10l.toNat + 2 ^ 64 * m10h.toNat = a1 * b0 := mul_wide_toNat ha1_lt hb0_lt
  have hm11 : m11l.toNat + 2 ^ 64 * m11h.toNat = a1 * b1 := mul_wide_toNat ha1_lt hb1_lt
  have hmask0 : t2_b0.toNat = a2 * b0 := by
    dsimp only [t2_b0]
    have hlt0 : a2 * b0 < 2 ^ 64 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha2_le with h | h <;> simp [h]
      exact hb0_lt
    rw [neg_bit_and ha2_le, bv_ofNat_toNat_of_lt hb0_lt, bv_ofNat_toNat_of_lt hlt0]
  have hmask1 : t2_b1.toNat = a2 * b1 := by
    dsimp only [t2_b1]
    have hlt1 : a2 * b1 < 2 ^ 64 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha2_le with h | h <;> simp [h]
      exact hb1_lt
    rw [neg_bit_and ha2_le, bv_ofNat_toNat_of_lt hb1_lt, bv_ofNat_toNat_of_lt hlt1]
  have hs1a := add_sltu_eq m00h m01l
  have hs1 := add_sltu_eq s1a m10l
  have hc1_nat : c1.toNat = c1a.toNat + c1b.toNat := by
    have h1 : c1a.toNat ≤ 1 := by
      dsimp only [c1a]; rw [sltu_carry_eq]; have := m00h.isLt; have := m01l.isLt; omega
    have h2 : c1b.toNat ≤ 1 := by
      dsimp only [c1b]; rw [sltu_carry_eq]; have := s1a.isLt; have := m10l.isLt; omega
    dsimp only [c1]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hs2b := add_sltu_eq c1 m10h
  have hs2c := add_sltu_eq s2b m01h
  have hs2d := add_sltu_eq s2c m11l
  have hs2 := add_sltu_eq s2d t2_b0
  have hsum_full : m00l.toNat + 2 ^ 64 * s1.toNat + 2 ^ 128 * s2.toNat +
      2 ^ 192 * (c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat + m11h.toNat + a2 * b1) = a * b := by
    have ha_eq : a = a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 := by dsimp only [a0, a1, a2]; omega
    have hb_eq : b = b0 + 2 ^ 64 * b1 := by dsimp only [b0, b1]; omega
    have hprod : (a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2) * (b0 + 2 ^ 64 * b1) =
        a0 * b0 + 2 ^ 64 * (a0 * b1 + a1 * b0) + 2 ^ 128 * (a1 * b1 + a2 * b0) + 2 ^ 192 * (a2 * b1) := by ring
    have heq_int : (m00l.toNat : Int) + 2 ^ 64 * s1.toNat + 2 ^ 128 * s2.toNat +
        2 ^ 192 * (c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat + m11h.toNat + a2 * b1) =
        (a0 : Int) * b0 + 2 ^ 64 * ((a0 : Int) * b1 + a1 * b0) +
        2 ^ 128 * ((a1 : Int) * b1 + a2 * b0) + 2 ^ 192 * ((a2 : Int) * b1) := by
      have hm00' : (m00l.toNat : Int) + 2 ^ 64 * m00h.toNat = (a0 : Int) * b0 := by exact_mod_cast hm00
      have hm01' : (m01l.toNat : Int) + 2 ^ 64 * m01h.toNat = (a0 : Int) * b1 := by exact_mod_cast hm01
      have hm10' : (m10l.toNat : Int) + 2 ^ 64 * m10h.toNat = (a1 : Int) * b0 := by exact_mod_cast hm10
      have hm11' : (m11l.toNat : Int) + 2 ^ 64 * m11h.toNat = (a1 : Int) * b1 := by exact_mod_cast hm11
      have hmask0' : (t2_b0.toNat : Int) = (a2 : Int) * b0 := by exact_mod_cast hmask0
      have hs1a' : (s1a.toNat : Int) + 2 ^ 64 * c1a.toNat = m00h.toNat + m01l.toNat := by exact_mod_cast hs1a
      have hs1' : (s1.toNat : Int) + 2 ^ 64 * c1b.toNat = s1a.toNat + m10l.toNat := by exact_mod_cast hs1
      have hc1' : (c1.toNat : Int) = c1a.toNat + c1b.toNat := by exact_mod_cast hc1_nat
      have hs2b' : (s2b.toNat : Int) + 2 ^ 64 * c2b.toNat = c1.toNat + m10h.toNat := by exact_mod_cast hs2b
      have hs2c' : (s2c.toNat : Int) + 2 ^ 64 * c2c.toNat = s2b.toNat + m01h.toNat := by exact_mod_cast hs2c
      have hs2d' : (s2d.toNat : Int) + 2 ^ 64 * c2d.toNat = s2c.toNat + m11l.toNat := by exact_mod_cast hs2d
      have hs2' : (s2.toNat : Int) + 2 ^ 64 * c2e.toNat = s2d.toNat + t2_b0.toNat := by exact_mod_cast hs2
      have h_s2 : (s2.toNat : Int) = (s2d.toNat : Int) + t2_b0.toNat - 2 ^ 64 * c2e.toNat := eq_sub_of_add_eq hs2'
      have h_s2d : (s2d.toNat : Int) = (s2c.toNat : Int) + m11l.toNat - 2 ^ 64 * c2d.toNat := eq_sub_of_add_eq hs2d'
      have h_s2c : (s2c.toNat : Int) = (s2b.toNat : Int) + m01h.toNat - 2 ^ 64 * c2c.toNat := eq_sub_of_add_eq hs2c'
      have h_s2b : (s2b.toNat : Int) = (c1.toNat : Int) + m10h.toNat - 2 ^ 64 * c2b.toNat := eq_sub_of_add_eq hs2b'
      have h_s1 : (s1.toNat : Int) = (s1a.toNat : Int) + m10l.toNat - 2 ^ 64 * c1b.toNat := eq_sub_of_add_eq hs1'
      have h_s1a : (s1a.toNat : Int) = (m00h.toNat : Int) + m01l.toNat - 2 ^ 64 * c1a.toNat := eq_sub_of_add_eq hs1a'
      have h_m00 : (m00l.toNat : Int) = (a0 : Int) * b0 - 2 ^ 64 * m00h.toNat := eq_sub_of_add_eq hm00'
      have h_m01 : (m01l.toNat : Int) = (a0 : Int) * b1 - 2 ^ 64 * m01h.toNat := eq_sub_of_add_eq hm01'
      have h_m10 : (m10l.toNat : Int) = (a1 : Int) * b0 - 2 ^ 64 * m10h.toNat := eq_sub_of_add_eq hm10'
      have h_m11 : (m11l.toNat : Int) = (a1 : Int) * b1 - 2 ^ 64 * m11h.toNat := eq_sub_of_add_eq hm11'
      rw [h_s2, h_s2d, h_s2c, h_s2b, hc1', h_s1, h_s1a, h_m00, h_m01, h_m10, h_m11, hmask0']
      ring
    have heq_cast : ((m00l.toNat + 2 ^ 64 * s1.toNat + 2 ^ 128 * s2.toNat +
        2 ^ 192 * (c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat + m11h.toNat + a2 * b1) : Nat) : Int) =
        ((a * b : Nat) : Int) := by
      rw [ha_eq, hb_eq, hprod]
      have hl : ((m00l.toNat + 2 ^ 64 * s1.toNat + 2 ^ 128 * s2.toNat +
          2 ^ 192 * (c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat + m11h.toNat + a2 * b1) : Nat) : Int) =
          (m00l.toNat : Int) + 2 ^ 64 * s1.toNat + 2 ^ 128 * s2.toNat +
          2 ^ 192 * (c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat + m11h.toNat + a2 * b1) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have hr : ((a0 * b0 + 2 ^ 64 * (a0 * b1 + a1 * b0) + 2 ^ 128 * (a1 * b1 + a2 * b0) +
          2 ^ 192 * (a2 * b1) : Nat) : Int) =
          (a0 : Int) * b0 + 2 ^ 64 * ((a0 : Int) * b1 + a1 * b0) +
          2 ^ 128 * ((a1 : Int) * b1 + a2 * b0) + 2 ^ 192 * ((a2 : Int) * b1) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      rw [hl, hr]; exact heq_int
    exact Int.ofNat.inj heq_cast
  have hab_256 : a * b < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_of_lt ha)) hbm
  have hm00l_lt := m00l.isLt
  have hs1_lt := s1.isLt
  have hs2_lt := s2.isLt
  have hH_eq : s1.toNat + 2 ^ 64 * s2.toNat +
      2 ^ 128 * (c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat + m11h.toNat + a2 * b1) = (a * b) / 2 ^ 64 := by
    have hdiv := Nat.div_add_mod (a * b) (2 ^ 64)
    have hsum2 : m00l.toNat + 2 ^ 64 * (s1.toNat + 2 ^ 64 * s2.toNat +
        2 ^ 128 * (c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat + m11h.toNat + a2 * b1)) = a * b := by
      calc m00l.toNat + 2 ^ 64 * (s1.toNat + 2 ^ 64 * s2.toNat +
            2 ^ 128 * (c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat + m11h.toNat + a2 * b1))
          = m00l.toNat + 2 ^ 64 * s1.toNat + 2 ^ 128 * s2.toNat +
            2 ^ 192 * (c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat + m11h.toNat + a2 * b1) := by ring
        _ = a * b := hsum_full
    omega
  have hH_lt192 : (a * b) / 2 ^ 64 < 2 ^ 192 :=
    Nat.div_lt_of_lt_mul (by rw [show (2 : Nat) ^ 64 * 2 ^ 192 = 2 ^ 256 by decide]; exact hab_256)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), ← hsum_full]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), ← hH_eq]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by decide)), ← hH_eq]
    omega
  · apply BitVec.eq_of_toNat_eq
    have hp3_lt : ((a * b) / 2 ^ 64) / 2 ^ 128 < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (by rw [show (2 : Nat) ^ 128 * 2 ^ 64 = 2 ^ 192 by decide]; exact hH_lt192)
    rw [bv_ofNat_toNat_of_lt hp3_lt, ← hH_eq]
    have hs3_sum : c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat + m11h.toNat + a2 * b1 =
        (s1.toNat + 2 ^ 64 * s2.toNat + 2 ^ 128 * (c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat + m11h.toNat + a2 * b1)) / 2 ^ 128 := by
      omega
    have hs3_lt : c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat + m11h.toNat + a2 * b1 < 2 ^ 64 := by
      rw [hH_eq] at hs3_sum; omega
    dsimp only [s3]
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hmask1]
    have hc2b_lt : c2b.toNat ≤ 1 := by dsimp only [c2b]; rw [sltu_carry_eq]; have := c1.isLt; have := m10h.isLt; omega
    have hc2c_lt : c2c.toNat ≤ 1 := by dsimp only [c2c]; rw [sltu_carry_eq]; have := s2b.isLt; have := m01h.isLt; omega
    have hc2d_lt : c2d.toNat ≤ 1 := by dsimp only [c2d]; rw [sltu_carry_eq]; have := s2c.isLt; have := m11l.isLt; omega
    have hc2e_lt : c2e.toNat ≤ 1 := by dsimp only [c2e]; rw [sltu_carry_eq]; have := s2d.isLt; have := t2_b0.isLt; omega
    have hm11h_lt := m11h.isLt
    have hm1 : c2b.toNat + c2c.toNat < 2 ^ 64 := by omega
    have hm2 : c2b.toNat + c2c.toNat + c2d.toNat < 2 ^ 64 := by omega
    have hm3 : c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat < 2 ^ 64 := by omega
    have hm4 : c2b.toNat + c2c.toNat + c2d.toNat + c2e.toNat + m11h.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hm3, Nat.mod_eq_of_lt hm4,
      Nat.mod_eq_of_lt hs3_lt]
    exact hs3_sum

theorem mulmod_run {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    (h4 : base.toNat % 4 = 0) (hb64 : base.toNat + 4 * 181 < 2 ^ 64)
    {s : MachineState} (hp : s.pc = base + 4 * 97) (hconst : SynthConsts s)
    (hra : (s.getReg .x1).toNat % 2 = 0)
    {a b : Nat} (ha : a < modulus) (hb : b < 2 ^ 128) (hbm : modulus * b < 2 ^ 256)
    (ha0 : s.getReg .x10 = W (a % 2 ^ 64))
    (ha1 : s.getReg .x11 = W ((a / 2 ^ 64) % 2 ^ 64))
    (ha2 : s.getReg .x12 = W (a / 2 ^ 128))
    (ha3 : s.getReg .x13 = W (b % 2 ^ 64))
    (ha4 : s.getReg .x14 = W (b / 2 ^ 64)) :
    let res := (a * b) % modulus
    ∃ t steps cyc, steps ≤ 208 ∧ cyc ≤ 262 ∧
      Steps im s steps cyc t ∧ t.pc = s.getReg .x1 ∧
      t.getReg .x10 = W (res % 2 ^ 64) ∧
      t.getReg .x11 = W ((res / 2 ^ 64) % 2 ^ 64) ∧
      t.getReg .x12 = W (res / 2 ^ 128) ∧
      RegsPreserved [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x31] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  intro res
  have hab_lt : a * b < modulus * 2 ^ 128 := by
    cases b with
    | zero => rw [Nat.mul_zero]; exact Nat.mul_pos ntt_mod_pos (by decide)
    | succ b' =>
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha (Nat.succ_pos b'))
        (Nat.mul_le_mul_left modulus (Nat.le_of_lt hb))
  have hab_div64 : (a * b) / 2 ^ 64 < modulus * 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by calc a * b < modulus * 2 ^ 128 := hab_lt
      _ = 2 ^ 64 * (modulus * 2 ^ 64) := by ring)
  have hp3_lt64 : ((a * b) / 2 ^ 64) / 2 ^ 128 < 2 ^ 64 := by
    have hab_256 : a * b < 2 ^ 256 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_of_lt ha)) hbm
    have hdiv64_192 : (a * b) / 2 ^ 64 < 2 ^ 192 :=
      Nat.div_lt_of_lt_mul (by rw [show (2 : Nat) ^ 64 * 2 ^ 192 = 2 ^ 256 by decide]; exact hab_256)
    exact Nat.div_lt_of_lt_mul (by rw [show (2 : Nat) ^ 128 * 2 ^ 64 = 2 ^ 192 by decide]; exact hdiv64_192)
  let a0 := a % 2 ^ 64
  let a1 := (a / 2 ^ 64) % 2 ^ 64
  let a2 := a / 2 ^ 128
  let b0 := b % 2 ^ 64
  let b1 := b / 2 ^ 64
  let m00l := W a0 * W b0
  let m00h := rv64_mulhu (W a0) (W b0)
  let m01l := W a0 * W b1
  let m01h := rv64_mulhu (W a0) (W b1)
  let m10l := W a1 * W b0
  let m10h := rv64_mulhu (W a1) (W b0)
  let m11l := W a1 * W b1
  let m11h := rv64_mulhu (W a1) (W b1)
  let s1a := m00h + m01l
  let c1a := if s1a.ult m01l then 1#64 else 0#64
  let s1 := s1a + m10l
  let c1b := if s1.ult m10l then 1#64 else 0#64
  let c1 := c1a + c1b
  let s2b := c1 + m10h
  let c2b := if s2b.ult m10h then 1#64 else 0#64
  let s2c := s2b + m01h
  let c2c := if s2c.ult m01h then 1#64 else 0#64
  let s2d := s2c + m11l
  let c2d := if s2d.ult m11l then 1#64 else 0#64
  let t2_b0 := (0#64 - W a2) &&& W b0
  let s2 := s2d + t2_b0
  let c2e := if s2.ult t2_b0 then 1#64 else 0#64
  let t2_b1 := (0#64 - W a2) &&& W b1
  let s3 := c2b + c2c + c2d + c2e + m11h + t2_b1
  have hcodeP1 : CodeAt im (base + 4 * 97) mulmodPre1Code := CodeAt.sub hc 97 6 (by decide)
  let m1 := mulmodPre1Block.res.st.toState s (mulmodPre1Block.res.pc.eval s + ((base + 4 * 97) - 0x1000#64))
  have hrunP1 : Steps im s 6 21 m1 :=
    symRun_reloc mulmodPre1Block (by decide) hcodeP1 s hp (by simp [Result.obligs, mulmodPre1Block.res, Oblig.all])
  have hm1_pc : m1.pc = base + 4 * 103 := by
    simp only [m1, SymState.toState_pc, mulmodPre1Block.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hpresP1 : RegsPreserved [.x3, .x4, .x5, .x6, .x7, .x31] s m1 := SymState.regsPreserved (st := mulmodPre1Block.res.st) rfl s _
  have hm1_mem : ∀ p, m1.getMem p = s.getMem p := SymState.memEq_of_nil (st := mulmodPre1Block.res.st) rfl s _
  have hm1_3 : m1.getReg .x3 = s.getReg .x1 := by
    simp only [m1, SymState.toState_getReg, mulmodPre1Block.res, RegFile.get, E.eval]
  have hm1_4 : m1.getReg .x4 = m00l := by
    simp only [m1, SymState.toState_getReg, mulmodPre1Block.res, RegFile.get, E.eval, BinOp.eval, ha0, ha3]; rfl
  have hm1_5 : m1.getReg .x5 = m00h := by
    simp only [m1, SymState.toState_getReg, mulmodPre1Block.res, RegFile.get, E.eval, BinOp.eval, ha0, ha3]; rfl
  have hm1_6 : m1.getReg .x6 = m01l := by
    simp only [m1, SymState.toState_getReg, mulmodPre1Block.res, RegFile.get, E.eval, BinOp.eval, ha0, ha4]; rfl
  have hm1_7 : m1.getReg .x7 = m01h := by
    simp only [m1, SymState.toState_getReg, mulmodPre1Block.res, RegFile.get, E.eval, BinOp.eval, ha0, ha4]; rfl
  have hm1_31 : m1.getReg .x31 = m10l := by
    simp only [m1, SymState.toState_getReg, mulmodPre1Block.res, RegFile.get, E.eval, BinOp.eval, ha1, ha3]; rfl
  have hm1_11 : m1.getReg .x11 = W a1 := (hpresP1 .x11 (by decide)).trans ha1
  have hm1_12 : m1.getReg .x12 = W a2 := (hpresP1 .x12 (by decide)).trans ha2
  have hm1_13 : m1.getReg .x13 = W b0 := (hpresP1 .x13 (by decide)).trans ha3
  have hm1_14 : m1.getReg .x14 = W b1 := (hpresP1 .x14 (by decide)).trans ha4
  have hcodeP2 : CodeAt im (base + 4 * 103) mulmodPre2Code := CodeAt.sub hc 103 5 (by decide)
  let m2 := mulmodPre2Block.res.st.toState m1 (mulmodPre2Block.res.pc.eval m1 + ((base + 4 * 103) - 0x1000#64))
  have hrunP2 : Steps im m1 5 5 m2 :=
    symRun_reloc mulmodPre2Block (by decide) hcodeP2 m1 hm1_pc (by simp [Result.obligs, mulmodPre2Block.res, Oblig.all])
  have hm2_pc : m2.pc = base + 4 * 108 := by
    simp only [m2, SymState.toState_pc, mulmodPre2Block.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hpresP2 : RegsPreserved [.x5, .x6, .x31] m1 m2 := SymState.regsPreserved (st := mulmodPre2Block.res.st) rfl m1 _
  have hm2_mem : ∀ p, m2.getMem p = m1.getMem p := SymState.memEq_of_nil (st := mulmodPre2Block.res.st) rfl m1 _
  have hm2_5 : m2.getReg .x5 = s1 := by
    simp only [m2, SymState.toState_getReg, mulmodPre2Block.res, RegFile.get, E.eval, BinOp.eval,
      hm1_5, hm1_6, hm1_31]; rfl
  have hm2_6 : m2.getReg .x6 = c1 := by
    simp only [m2, SymState.toState_getReg, mulmodPre2Block.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval,
      hm1_5, hm1_6, hm1_31]; rfl
  have hcodeP3 : CodeAt im (base + 4 * 108) mulmodPre3Code := CodeAt.sub hc 108 6 (by decide)
  let m3 := mulmodPre3Block.res.st.toState m2 (mulmodPre3Block.res.pc.eval m2 + ((base + 4 * 108) - 0x1000#64))
  have hrunP3 : Steps im m2 6 9 m3 :=
    symRun_reloc mulmodPre3Block (by decide) hcodeP3 m2 hm2_pc (by simp [Result.obligs, mulmodPre3Block.res, Oblig.all])
  have hm3_pc : m3.pc = base + 4 * 114 := by
    simp only [m3, SymState.toState_pc, mulmodPre3Block.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hpresP3 : RegsPreserved [.x6, .x7, .x10, .x31] m2 m3 := SymState.regsPreserved (st := mulmodPre3Block.res.st) rfl m2 _
  have hm3_mem : ∀ p, m3.getMem p = m2.getMem p := SymState.memEq_of_nil (st := mulmodPre3Block.res.st) rfl m2 _
  have hm2_7 : m2.getReg .x7 = m01h := (hpresP2 .x7 (by decide)).trans hm1_7
  have hm2_11 : m2.getReg .x11 = W a1 := (hpresP2 .x11 (by decide)).trans hm1_11
  have hm2_13 : m2.getReg .x13 = W b0 := (hpresP2 .x13 (by decide)).trans hm1_13
  have hm3_6 : m3.getReg .x6 = s2c := by
    simp only [m3, SymState.toState_getReg, mulmodPre3Block.res, RegFile.get, E.eval, BinOp.eval,
      hm2_6, hm2_7, hm2_11, hm2_13]; rfl
  have hm3_10 : m3.getReg .x10 = c2b + c2c := by
    simp only [m3, SymState.toState_getReg, mulmodPre3Block.res, RegFile.get, E.eval, BinOp.eval,
      hm2_6, hm2_7, hm2_11, hm2_13]; rfl
  have hcodeP4 : CodeAt im (base + 4 * 114) mulmodPre4Code := CodeAt.sub hc 114 4 (by decide)
  let m4 := mulmodPre4Block.res.st.toState m3 (mulmodPre4Block.res.pc.eval m3 + ((base + 4 * 114) - 0x1000#64))
  have hrunP4 : Steps im m3 4 7 m4 :=
    symRun_reloc mulmodPre4Block (by decide) hcodeP4 m3 hm3_pc (by simp [Result.obligs, mulmodPre4Block.res, Oblig.all])
  have hm4_pc : m4.pc = base + 4 * 118 := by
    simp only [m4, SymState.toState_pc, mulmodPre4Block.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hpresP4 : RegsPreserved [.x6, .x7, .x10] m3 m4 := SymState.regsPreserved (st := mulmodPre4Block.res.st) rfl m3 _
  have hm4_mem : ∀ p, m4.getMem p = m3.getMem p := SymState.memEq_of_nil (st := mulmodPre4Block.res.st) rfl m3 _
  have hm3_11 : m3.getReg .x11 = W a1 := (hpresP3 .x11 (by decide)).trans hm2_11
  have hm3_14 : m3.getReg .x14 = W b1 := (hpresP3 .x14 (by decide)).trans ((hpresP2 .x14 (by decide)).trans hm1_14)
  have hm4_6 : m4.getReg .x6 = s2d := by
    simp only [m4, SymState.toState_getReg, mulmodPre4Block.res, RegFile.get, E.eval, BinOp.eval,
      hm3_6, hm3_11, hm3_14]; rfl
  have hm4_10 : m4.getReg .x10 = c2b + c2c + c2d := by
    simp only [m4, SymState.toState_getReg, mulmodPre4Block.res, RegFile.get, E.eval, BinOp.eval,
      hm3_6, hm3_10, hm3_11, hm3_14]; rfl
  have hcodeP5 : CodeAt im (base + 4 * 118) mulmodPre5Code := CodeAt.sub hc 118 5 (by decide)
  let m5 := mulmodPre5Block.res.st.toState m4 (mulmodPre5Block.res.pc.eval m4 + ((base + 4 * 118) - 0x1000#64))
  have hrunP5 : Steps im m4 5 5 m5 :=
    symRun_reloc mulmodPre5Block (by decide) hcodeP5 m4 hm4_pc (by simp [Result.obligs, mulmodPre5Block.res, Oblig.all])
  have hm5_pc : m5.pc = base + 4 * 123 := by
    simp only [m5, SymState.toState_pc, mulmodPre5Block.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hpresP5 : RegsPreserved [.x6, .x7, .x10, .x31] m4 m5 := SymState.regsPreserved (st := mulmodPre5Block.res.st) rfl m4 _
  have hm5_mem : ∀ p, m5.getMem p = m4.getMem p := SymState.memEq_of_nil (st := mulmodPre5Block.res.st) rfl m4 _
  have hm4_12 : m4.getReg .x12 = W a2 :=
    (hpresP4 .x12 (by decide)).trans ((hpresP3 .x12 (by decide)).trans ((hpresP2 .x12 (by decide)).trans hm1_12))
  have hm4_13 : m4.getReg .x13 = W b0 := (hpresP4 .x13 (by decide)).trans ((hpresP3 .x13 (by decide)).trans hm2_13)
  have hm5_31 : m5.getReg .x31 = 0#64 - W a2 := by
    simp only [m5, SymState.toState_getReg, mulmodPre5Block.res, RegFile.get, E.eval, BinOp.eval, hm4_12]
  have hm5_6 : m5.getReg .x6 = s2 := by
    simp only [m5, SymState.toState_getReg, mulmodPre5Block.res, RegFile.get, E.eval, BinOp.eval,
      hm4_6, hm4_12, hm4_13]; rfl
  have hm5_10 : m5.getReg .x10 = c2b + c2c + c2d + c2e := by
    simp only [m5, SymState.toState_getReg, mulmodPre5Block.res, RegFile.get, E.eval, BinOp.eval,
      hm4_6, hm4_10, hm4_12, hm4_13]; rfl
  have hcodeP6 : CodeAt im (base + 4 * 123) mulmodPre6Code := CodeAt.sub hc 123 7 (by decide)
  let u1 := mulmodPre6Block.res.st.toState m5 (mulmodPre6Block.res.pc.eval m5 + ((base + 4 * 123) - 0x1000#64))
  have hrunP6 : Steps im m5 7 10 u1 :=
    symRun_reloc mulmodPre6Block (by decide) hcodeP6 m5 hm5_pc (by simp [Result.obligs, mulmodPre6Block.res, Oblig.all])
  have hrun1 : Steps im s 33 57 u1 :=
    ((((hrunP1.trans hrunP2).trans hrunP3).trans hrunP4).trans hrunP5).trans hrunP6
  have hu1_pc : u1.pc = base + 4 * 130 := by
    simp only [u1, SymState.toState_pc, mulmodPre6Block.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hpresP6 : RegsPreserved [.x7, .x10, .x11, .x12, .x13, .x31] m5 u1 := SymState.regsPreserved (st := mulmodPre6Block.res.st) rfl m5 _
  have hu1_mem : ∀ p, u1.getMem p = m5.getMem p := SymState.memEq_of_nil (st := mulmodPre6Block.res.st) rfl m5 _
  have hu1_pres : RegsPreserved [.x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x31] s u1 := fun _ hr =>
    (hpresP6 _ (reg_not_mem_of_subset (by decide) hr)).trans
      ((hpresP5 _ (reg_not_mem_of_subset (by decide) hr)).trans
        ((hpresP4 _ (reg_not_mem_of_subset (by decide) hr)).trans
          ((hpresP3 _ (reg_not_mem_of_subset (by decide) hr)).trans
            ((hpresP2 _ (reg_not_mem_of_subset (by decide) hr)).trans
              (hpresP1 _ (reg_not_mem_of_subset (by decide) hr))))))
  have hm5_3 : m5.getReg .x3 = s.getReg .x1 :=
    (hpresP5 .x3 (by decide)).trans ((hpresP4 .x3 (by decide)).trans ((hpresP3 .x3 (by decide)).trans
      ((hpresP2 .x3 (by decide)).trans hm1_3)))
  have hm5_4 : m5.getReg .x4 = m00l :=
    (hpresP5 .x4 (by decide)).trans ((hpresP4 .x4 (by decide)).trans ((hpresP3 .x4 (by decide)).trans
      ((hpresP2 .x4 (by decide)).trans hm1_4)))
  have hm5_5 : m5.getReg .x5 = s1 :=
    (hpresP5 .x5 (by decide)).trans ((hpresP4 .x5 (by decide)).trans ((hpresP3 .x5 (by decide)).trans hm2_5))
  have hm5_11 : m5.getReg .x11 = W a1 := (hpresP5 .x11 (by decide)).trans ((hpresP4 .x11 (by decide)).trans hm3_11)
  have hm5_14 : m5.getReg .x14 = W b1 := (hpresP5 .x14 (by decide)).trans ((hpresP4 .x14 (by decide)).trans hm3_14)
  let p0 := (a * b) % 2 ^ 64
  let H_all := (a * b) / 2 ^ 64
  let p1 := H_all % 2 ^ 64
  let p2 := (H_all / 2 ^ 64) % 2 ^ 64
  let p3 := H_all / 2 ^ 128
  have hmath := mulmodPre_math ha hb hbm
  have hu1_regs : u1.getReg .x3 = s.getReg .x1 ∧ u1.getReg .x4 = W p0 ∧
      u1.getReg .x10 = W p1 ∧ u1.getReg .x11 = W p2 ∧ u1.getReg .x12 = W p3 ∧
      u1.getReg .x13 = 0#64 := by
    refine ⟨(hpresP6 .x3 (by decide)).trans hm5_3,
      ((hpresP6 .x4 (by decide)).trans hm5_4).trans hmath.1,
      ?_, ?_, ?_, ?_⟩
    · simp only [u1, SymState.toState_getReg, mulmodPre6Block.res, RegFile.get, E.eval, hm5_5]
      exact hmath.2.1
    · simp only [u1, SymState.toState_getReg, mulmodPre6Block.res, RegFile.get, E.eval, hm5_6]
      exact hmath.2.2.1
    · simp only [u1, SymState.toState_getReg, mulmodPre6Block.res, RegFile.get, E.eval, BinOp.eval,
        hm5_10, hm5_11, hm5_14, hm5_31]
      exact hmath.2.2.2
    · simp only [u1, SymState.toState_getReg, mulmodPre6Block.res, RegFile.get, E.eval]
  -- Step 2: jal ra, barrett_divmod at word 130 -> word 137
  have hcodeJ1 : CodeAt im (base + 4 * 130) [0x01c000ef#32] :=
    CodeAt.sub hc 130 1 (by decide)
  have hfetchJ1 : fetch im u1 = some (.base (.JAL .x1 28#21)) := by
    rw [CodeAt.fetch_at hcodeJ1 0 0x01c000ef#32 rfl u1 (hu1_pc.trans (BitVec.add_zero _).symm)]; rfl
  let u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 28#21)
  have hrunJ1 : Steps im u1 1 1 u2 := Steps.of_jal_reg hfetchJ1
  have hu2_pc : u2.pc = base + 4 * 137 := by
    dsimp only [u2]; change (u1.pc + signExtend21 28#21) = _; rw [hu1_pc, BitVec.add_assoc]; rfl
  have hu2_ra : u2.getReg .x1 = base + 4 * 131 := by
    dsimp only [u2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1_pc, BitVec.add_assoc]; rfl
  have hu1_const : SynthConsts u1 :=
    ⟨(hu1_pres _ (by decide)).trans hconst.1, (hu1_pres _ (by decide)).trans hconst.2.1,
     (hu1_pres _ (by decide)).trans hconst.2.2.1, (hu1_pres _ (by decide)).trans hconst.2.2.2.1,
     (hu1_pres _ (by decide)).trans hconst.2.2.2.2.1, (hu1_pres _ (by decide)).trans hconst.2.2.2.2.2⟩
  have hu2_const : SynthConsts u2 :=
    ⟨(jal_getReg_ne _ _ _ (by decide)).trans hu1_const.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu1_const.2.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu1_const.2.2.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu1_const.2.2.2.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu1_const.2.2.2.2.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu1_const.2.2.2.2.2⟩
  have hu2_ra_even : (u2.getReg .x1).toNat % 2 = 0 := by
    rw [hu2_ra]; exact base_add_4k_even h4 131 (by omega)
  have hH_sum : p1 + 2 ^ 64 * p2 + 2 ^ 128 * p3 + 2 ^ 192 * 0 = H_all := by
    have h0 : H_all = H_all % 2 ^ 64 + 2 ^ 64 * ((H_all / 2 ^ 64) % 2 ^ 64 + 2 ^ 64 * (H_all / 2 ^ 128)) := by
      generalize H_all = n; omega
    change p1 + 2 ^ 64 * p2 + 2 ^ 128 * p3 + 2 ^ 192 * 0 = H_all
    conv_rhs => rw [h0]
    dsimp only [p1, p2, p3]; ring
  obtain ⟨u3, st_bd1, cyc_bd1, hst_bd1, hcyc_bd1, hrun_bd1, hu3_pc, _, hu3_11, hu3_12, hu3_13, hu3_regs, hu3_mem⟩ :=
    barrett_divmod_run hc h4 hb64 hu2_pc hu2_const hu2_ra_even
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      hp3_lt64 (by decide)
      (by rw [hH_sum]; exact hab_div64)
      ((jal_getReg_ne _ _ _ (by decide)).trans hu1_regs.2.2.1)
      ((jal_getReg_ne _ _ _ (by decide)).trans hu1_regs.2.2.2.1)
      ((jal_getReg_ne _ _ _ (by decide)).trans hu1_regs.2.2.2.2.1)
      ((jal_getReg_ne _ _ _ (by decide)).trans hu1_regs.2.2.2.2.2)
  rw [hH_sum] at hu3_11 hu3_12 hu3_13
  rw [hu2_ra] at hu3_pc
  -- Step 3: word 131 mv a0, tp; word 132 jal ra, barrett_divmod
  have hcodeMid : CodeAt im (base + 4 * 131) mulmodMidCode :=
    CodeAt.sub hc 131 1 (by decide)
  let u4 := mulmodMidBlock.res.st.toState u3 (mulmodMidBlock.res.pc.eval u3 + ((base + 4 * 131) - 0x1000#64))
  have hrunMid : Steps im u3 1 1 u4 :=
    symRun_reloc mulmodMidBlock (by decide) hcodeMid u3 hu3_pc (by simp [Result.obligs, mulmodMidBlock.res, Oblig.all])
  have hu4_pc : u4.pc = base + 4 * 132 := by
    simp only [u4, SymState.toState_pc, mulmodMidBlock.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hcodeJ2 : CodeAt im (base + 4 * 132) [0x014000ef#32] :=
    CodeAt.sub hc 132 1 (by decide)
  have hfetchJ2 : fetch im u4 = some (.base (.JAL .x1 20#21)) := by
    rw [CodeAt.fetch_at hcodeJ2 0 0x014000ef#32 rfl u4 (hu4_pc.trans (BitVec.add_zero _).symm)]; rfl
  let u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 20#21)
  have hrunJ2 : Steps im u4 1 1 u5 := Steps.of_jal_reg hfetchJ2
  have hu5_pc : u5.pc = base + 4 * 137 := by
    dsimp only [u5]; change (u4.pc + signExtend21 20#21) = _; rw [hu4_pc, BitVec.add_assoc]; rfl
  have hu5_ra : u5.getReg .x1 = base + 4 * 133 := by
    dsimp only [u5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4_pc, BitVec.add_assoc]; rfl
  let H := H_all % modulus
  have hH_lt : H < modulus := Nat.mod_lt _ ntt_mod_pos
  have hH_lt_129 : H < 2 * 2 ^ 128 := lt_trans hH_lt ntt_mod_lt_2_129
  let R2 := p0 + 2 ^ 64 * H
  have hR2_lt : R2 < modulus * 2 ^ 64 := by
    have hp0_lt : p0 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have hcalc : p0 + 2 ^ 64 * H < 2 ^ 64 + 2 ^ 64 * H := Nat.add_lt_add_right hp0_lt _
    have hfac : 2 ^ 64 + 2 ^ 64 * H = 2 ^ 64 * (H + 1) := by ring
    have hmul : 2 ^ 64 * (H + 1) ≤ 2 ^ 64 * modulus := Nat.mul_le_mul_left _ hH_lt
    calc R2 = p0 + 2 ^ 64 * H := rfl
      _ < 2 ^ 64 * (H + 1) := hfac ▸ hcalc
      _ ≤ 2 ^ 64 * modulus := hmul
      _ = modulus * 2 ^ 64 := Nat.mul_comm _ _
  have hR2_mod : R2 % modulus = res := by
    have heq : a * b = p0 + 2 ^ 64 * H_all := (Nat.mod_add_div (a * b) (2 ^ 64)).symm
    dsimp only [res, R2, H]
    rw [heq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have hR2_parts : p0 + 2 ^ 64 * (H % 2 ^ 64) + 2 ^ 128 * ((H / 2 ^ 64) % 2 ^ 64) + 2 ^ 192 * (H / 2 ^ 128) = R2 := by
    have h0 : H = H % 2 ^ 64 + 2 ^ 64 * ((H / 2 ^ 64) % 2 ^ 64 + 2 ^ 64 * (H / 2 ^ 128)) := by
      generalize H = n; omega
    change p0 + 2 ^ 64 * (H % 2 ^ 64) + 2 ^ 128 * ((H / 2 ^ 64) % 2 ^ 64) + 2 ^ 192 * (H / 2 ^ 128) = p0 + 2 ^ 64 * H
    conv_rhs => rw [h0]
    ring
  have hu3_const : SynthConsts u3 :=
    ⟨(hu3_regs _ (by decide)).trans hu2_const.1, (hu3_regs _ (by decide)).trans hu2_const.2.1,
     (hu3_regs _ (by decide)).trans hu2_const.2.2.1, (hu3_regs _ (by decide)).trans hu2_const.2.2.2.1,
     (hu3_regs _ (by decide)).trans hu2_const.2.2.2.2.1, (hu3_regs _ (by decide)).trans hu2_const.2.2.2.2.2⟩
  have hu4_pres : RegsPreserved [.x10] u3 u4 := SymState.regsPreserved rfl u3 _
  have hu4_const : SynthConsts u4 :=
    ⟨(hu4_pres _ (by decide)).trans hu3_const.1, (hu4_pres _ (by decide)).trans hu3_const.2.1,
     (hu4_pres _ (by decide)).trans hu3_const.2.2.1, (hu4_pres _ (by decide)).trans hu3_const.2.2.2.1,
     (hu4_pres _ (by decide)).trans hu3_const.2.2.2.2.1, (hu4_pres _ (by decide)).trans hu3_const.2.2.2.2.2⟩
  have hu5_const : SynthConsts u5 :=
    ⟨(jal_getReg_ne _ _ _ (by decide)).trans hu4_const.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu4_const.2.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu4_const.2.2.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu4_const.2.2.2.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu4_const.2.2.2.2.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu4_const.2.2.2.2.2⟩
  have hu4_x10 : u4.getReg .x10 = W p0 := by
    have hu3_x4 : u3.getReg .x4 = W p0 :=
      (hu3_regs .x4 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans hu1_regs.2.1)
    simp only [u4, SymState.toState_getReg, mulmodMidBlock.res, RegFile.get, E.eval, hu3_x4]
  have hu5_ra_even : (u5.getReg .x1).toNat % 2 = 0 := by
    rw [hu5_ra]; exact base_add_4k_even h4 133 (by omega)
  obtain ⟨u6, st_bd2, cyc_bd2, hst_bd2, hcyc_bd2, hrun_bd2, hu6_pc, _, hu6_11, hu6_12, hu6_13, hu6_regs, hu6_mem⟩ :=
    barrett_divmod_run hc h4 hb64 hu5_pc hu5_const hu5_ra_even
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (by omega)
      (by rw [hR2_parts]; exact hR2_lt)
      ((jal_getReg_ne _ _ _ (by decide)).trans hu4_x10)
      ((jal_getReg_ne _ _ _ (by decide)).trans ((hu4_pres _ (by decide)).trans hu3_11))
      ((jal_getReg_ne _ _ _ (by decide)).trans ((hu4_pres _ (by decide)).trans hu3_12))
      ((jal_getReg_ne _ _ _ (by decide)).trans ((hu4_pres _ (by decide)).trans hu3_13))
  rw [hR2_parts, hR2_mod] at hu6_11 hu6_12 hu6_13
  rw [hu5_ra] at hu6_pc
  -- Step 4: mulmodPost (words 133..135) + jalr x0, gp, 0 (word 136)
  have hcodePost : CodeAt im (base + 4 * 133) mulmodPostCode :=
    CodeAt.sub hc 133 3 (by decide)
  let u7 := mulmodPostBlock.res.st.toState u6 (mulmodPostBlock.res.pc.eval u6 + ((base + 4 * 133) - 0x1000#64))
  have hrunPost : Steps im u6 3 3 u7 :=
    symRun_reloc mulmodPostBlock (by decide) hcodePost u6 hu6_pc (by simp [Result.obligs, mulmodPostBlock.res, Oblig.all])
  have hu7_pc : u7.pc = base + 4 * 136 := by
    simp only [u7, SymState.toState_pc, mulmodPostBlock.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hcodeRet : CodeAt im (base + 4 * 136) [0x00018067#32] :=
    CodeAt.sub hc 136 1 (by decide)
  have hfetchRet : fetch im u7 = some (.base (.JALR .x0 .x3 0#12)) := by
    rw [CodeAt.fetch_at hcodeRet 0 0x00018067#32 rfl u7 (hu7_pc.trans (BitVec.add_zero _).symm)]; rfl
  have hrunRet : Steps im u7 1 1 (u7.setPC (u7.getReg .x3 &&& ~~~1#64)) := Steps.of_jalr_reg hfetchRet
  have hregs_su6 : RegsPreserved [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x31] s u6 := by
    intro r hr
    have h1 : u6.getReg r = u5.getReg r := hu6_regs r (reg_not_mem_of_subset (by decide) hr)
    have h2 : u5.getReg r = u4.getReg r := jal_getReg_ne _ _ _ (fun e => hr (by subst e; decide))
    have h3 : u4.getReg r = u3.getReg r := hu4_pres r (reg_not_mem_of_subset (by decide) hr)
    have h4' : u3.getReg r = u2.getReg r := hu3_regs r (reg_not_mem_of_subset (by decide) hr)
    have h5 : u2.getReg r = u1.getReg r := jal_getReg_ne _ _ _ (fun e => hr (by subst e; decide))
    have h6 : u1.getReg r = s.getReg r := hu1_pres r (reg_not_mem_of_subset (by decide) hr)
    exact h1.trans (h2.trans (h3.trans (h4'.trans (h5.trans h6))))
  have hu7_pres : RegsPreserved [.x10, .x11, .x12] u6 u7 := SymState.regsPreserved rfl u6 _
  have hgp_eq : u7.getReg .x3 = s.getReg .x1 := by
    have hx3 : u6.getReg .x3 = u1.getReg .x3 := by
      have h1 := hu6_regs .x3 (by decide)
      have h2 := jal_getReg_ne u4 (u4.pc + 4#64) (u4.pc + signExtend21 20#21) (r := .x3) (by decide)
      have h3 := hu4_pres .x3 (by decide)
      have h4' := hu3_regs .x3 (by decide)
      have h5 := jal_getReg_ne u1 (u1.pc + 4#64) (u1.pc + signExtend21 28#21) (r := .x3) (by decide)
      exact h1.trans (h2.trans (h3.trans (h4'.trans h5)))
    exact (hu7_pres .x3 (by decide)).trans (hx3.trans hu1_regs.1)
  have hpc_final : u7.getReg .x3 &&& ~~~1#64 = s.getReg .x1 := by
    rw [hgp_eq, even_and_not_one hra]
  refine ⟨u7.setPC (u7.getReg .x3 &&& ~~~1#64),
    33 + 1 + st_bd1 + 1 + 1 + st_bd2 + 3 + 1,
    57 + 1 + cyc_bd1 + 1 + 1 + cyc_bd2 + 3 + 1,
    by omega, by omega,
    ((((((hrun1.trans hrunJ1).trans hrun_bd1).trans hrunMid).trans hrunJ2).trans hrun_bd2).trans hrunPost).trans hrunRet,
    hpc_final, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [MachineState.getReg_setPC, u7, SymState.toState_getReg, mulmodPostBlock.res, RegFile.get, E.eval, hu6_11]
  · simp only [MachineState.getReg_setPC, u7, SymState.toState_getReg, mulmodPostBlock.res, RegFile.get, E.eval, hu6_12]
  · simp only [MachineState.getReg_setPC, u7, SymState.toState_getReg, mulmodPostBlock.res, RegFile.get, E.eval, hu6_13]
  · exact (hregs_su6.trans hu7_pres (fun _ h => h) (fun _ hr => reg_mem_of_subset (by decide) hr)).trans
      (setPC_regsPreserved _ u7 _) (fun _ h => h) (fun _ h => h)
  · intro p
    rw [MachineState.getMem_setPC, SymState.memEq_of_nil (st := mulmodPostBlock.res.st) rfl u6 _ p, hu6_mem p,
      jal_getMem, SymState.memEq_of_nil (st := mulmodMidBlock.res.st) rfl u3 _ p, hu3_mem p, jal_getMem,
      hu1_mem p, hm5_mem p, hm4_mem p, hm3_mem p, hm2_mem p, hm1_mem p]

/-! ### 6. NTT Matrix Row, Table Loop, and Full Synthesizer -/

def MatrixRowAt (s : MachineState) (addr weight : Nat) : Prop :=
  ∀ j (hj : j < 12), s.getMem (W (addr + 8 * j)) = W ((Ntt.matrixWords weight)[j]' (by rw [matrixWords_length]; exact hj))

private theorem nttPassPre_spec {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    {s : MachineState} (hp : s.pc = base + 4 * 50) (hconst : SynthConsts s)
    {rowBase p x : Nat} (hr8 : rowBase % 8 = 0) (hrhi : rowBase + 96 ≤ MEMORY_BYTES)
    (hp_lt : p < 3) (hx : x < modulus)
    (hs6 : s.getReg .x22 = W (rowBase + 24 * p))
    (ht3 : s.getReg .x28 = W (x % 2 ^ 64))
    (ht4 : s.getReg .x29 = W ((x / 2 ^ 64) % 2 ^ 64))
    (ht5 : s.getReg .x30 = W (x / 2 ^ 128)) :
    ∃ u1, Steps im s 15 15 u1 ∧ u1.pc = base + 4 * 65 ∧
      u1.getReg .x10 = 0#64 ∧ u1.getReg .x11 = W (x % 2 ^ 64) ∧
      u1.getReg .x12 = W ((x / 2 ^ 64) % 2 ^ 64) ∧ u1.getReg .x13 = W (x / 2 ^ 128) ∧
      u1.getMem (W (rowBase + 24 * p)) = W ((radixWords x).1) ∧
      u1.getMem (W (rowBase + 24 * p + 8)) = W ((radixWords x).2.1) ∧
      u1.getMem (W (rowBase + 24 * p + 16)) = W ((radixWords x).2.2) ∧
      RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13] s u1 ∧
      MemEqOutside [(rowBase + 24 * p, rowBase + 24 * (p + 1))] s u1 := by
  have hmem_lt : MEMORY_BYTES = 2 ^ 24 := rfl
  have hx_lt_129 : x < 2 * 2 ^ 128 := lt_trans hx ntt_mod_lt_2_129
  have hcodePre : CodeAt im (base + 4 * 50) nttPassPreCode :=
    CodeAt.sub hc 50 15 (by decide)
  have hobligPre : nttPassPreBlock.res.obligs s := by
    simp only [Result.obligs, nttPassPreBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs6]
    have h0 : accessValid (W (rowBase + 24 * p)) 8 = true :=
      accessValid_of_align8 (by omega) (by omega)
    have h8 : accessValid (W (rowBase + 24 * p) + 8#64) 8 = true := by
      rw [bv_ofNat_add]; exact accessValid_of_align8 (by omega) (by omega)
    have h16 : accessValid (W (rowBase + 24 * p) + 16#64) 8 = true := by
      rw [bv_ofNat_add]; exact accessValid_of_align8 (by omega) (by omega)
    simp [h0, h8, h16]
  let u1 := nttPassPreBlock.res.st.toState s (nttPassPreBlock.res.pc.eval s + ((base + 4 * 50) - 0x1000#64))
  have hrunPre : Steps im s 15 15 u1 := symRun_reloc nttPassPreBlock (by decide) hcodePre s hp hobligPre
  have hu1_pc : u1.pc = base + 4 * 65 := by
    simp only [u1, SymState.toState_pc, nttPassPreBlock.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hrx_val : radixWords x = (x % 2 ^ 43, (x / 2 ^ 43) % 2 ^ 43, x / 2 ^ 86) := by
    simp only [radixWords, ntt_radix_val, show (2 ^ 43 : Nat) ^ 2 = 2 ^ 86 by decide, Nat.div_div_eq_div_mul]
  have hx0_lt : x % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hx1_lt : (x / 2 ^ 64) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hrx_mem :
      u1.getMem (W (rowBase + 24 * p)) = W ((radixWords x).1) ∧
      u1.getMem (W (rowBase + 24 * p + 8)) = W ((radixWords x).2.1) ∧
      u1.getMem (W (rowBase + 24 * p + 16)) = W ((radixWords x).2.2) := by
    rw [hrx_val]
    have hne01 : W (rowBase + 24 * p) ≠ W (rowBase + 24 * p) + 8#64 := by
      simpa only [show (W 0 : Word) = 0#64 from rfl, BitVec.add_zero] using
        bv_add_inj_nat (b := W (rowBase + 24 * p)) (by decide) (by decide) (by decide : 0 ≠ 8)
    have hne02 : W (rowBase + 24 * p) ≠ W (rowBase + 24 * p) + 16#64 := by
      simpa only [show (W 0 : Word) = 0#64 from rfl, BitVec.add_zero] using
        bv_add_inj_nat (b := W (rowBase + 24 * p)) (by decide) (by decide) (by decide : 0 ≠ 16)
    have hne12 : W (rowBase + 24 * p) + 8#64 ≠ W (rowBase + 24 * p) + 16#64 :=
      bv_add_inj_nat (b := W (rowBase + 24 * p)) (by decide) (by decide) (by decide : 8 ≠ 16)
    simp only [u1, SymState.toState_getMem, nttPassPreBlock.res, memEval_cons, Addr.eval, E.eval,
      BinOp.eval, BitVec.add_zero, hs6, ht3, ht4, ht5, hconst.2.2.2.2.1]
    refine ⟨?_, ?_, ?_⟩
    · simp only [hne02, hne01, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [ntt_radix_val]
      have hm_eq := bv_and_mask_toNat (W (x % 2 ^ 64)) 43 (by decide)
      rw [bv_ofNat_toNat_of_lt hx0_lt] at hm_eq
      change (W (x % 2 ^ 64) &&& W (2 ^ 43 - 1)).toNat = (W (x % 2 ^ 43)).toNat
      rw [hm_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)),
        bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 43 < 2 ^ 64))]
    · have h8eq : W (rowBase + 24 * p + 8) = W (rowBase + 24 * p) + 8#64 := (bv_ofNat_add (rowBase + 24 * p) 8).symm
      rw [h8eq]
      simp only [hne12, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      have hm1 : ((W (x % 2 ^ 64) >>> ((43#64 : Word).toNat % 64)) |||
            (W ((x / 2 ^ 64) % 2 ^ 64) <<< ((21#64 : Word).toNat % 64))).toNat % 2 ^ 43 =
          (x / 2 ^ 43) % 2 ^ 43 := by
        change ((W (x % 2 ^ 64) >>> 43) ||| (W ((x / 2 ^ 64) % 2 ^ 64) <<< 21)).toNat % 2 ^ 43 = _
        rw [BitVec.toNat_or, bv_shr_ofNat_toNat _ 43 hx0_lt, BitVec.toNat_shiftLeft,
          bv_ofNat_toNat_of_lt hx1_lt, Nat.shiftLeft_eq]
        have hlo : (x % 2 ^ 64) / 2 ^ 43 < 2 ^ 21 := by omega
        have hsh : ((x / 2 ^ 64) % 2 ^ 64 * 2 ^ 21) % 2 ^ 64 = (((x / 2 ^ 64) % 2 ^ 64) % 2 ^ 43) * 2 ^ 21 := by
          rw [show (2 : Nat) ^ 64 = 2 ^ 43 * 2 ^ 21 by decide, Nat.mul_mod_mul_right]
        rw [hsh]
        have hadd := nat_lor_eq_add_of_shift (b := ((x / 2 ^ 64) % 2 ^ 64) % 2 ^ 43) hlo
        simp only [Nat.shiftLeft_eq] at hadd
        rw [hadd]
        have hx_split : x / 2 ^ 43 = (x % 2 ^ 64) / 2 ^ 43 + 2 ^ 21 * (x / 2 ^ 64) := by omega
        rw [hx_split, show 2 ^ 21 * (x / 2 ^ 64) = (x / 2 ^ 64) * 2 ^ 21 by ring]
        have hx64 : x / 2 ^ 64 = (x / 2 ^ 64) % 2 ^ 43 + 2 ^ 43 * ((x / 2 ^ 64) / 2 ^ 43) :=
          (Nat.mod_add_div _ _).symm
        have hdiv64 : (x / 2 ^ 64) % 2 ^ 43 = ((x / 2 ^ 64) % 2 ^ 64) % 2 ^ 43 :=
          (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))).symm
        calc ((x % 2 ^ 64) / 2 ^ 43 + ((x / 2 ^ 64) % 2 ^ 64 % 2 ^ 43) * 2 ^ 21) % 2 ^ 43
            = ((x % 2 ^ 64) / 2 ^ 43 + ((x / 2 ^ 64) % 2 ^ 43) * 2 ^ 21) % 2 ^ 43 := by rw [hdiv64]
          _ = ((x % 2 ^ 64) / 2 ^ 43 + ((x / 2 ^ 64) % 2 ^ 43) * 2 ^ 21 + ((x / 2 ^ 64) / 2 ^ 43) * 2 ^ 64) % 2 ^ 43 := by
              rw [show (2 : Nat) ^ 64 = 2 ^ 21 * 2 ^ 43 by decide, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
          _ = ((x % 2 ^ 64) / 2 ^ 43 + (x / 2 ^ 64) * 2 ^ 21) % 2 ^ 43 := by
              have hnum : (x % 2 ^ 64) / 2 ^ 43 + ((x / 2 ^ 64) % 2 ^ 43) * 2 ^ 21 + ((x / 2 ^ 64) / 2 ^ 43) * 2 ^ 64 =
                  (x % 2 ^ 64) / 2 ^ 43 + (x / 2 ^ 64) * 2 ^ 21 := by
                have h264 : (2 : Nat) ^ 64 = 2 ^ 43 * 2 ^ 21 := by decide
                calc (x % 2 ^ 64) / 2 ^ 43 + ((x / 2 ^ 64) % 2 ^ 43) * 2 ^ 21 + ((x / 2 ^ 64) / 2 ^ 43) * 2 ^ 64
                    = (x % 2 ^ 64) / 2 ^ 43 + ((x / 2 ^ 64) % 2 ^ 43 + 2 ^ 43 * ((x / 2 ^ 64) / 2 ^ 43)) * 2 ^ 21 := by
                        rw [h264]; ring
                  _ = (x % 2 ^ 64) / 2 ^ 43 + (x / 2 ^ 64) * 2 ^ 21 := by rw [← hx64]
              rw [hnum]
      rw [ntt_radix_val]
      let v1 := W (x % 2 ^ 64) >>> ((43#64 : Word).toNat % 64) |||
        W ((x / 2 ^ 64) % 2 ^ 64) <<< ((21#64 : Word).toNat % 64)
      have hm_eq := bv_and_mask_toNat v1 43 (by decide)
      change (v1 &&& W (2 ^ 43 - 1)).toNat = (W ((x / 2 ^ 43) % 2 ^ 43)).toNat
      rw [hm_eq, bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 43 < 2 ^ 64))]
      exact hm1
    · have h16eq : W (rowBase + 24 * p + 16) = W (rowBase + 24 * p) + 16#64 := (bv_ofNat_add (rowBase + 24 * p) 16).symm
      rw [h16eq]
      simp only [↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      change (W ((x / 2 ^ 64) % 2 ^ 64) >>> 22 ||| W (x / 2 ^ 128) <<< 42).toNat = (W (x / 2 ^ 86)).toNat
      rw [BitVec.toNat_or, bv_shr_ofNat_toNat _ 22 hx1_lt, BitVec.toNat_shiftLeft,
        bv_ofNat_toNat_of_lt (by omega : x / 2 ^ 128 < 2 ^ 64), Nat.shiftLeft_eq]
      have hlo : ((x / 2 ^ 64) % 2 ^ 64) / 2 ^ 22 < 2 ^ 42 := by omega
      have hsh : ((x / 2 ^ 128) * 2 ^ 42) % 2 ^ 64 = (x / 2 ^ 128) * 2 ^ 42 := by
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [hsh]
      have hadd := nat_lor_eq_add_of_shift (b := x / 2 ^ 128) hlo
      simp only [Nat.shiftLeft_eq] at hadd
      rw [hadd, bv_ofNat_toNat_of_lt (by omega : x / 2 ^ 86 < 2 ^ 64)]
      omega
  have hu1_pres : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13] s u1 := SymState.regsPreserved rfl s _
  have hu1_args : u1.getReg .x10 = 0#64 ∧ u1.getReg .x11 = W (x % 2 ^ 64) ∧
      u1.getReg .x12 = W ((x / 2 ^ 64) % 2 ^ 64) ∧ u1.getReg .x13 = W (x / 2 ^ 128) := by
    simp only [u1, SymState.toState_getReg, nttPassPreBlock.res, RegFile.get, E.eval, ht3, ht4, ht5]
    exact ⟨trivial, trivial, trivial, trivial⟩
  have hu1_out : MemEqOutside [(rowBase + 24 * p, rowBase + 24 * (p + 1))] s u1 := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have hrng := ha _ (List.mem_singleton.mpr rfl)
    simp only [nttPassPreBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl
    · simp only [Addr.eval, E.eval, BinOp.eval, hs6]
      intro e; rw [e, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega : rowBase + 24 * p + 16 < 2 ^ 64)] at hrng; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hs6]
      intro e; rw [e, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega : rowBase + 24 * p + 8 < 2 ^ 64)] at hrng; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, hs6]
      intro e; rw [e, bv_ofNat_toNat_of_lt (by omega : rowBase + 24 * p < 2 ^ 64)] at hrng; omega
  exact ⟨u1, hrunPre, hu1_pc, hu1_args.1, hu1_args.2.1, hu1_args.2.2.1, hu1_args.2.2.2,
    hrx_mem.1, hrx_mem.2.1, hrx_mem.2.2, hu1_pres, hu1_out⟩

theorem ntt_pass_step {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    (h4 : base.toNat % 4 = 0) (hb64 : base.toNat + 4 * 181 < 2 ^ 64)
    {s : MachineState} (hp : s.pc = base + 4 * 50) (hconst : SynthConsts s)
    {rowBase p x : Nat} (hr8 : rowBase % 8 = 0) (hrhi : rowBase + 96 ≤ MEMORY_BYTES)
    (hp_lt : p < 3) (hx : x < modulus)
    (hs6 : s.getReg .x22 = W (rowBase + 24 * p))
    (hs11 : s.getReg .x27 = W p)
    (ht3 : s.getReg .x28 = W (x % 2 ^ 64))
    (ht4 : s.getReg .x29 = W ((x / 2 ^ 64) % 2 ^ 64))
    (ht5 : s.getReg .x30 = W (x / 2 ^ 128)) :
    ∃ t steps cyc, steps ≤ (if p = 2 then 107 else 325) ∧ cyc ≤ (if p = 2 then 122 else 394) ∧
      Steps im s steps cyc t ∧
      t.pc = (if p = 2 then base + 4 * 83 else base + 4 * 50) ∧
      t.getReg .x22 = W (rowBase + 24 * (p + 1)) ∧
      t.getReg .x27 = W (p + 1) ∧
      (p < 2 →
        let x' := (x * radix) % modulus
        t.getReg .x28 = W (x' % 2 ^ 64) ∧
        t.getReg .x29 = W ((x' / 2 ^ 64) % 2 ^ 64) ∧
        t.getReg .x30 = W (x' / 2 ^ 128)) ∧
      t.getMem (W (rowBase + 24 * p)) = W ((radixWords x).1) ∧
      t.getMem (W (rowBase + 24 * p + 8)) = W ((radixWords x).2.1) ∧
      t.getMem (W (rowBase + 24 * p + 16)) = W ((radixWords x).2.2) ∧
      t.getMem (W (rowBase + 72 + 8 * p)) = W (x * 2 ^ 64 / modulus) ∧
      RegsPreserved [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14,
        .x22, .x27, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(rowBase + 24 * p, rowBase + 24 * (p + 1)),
                    (rowBase + 72 + 8 * p, rowBase + 72 + 8 * (p + 1))] s t := by
  have hmem_lt : MEMORY_BYTES = 2 ^ 24 := rfl
  have hx_lt_129 : x < 2 * 2 ^ 128 := lt_trans hx ntt_mod_lt_2_129
  have hx0_lt : x % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hx1_lt : (x / 2 ^ 64) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hx2_le : x / 2 ^ 128 ≤ 1 := by omega
  obtain ⟨u1, hrunPre, hu1_pc, hu1_10, hu1_11, hu1_12, hu1_13,
      hrx_mem0, hrx_mem1, hrx_mem2, hu1_pres, hu1_out⟩ :=
    nttPassPre_spec hc hp hconst hr8 hrhi hp_lt hx hs6 ht3 ht4 ht5
  have hcodeJ : CodeAt im (base + 4 * 65) [0x120000ef#32] :=
    CodeAt.sub hc 65 1 (by decide)
  have hfetchJ : fetch im u1 = some (.base (.JAL .x1 288#21)) := by
    rw [CodeAt.fetch_at hcodeJ 0 0x120000ef#32 rfl u1 (hu1_pc.trans (BitVec.add_zero _).symm)]; rfl
  let u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 288#21)
  have hrunJ : Steps im u1 1 1 u2 := Steps.of_jal_reg hfetchJ
  have hu2_pc : u2.pc = base + 4 * 137 := by
    dsimp only [u2]; change u1.pc + signExtend21 288#21 = _; rw [hu1_pc, BitVec.add_assoc]; rfl
  have hu2_ra : u2.getReg .x1 = base + 4 * 66 := by
    dsimp only [u2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1_pc, BitVec.add_assoc]; rfl
  have hu2_ra_even : (u2.getReg .x1).toNat % 2 = 0 := by
    rw [hu2_ra]; exact base_add_4k_even h4 66 (by omega)
  have hu1_const : SynthConsts u1 :=
    ⟨(hu1_pres _ (by decide)).trans hconst.1, (hu1_pres _ (by decide)).trans hconst.2.1,
     (hu1_pres _ (by decide)).trans hconst.2.2.1, (hu1_pres _ (by decide)).trans hconst.2.2.2.1,
     (hu1_pres _ (by decide)).trans hconst.2.2.2.2.1, (hu1_pres _ (by decide)).trans hconst.2.2.2.2.2⟩
  have hu2_const : SynthConsts u2 :=
    ⟨(jal_getReg_ne _ _ _ (by decide)).trans hu1_const.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu1_const.2.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu1_const.2.2.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu1_const.2.2.2.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu1_const.2.2.2.2.1,
     (jal_getReg_ne _ _ _ (by decide)).trans hu1_const.2.2.2.2.2⟩
  have hRx_eq : 0 + 2 ^ 64 * (x % 2 ^ 64) + 2 ^ 128 * ((x / 2 ^ 64) % 2 ^ 64) + 2 ^ 192 * (x / 2 ^ 128) = x * 2 ^ 64 := by
    omega
  have hRx_lt : x * 2 ^ 64 < modulus * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hx (by decide)
  obtain ⟨u3, st_bd, cyc_bd, hst_bd, hcyc_bd, hrun_bd, hu3_pc, hu3_10, _, _, _, hu3_regs, hu3_mem⟩ :=
    barrett_divmod_run hc h4 hb64 hu2_pc hu2_const hu2_ra_even
      (by decide) hx0_lt hx1_lt hx2_le (by rw [hRx_eq]; exact hRx_lt)
      (jal_getReg_ne _ _ _ (by decide) |>.trans hu1_10)
      (jal_getReg_ne _ _ _ (by decide) |>.trans hu1_11)
      (jal_getReg_ne _ _ _ (by decide) |>.trans hu1_12)
      (jal_getReg_ne _ _ _ (by decide) |>.trans hu1_13)
  rw [hRx_eq] at hu3_10
  rw [hu2_ra] at hu3_pc
  have hcodeMid : CodeAt im (base + 4 * 66) nttPassMidCode :=
    CodeAt.sub hc 66 7 (by decide)
  have hu3_s6 : u3.getReg .x22 = W (rowBase + 24 * p) :=
    (hu3_regs .x22 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans ((hu1_pres .x22 (by decide)).trans hs6))
  have hu3_s11 : u3.getReg .x27 = W p :=
    (hu3_regs .x27 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans ((hu1_pres .x27 (by decide)).trans hs11))
  have hmid_addr : W (rowBase + 24 * p) - (W p <<< ((4#64 : Word).toNat % 64)) + 72#64 = W (rowBase + 72 + 8 * p) := by
    change W (rowBase + 24 * p) - (W p <<< 4) + 72#64 = W (rowBase + 72 + 8 * p)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft,
      bv_ofNat_toNat_of_lt (by omega : rowBase + 24 * p < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : p < 2 ^ 64), Nat.shiftLeft_eq,
      show p * 2 ^ 4 % 2 ^ 64 = 16 * p by omega]
    have hsub : (2 ^ 64 - 16 * p + (rowBase + 24 * p)) % 2 ^ 64 = rowBase + 8 * p := by
      have : 2 ^ 64 - 16 * p + (rowBase + 24 * p) = (rowBase + 8 * p) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub, show (72#64 : Word).toNat = 72 from rfl,
      bv_ofNat_toNat_of_lt (by omega : rowBase + 72 + 8 * p < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    rw [show rowBase + 8 * p + 72 = rowBase + 72 + 8 * p by omega]
  have hobligMid : nttPassMidBlock.res.obligs u3 := by
    simp only [Result.obligs, nttPassMidBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu3_s6, hu3_s11]
    change accessValid (W (rowBase + 24 * p) - (W p <<< ((4#64 : Word).toNat % 64)) + 72#64) 8 = true
    rw [hmid_addr]
    exact accessValid_of_align8 (by omega) (by omega)
  let u4 := nttPassMidBlock.res.st.toState u3 (nttPassMidBlock.res.pc.eval u3 + ((base + 4 * 66) - 0x1000#64))
  have hrunMid : Steps im u3 7 7 u4 := symRun_reloc nttPassMidBlock (by decide) hcodeMid u3 hu3_pc hobligMid
  have hu4_regs_pres : RegsPreserved [.x5, .x22, .x27] u3 u4 := SymState.regsPreserved rfl u3 _
  have hu4_s6 : u4.getReg .x22 = W (rowBase + 24 * (p + 1)) := by
    simp only [u4, SymState.toState_getReg, nttPassMidBlock.res, RegFile.get, E.eval, BinOp.eval, hu3_s6]
    change W (rowBase + 24 * p) + W 24 = W (rowBase + 24 * (p + 1))
    rw [← BitVec.ofNat_add]; apply congrArg W; omega
  have hu4_s11 : u4.getReg .x27 = W (p + 1) := by
    simp only [u4, SymState.toState_getReg, nttPassMidBlock.res, RegFile.get, E.eval, BinOp.eval, hu3_s11]
    change W p + W 1 = W (p + 1)
    rw [← BitVec.ofNat_add]
  have hu4_mem_q : u4.getMem (W (rowBase + 72 + 8 * p)) = W (x * 2 ^ 64 / modulus) := by
    simp only [u4, SymState.toState_getMem, nttPassMidBlock.res, memEval_cons, Addr.eval, E.eval, BinOp.eval,
      hu3_s6, hu3_s11, hu3_10, hmid_addr, ↓reduceIte]
  have hu4_out : MemEqOutside [(rowBase + 24 * p, rowBase + 24 * (p + 1)),
                               (rowBase + 72 + 8 * p, rowBase + 72 + 8 * (p + 1))] s u4 := by
    intro a ha
    have h1 := ha _ (List.mem_cons_self ..)
    have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    have hne : a ≠ W (rowBase + 72 + 8 * p) := by
      intro e; rw [e, bv_ofNat_toNat_of_lt (by omega : rowBase + 72 + 8 * p < 2 ^ 64)] at h2; omega
    have hu4_u3 : u4.getMem a = u3.getMem a := by
      simp only [u4, SymState.toState_getMem, nttPassMidBlock.res, memEval_cons, Addr.eval, E.eval, BinOp.eval,
        hu3_s6, hu3_s11, hmid_addr, if_neg hne, memEval_nil]
    rw [hu4_u3, hu3_mem a, jal_getMem]
    exact hu1_out a (by intro r hr; rw [List.mem_singleton] at hr; subst hr; exact h1)
  have hu4_pres_rx : u4.getMem (W (rowBase + 24 * p)) = W ((radixWords x).1) ∧
      u4.getMem (W (rowBase + 24 * p + 8)) = W ((radixWords x).2.1) ∧
      u4.getMem (W (rowBase + 24 * p + 16)) = W ((radixWords x).2.2) := by
    have hne_q (off : Nat) (hoff : off ≤ 16) : W (rowBase + 24 * p + off) ≠ W (rowBase + 72 + 8 * p) := by
      intro e
      have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega : rowBase + 24 * p + off < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : rowBase + 72 + 8 * p < 2 ^ 64)] at this
      omega
    have hrw (off : Nat) (hoff : off ≤ 16) : u4.getMem (W (rowBase + 24 * p + off)) = u1.getMem (W (rowBase + 24 * p + off)) := by
      have hu4_u3 : u4.getMem (W (rowBase + 24 * p + off)) = u3.getMem (W (rowBase + 24 * p + off)) := by
        simp only [u4, SymState.toState_getMem, nttPassMidBlock.res, memEval_cons, Addr.eval, E.eval, BinOp.eval,
          hu3_s6, hu3_s11, hmid_addr, if_neg (hne_q off hoff), memEval_nil]
      rw [hu4_u3, hu3_mem, jal_getMem]
    exact ⟨(hrw 0 (by omega)).trans hrx_mem0, (hrw 8 (by omega)).trans hrx_mem1,
      (hrw 16 (by omega)).trans hrx_mem2⟩
  have hregs_su4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x22, .x27, .x31] s u4 := by
    intro r hr
    have h4' : u4.getReg r = u3.getReg r := hu4_regs_pres r (reg_not_mem_of_subset (by decide) hr)
    have h3' : u3.getReg r = u2.getReg r := hu3_regs r (reg_not_mem_of_subset (by decide) hr)
    have h2' : u2.getReg r = u1.getReg r := jal_getReg_ne _ _ _ (fun e => hr (by subst e; decide))
    have h1' : u1.getReg r = s.getReg r := hu1_pres r (reg_not_mem_of_subset (by decide) hr)
    exact h4'.trans (h3'.trans (h2'.trans h1'))
  by_cases hp2 : p = 2
  · subst hp2
    have hbr : (W 2 + 1#64 == 3#64) = true := rfl
    have hu4_pc : u4.pc = base + 4 * 83 := by
      have hpc_eval : nttPassMidBlock.res.pc.eval u3 =
          if (W 2 + 1#64 == 3#64) = true then 0x1000#64 + 4 * 17 else 0x1000#64 + 4 * 7 := by
        simp only [nttPassMidBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu3_s11]; rfl
      dsimp only [u4]
      rw [SymState.toState_pc, hpc_eval, hbr, if_pos rfl]
      exact bv_reloc_off base _ _ _ rfl
    refine ⟨u4, 15 + 1 + st_bd + 7, 15 + 1 + cyc_bd + 7, by rw [if_pos rfl]; omega, by rw [if_pos rfl]; omega,
      ((hrunPre.trans hrunJ).trans hrun_bd).trans hrunMid, by rw [if_pos rfl, hu4_pc], hu4_s6, hu4_s11,
      fun h => absurd h (by omega), hu4_pres_rx.1, hu4_pres_rx.2.1, hu4_pres_rx.2.2, hu4_mem_q,
      hregs_su4.mono (fun _ hr => reg_mem_of_subset (by decide) hr), hu4_out⟩
  · have hp_lt2 : p < 2 := by omega
    have hne3 : (W (p + 1) == 3#64) = false := by interval_cases p <;> decide
    have hu4_pc : u4.pc = base + 4 * 73 := by
      have hpc_eval : nttPassMidBlock.res.pc.eval u3 =
          if (W p + 1#64 == 3#64) = true then 0x1000#64 + 4 * 17 else 0x1000#64 + 4 * 7 := by
        simp only [nttPassMidBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu3_s11]; rfl
      have : W p + 1#64 = W (p + 1) := (BitVec.ofNat_add p 1).symm
      dsimp only [u4]
      rw [SymState.toState_pc, hpc_eval, this, hne3]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hcodeMul : CodeAt im (base + 4 * 73) nttPassMulCode :=
      CodeAt.sub hc 73 5 (by decide)
    let u5 := nttPassMulBlock.res.st.toState u4 (nttPassMulBlock.res.pc.eval u4 + ((base + 4 * 73) - 0x1000#64))
    have hrunMul : Steps im u4 5 5 u5 :=
      symRun_reloc nttPassMulBlock (by decide) hcodeMul u4 hu4_pc (by simp [Result.obligs, nttPassMulBlock.res, Oblig.all])
    have hu5_pc : u5.pc = base + 4 * 78 := by
      simp only [u5, SymState.toState_pc, nttPassMulBlock.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    have hcodeJ2 : CodeAt im (base + 4 * 78) [0x04c000ef#32] :=
      CodeAt.sub hc 78 1 (by decide)
    have hfetchJ2 : fetch im u5 = some (.base (.JAL .x1 76#21)) := by
      rw [CodeAt.fetch_at hcodeJ2 0 0x04c000ef#32 rfl u5 (hu5_pc.trans (BitVec.add_zero _).symm)]; rfl
    let u6 := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 76#21)
    have hrunJ2 : Steps im u5 1 1 u6 := Steps.of_jal_reg hfetchJ2
    have hu6_pc : u6.pc = base + 4 * 97 := by
      dsimp only [u6]; change u5.pc + signExtend21 76#21 = _; rw [hu5_pc, BitVec.add_assoc]; rfl
    have hu6_ra : u6.getReg .x1 = base + 4 * 79 := by
      dsimp only [u6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu5_pc, BitVec.add_assoc]; rfl
    have hu4_const : SynthConsts u4 :=
      ⟨hregs_su4 _ (by decide) |>.trans hconst.1, hregs_su4 _ (by decide) |>.trans hconst.2.1,
       hregs_su4 _ (by decide) |>.trans hconst.2.2.1, hregs_su4 _ (by decide) |>.trans hconst.2.2.2.1,
       hregs_su4 _ (by decide) |>.trans hconst.2.2.2.2.1, hregs_su4 _ (by decide) |>.trans hconst.2.2.2.2.2⟩
    have hu5_pres : RegsPreserved [.x10, .x11, .x12, .x13, .x14] u4 u5 := SymState.regsPreserved rfl u4 _
    have hu5_const : SynthConsts u5 :=
      ⟨hu5_pres _ (by decide) |>.trans hu4_const.1, hu5_pres _ (by decide) |>.trans hu4_const.2.1,
       hu5_pres _ (by decide) |>.trans hu4_const.2.2.1, hu5_pres _ (by decide) |>.trans hu4_const.2.2.2.1,
       hu5_pres _ (by decide) |>.trans hu4_const.2.2.2.2.1, hu5_pres _ (by decide) |>.trans hu4_const.2.2.2.2.2⟩
    have hu6_const : SynthConsts u6 :=
      ⟨(jal_getReg_ne _ _ _ (by decide)).trans hu5_const.1,
       (jal_getReg_ne _ _ _ (by decide)).trans hu5_const.2.1,
       (jal_getReg_ne _ _ _ (by decide)).trans hu5_const.2.2.1,
       (jal_getReg_ne _ _ _ (by decide)).trans hu5_const.2.2.2.1,
       (jal_getReg_ne _ _ _ (by decide)).trans hu5_const.2.2.2.2.1,
       (jal_getReg_ne _ _ _ (by decide)).trans hu5_const.2.2.2.2.2⟩
    have hu5_args : u5.getReg .x10 = W (x % 2 ^ 64) ∧ u5.getReg .x11 = W ((x / 2 ^ 64) % 2 ^ 64) ∧
        u5.getReg .x12 = W (x / 2 ^ 128) ∧ u5.getReg .x13 = W (radix % 2 ^ 64) ∧
        u5.getReg .x14 = W (radix / 2 ^ 64) := by
      have ht3' := hregs_su4 .x28 (by decide) |>.trans ht3
      have ht4' := hregs_su4 .x29 (by decide) |>.trans ht4
      have ht5' := hregs_su4 .x30 (by decide) |>.trans ht5
      have hs5' := hregs_su4 .x21 (by decide) |>.trans hconst.2.2.2.2.2
      simp only [u5, SymState.toState_getReg, nttPassMulBlock.res, RegFile.get, E.eval, ht3', ht4', ht5', hs5', ntt_radix_val]
      exact ⟨trivial, trivial, trivial, rfl, rfl⟩
    have hrad_lt : radix < 2 ^ 128 := by rw [ntt_radix_val]; decide
    have hu6_ra_even : (u6.getReg .x1).toNat % 2 = 0 := by
      rw [hu6_ra]; exact base_add_4k_even h4 79 (by omega)
    obtain ⟨u7, st_mm, cyc_mm, hst_mm, hcyc_mm, hrun_mm, hu7_pc, hu7_10, hu7_11, hu7_12, hu7_regs, hu7_mem⟩ :=
      mulmod_run hc h4 hb64 hu6_pc hu6_const hu6_ra_even hx hrad_lt ntt_radix_prod_lt
        (jal_getReg_ne _ _ _ (by decide) |>.trans hu5_args.1)
        (jal_getReg_ne _ _ _ (by decide) |>.trans hu5_args.2.1)
        (jal_getReg_ne _ _ _ (by decide) |>.trans hu5_args.2.2.1)
        (jal_getReg_ne _ _ _ (by decide) |>.trans hu5_args.2.2.2.1)
        (jal_getReg_ne _ _ _ (by decide) |>.trans hu5_args.2.2.2.2)
    rw [hu6_ra] at hu7_pc
    have hcodePost : CodeAt im (base + 4 * 79) nttPassPostCode :=
      CodeAt.sub hc 79 4 (by decide)
    let u8 := nttPassPostBlock.res.st.toState u7 (nttPassPostBlock.res.pc.eval u7 + ((base + 4 * 79) - 0x1000#64))
    have hrunPost : Steps im u7 4 4 u8 :=
      symRun_reloc nttPassPostBlock (by decide) hcodePost u7 hu7_pc (by simp [Result.obligs, nttPassPostBlock.res, Oblig.all])
    have hu8_pc : u8.pc = base + 4 * 50 := by
      simp only [u8, SymState.toState_pc, nttPassPostBlock.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    have hu8_pres : RegsPreserved [.x28, .x29, .x30] u7 u8 := SymState.regsPreserved rfl u7 _
    have hpres_u4_u8 : RegsPreserved [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31] u4 u8 := by
      intro r hr
      have ha : r ∉ [Reg.x28, .x29, .x30] := reg_not_mem_of_subset (by decide) hr
      have hb : r ∉ [Reg.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x31] := reg_not_mem_of_subset (by decide) hr
      have h5' : r ∉ [Reg.x10, .x11, .x12, .x13, .x14] := reg_not_mem_of_subset (by decide) hr
      exact (hu8_pres r ha).trans ((hu7_regs r hb).trans ((jal_getReg_ne _ _ _ (fun e => hr (by subst e; decide))).trans
        (hu5_pres r h5')))
    have hmem_u4_u8 : ∀ a, u8.getMem a = u4.getMem a := fun a => by
      rw [SymState.memEq_of_nil (st := nttPassPostBlock.res.st) rfl u7 _ a, hu7_mem a, jal_getMem,
        SymState.memEq_of_nil (st := nttPassMulBlock.res.st) rfl u4 _ a]
    refine ⟨u8, 15 + 1 + st_bd + 7 + 5 + 1 + st_mm + 4, 15 + 1 + cyc_bd + 7 + 5 + 1 + cyc_mm + 4,
      by simp only [if_neg hp2]; omega, by simp only [if_neg hp2]; omega,
      ((((((hrunPre.trans hrunJ).trans hrun_bd).trans hrunMid).trans hrunMul).trans hrunJ2).trans hrun_mm).trans hrunPost,
      by simp only [if_neg hp2, hu8_pc],
      (hpres_u4_u8 .x22 (by decide)).trans hu4_s6,
      (hpres_u4_u8 .x27 (by decide)).trans hu4_s11,
      fun _ => by
        simp only [u8, SymState.toState_getReg, nttPassPostBlock.res, RegFile.get, E.eval, hu7_10, hu7_11, hu7_12]
        exact ⟨trivial, trivial, trivial⟩,
      (hmem_u4_u8 _).trans hu4_pres_rx.1,
      (hmem_u4_u8 _).trans hu4_pres_rx.2.1,
      (hmem_u4_u8 _).trans hu4_pres_rx.2.2,
      (hmem_u4_u8 _).trans hu4_mem_q,
      hregs_su4.trans hpres_u4_u8 (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ hr => reg_mem_of_subset (by decide) hr),
      fun a ha => (hmem_u4_u8 a).trans (hu4_out a ha)⟩

private theorem matrixWords_eq (w : Nat) : Ntt.matrixWords w =
    [(radixWords (w % modulus)).1, (radixWords (w % modulus)).2.1, (radixWords (w % modulus)).2.2,
     (radixWords (w * radix % modulus)).1, (radixWords (w * radix % modulus)).2.1, (radixWords (w * radix % modulus)).2.2,
     (radixWords (w * radix ^ 2 % modulus)).1, (radixWords (w * radix ^ 2 % modulus)).2.1, (radixWords (w * radix ^ 2 % modulus)).2.2,
     (w % modulus) * 2 ^ 64 / modulus, (w * radix % modulus) * 2 ^ 64 / modulus, (w * radix ^ 2 % modulus) * 2 ^ 64 / modulus] := by
  unfold Ntt.matrixWords; dsimp only

private theorem list12_getElem_eq {α : Type _} {xs : List α}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α}
    (heq : xs = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11])
    (j : Nat) (hj : j < xs.length) :
    xs[j]'hj = match j with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
      | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11 | _ + 12 => a0 := by
  subst heq
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [List.length_cons, List.length_nil] at hj; omega

private theorem matrixRowAt_of_words {t : MachineState} {rowBase w : Nat}
    (h0 : t.getMem (W (rowBase + 0)) = W ((radixWords (w % modulus)).1))
    (h1 : t.getMem (W (rowBase + 8)) = W ((radixWords (w % modulus)).2.1))
    (h2 : t.getMem (W (rowBase + 16)) = W ((radixWords (w % modulus)).2.2))
    (h3 : t.getMem (W (rowBase + 24)) = W ((radixWords ((w * radix) % modulus)).1))
    (h4 : t.getMem (W (rowBase + 32)) = W ((radixWords ((w * radix) % modulus)).2.1))
    (h5 : t.getMem (W (rowBase + 40)) = W ((radixWords ((w * radix) % modulus)).2.2))
    (h6 : t.getMem (W (rowBase + 48)) = W ((radixWords ((w * radix ^ 2) % modulus)).1))
    (h7 : t.getMem (W (rowBase + 56)) = W ((radixWords ((w * radix ^ 2) % modulus)).2.1))
    (h8 : t.getMem (W (rowBase + 64)) = W ((radixWords ((w * radix ^ 2) % modulus)).2.2))
    (h9 : t.getMem (W (rowBase + 72)) = W ((w % modulus) * 2 ^ 64 / modulus))
    (h10 : t.getMem (W (rowBase + 80)) = W (((w * radix) % modulus) * 2 ^ 64 / modulus))
    (h11 : t.getMem (W (rowBase + 88)) = W (((w * radix ^ 2) % modulus) * 2 ^ 64 / modulus)) :
    MatrixRowAt t rowBase w := by
  intro j hj
  rw [list12_getElem_eq (matrixWords_eq w) j _]
  match j with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
  | 3 => exact h3 | 4 => exact h4 | 5 => exact h5
  | 6 => exact h6 | 7 => exact h7 | 8 => exact h8
  | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | _ + 12 => omega

theorem ntt_row_run {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    (h4 : base.toNat % 4 = 0) (hb64 : base.toNat + 4 * 181 < 2 ^ 64)
    {s : MachineState} (hp : s.pc = base + 4 * 46) (hconst : SynthConsts s)
    {rowBase w : Nat} (hr8 : rowBase % 8 = 0) (hrhi : rowBase + 96 ≤ MEMORY_BYTES)
    (hw : w < modulus)
    (hs6 : s.getReg .x22 = W rowBase)
    (ha5 : s.getReg .x15 = W (w % 2 ^ 64))
    (ha6 : s.getReg .x16 = W ((w / 2 ^ 64) % 2 ^ 64))
    (ha7 : s.getReg .x17 = W (w / 2 ^ 128)) :
    ∃ t steps cyc, steps ≤ 761 ∧ cyc ≤ 917 ∧
      Steps im s steps cyc t ∧ t.pc = base + 4 * 83 ∧
      t.getReg .x22 = W (rowBase + 72) ∧
      MatrixRowAt t rowBase w ∧
      RegsPreserved [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14,
        .x22, .x27, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(rowBase, rowBase + 96)] s t := by
  have hcodeH : CodeAt im (base + 4 * 46) nttRowHeadCode :=
    CodeAt.sub hc 46 4 (by decide)
  let u0 := nttRowHeadBlock.res.st.toState s (nttRowHeadBlock.res.pc.eval s + ((base + 4 * 46) - 0x1000#64))
  have hrunH : Steps im s 4 4 u0 :=
    symRun_reloc nttRowHeadBlock (by decide) hcodeH s hp (by simp [Result.obligs, nttRowHeadBlock.res, Oblig.all])
  have hu0_pc : u0.pc = base + 4 * 50 := by
    simp only [u0, SymState.toState_pc, nttRowHeadBlock.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hu0_pres : RegsPreserved [.x27, .x28, .x29, .x30] s u0 := SymState.regsPreserved rfl s _
  have hu0_const : SynthConsts u0 :=
    ⟨hu0_pres _ (by decide) |>.trans hconst.1, hu0_pres _ (by decide) |>.trans hconst.2.1,
     hu0_pres _ (by decide) |>.trans hconst.2.2.1, hu0_pres _ (by decide) |>.trans hconst.2.2.2.1,
     hu0_pres _ (by decide) |>.trans hconst.2.2.2.2.1, hu0_pres _ (by decide) |>.trans hconst.2.2.2.2.2⟩
  have hu0_args : u0.getReg .x27 = W 0 ∧ u0.getReg .x28 = W (w % 2 ^ 64) ∧
      u0.getReg .x29 = W ((w / 2 ^ 64) % 2 ^ 64) ∧ u0.getReg .x30 = W (w / 2 ^ 128) := by
    simp only [u0, SymState.toState_getReg, nttRowHeadBlock.res, RegFile.get, E.eval, ha5, ha6, ha7]
    exact ⟨trivial, trivial, trivial, trivial⟩
  obtain ⟨u1, st0, cyc0, hst0, hcyc0, hrun0, hu1_pc, hu1_s6, hu1_s11, hu1_x,
      hm00, hm01, hm02, hm0q, hu1_regs, hu1_out⟩ :=
    ntt_pass_step hc h4 hb64 hu0_pc hu0_const hr8 hrhi (p := 0) (by decide) hw
      (by simpa using (hu0_pres .x22 (by decide)).trans hs6)
      hu0_args.1 hu0_args.2.1 hu0_args.2.2.1 hu0_args.2.2.2
  simp only [if_neg (by decide : (0 : Nat) ≠ 2)] at hst0 hcyc0 hu1_pc
  obtain ⟨hu1_t3, hu1_t4, hu1_t5⟩ := hu1_x (by decide)
  have hu1_const : SynthConsts u1 :=
    ⟨hu1_regs _ (by decide) |>.trans hu0_const.1, hu1_regs _ (by decide) |>.trans hu0_const.2.1,
     hu1_regs _ (by decide) |>.trans hu0_const.2.2.1, hu1_regs _ (by decide) |>.trans hu0_const.2.2.2.1,
     hu1_regs _ (by decide) |>.trans hu0_const.2.2.2.2.1, hu1_regs _ (by decide) |>.trans hu0_const.2.2.2.2.2⟩
  let w1 := (w * radix) % modulus
  have hw1 : w1 < modulus := Nat.mod_lt _ ntt_mod_pos
  obtain ⟨u2, st1, cyc1, hst1, hcyc1, hrun1, hu2_pc, hu2_s6, hu2_s11, hu2_x,
      hm10, hm11, hm12, hm1q, hu2_regs, hu2_out⟩ :=
    ntt_pass_step hc h4 hb64 hu1_pc hu1_const hr8 hrhi (p := 1) (by decide) hw1
      hu1_s6 hu1_s11 hu1_t3 hu1_t4 hu1_t5
  simp only [if_neg (by decide : (1 : Nat) ≠ 2)] at hst1 hcyc1 hu2_pc
  obtain ⟨hu2_t3, hu2_t4, hu2_t5⟩ := hu2_x (by decide)
  have hu2_const : SynthConsts u2 :=
    ⟨hu2_regs _ (by decide) |>.trans hu1_const.1, hu2_regs _ (by decide) |>.trans hu1_const.2.1,
     hu2_regs _ (by decide) |>.trans hu1_const.2.2.1, hu2_regs _ (by decide) |>.trans hu1_const.2.2.2.1,
     hu2_regs _ (by decide) |>.trans hu1_const.2.2.2.2.1, hu2_regs _ (by decide) |>.trans hu1_const.2.2.2.2.2⟩
  let w2 := (w1 * radix) % modulus
  have hw2 : w2 < modulus := Nat.mod_lt _ ntt_mod_pos
  have hw2_eq : w2 = (w * radix ^ 2) % modulus := by
    dsimp only [w2, w1]; rw [Nat.mod_mul_mod, Nat.mul_assoc, pow_two]
  obtain ⟨u3, st2, cyc2, hst2, hcyc2, hrun2, hu3_pc, hu3_s6, _, _,
      hm20, hm21, hm22, hm2q, hu3_regs, hu3_out⟩ :=
    ntt_pass_step hc h4 hb64 hu2_pc hu2_const hr8 hrhi (p := 2) (by decide) hw2
      hu2_s6 hu2_s11 hu2_t3 hu2_t4 hu2_t5
  simp only [↓reduceIte] at hst2 hcyc2 hu3_pc
  have hregs_su2 : RegsPreserved [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14,
      .x22, .x27, .x28, .x29, .x30, .x31] s u2 :=
    (hu0_pres.trans hu1_regs (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ h => h)).trans
      hu2_regs (fun _ h => h) (fun _ h => h)
  have hm00_u3 : u3.getMem (W (rowBase + 0)) = W ((radixWords (w % modulus)).1) := by
    have hmem_lt : MEMORY_BYTES = 2 ^ 24 := rfl
    have ha1 := hu2_out (W (rowBase + 0)) (fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by omega : rowBase + 0 < 2 ^ 64)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    have ha2 := hu3_out (W (rowBase + 0)) (fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by omega : rowBase + 0 < 2 ^ 64)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    rw [ha2, ha1, Nat.mod_eq_of_lt hw]
    rw [Nat.mul_zero, Nat.add_zero] at hm00; exact hm00
  have hm01_u3 : u3.getMem (W (rowBase + 8)) = W ((radixWords (w % modulus)).2.1) := by
    have hmem_lt : MEMORY_BYTES = 2 ^ 24 := rfl
    have ha1 := hu2_out (W (rowBase + 8)) (fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by omega : rowBase + 8 < 2 ^ 64)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    have ha2 := hu3_out (W (rowBase + 8)) (fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by omega : rowBase + 8 < 2 ^ 64)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    rw [ha2, ha1, Nat.mod_eq_of_lt hw]
    rw [Nat.mul_zero, Nat.add_zero] at hm01; exact hm01
  have hm02_u3 : u3.getMem (W (rowBase + 16)) = W ((radixWords (w % modulus)).2.2) := by
    have hmem_lt : MEMORY_BYTES = 2 ^ 24 := rfl
    have ha1 := hu2_out (W (rowBase + 16)) (fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by omega : rowBase + 16 < 2 ^ 64)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    have ha2 := hu3_out (W (rowBase + 16)) (fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by omega : rowBase + 16 < 2 ^ 64)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    rw [ha2, ha1, Nat.mod_eq_of_lt hw]
    rw [Nat.mul_zero, Nat.add_zero] at hm02; exact hm02
  have hm10_u3 : u3.getMem (W (rowBase + 24)) = W ((radixWords w1).1) := by
    have hmem_lt : MEMORY_BYTES = 2 ^ 24 := rfl
    have ha2 := hu3_out (W (rowBase + 24)) (fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by omega : rowBase + 24 < 2 ^ 64)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    rw [ha2]; exact hm10
  have hm11_u3 : u3.getMem (W (rowBase + 32)) = W ((radixWords w1).2.1) := by
    have hmem_lt : MEMORY_BYTES = 2 ^ 24 := rfl
    have ha2 := hu3_out (W (rowBase + 32)) (fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by omega : rowBase + 32 < 2 ^ 64)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    rw [ha2]; exact hm11
  have hm12_u3 : u3.getMem (W (rowBase + 40)) = W ((radixWords w1).2.2) := by
    have hmem_lt : MEMORY_BYTES = 2 ^ 24 := rfl
    have ha2 := hu3_out (W (rowBase + 40)) (fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by omega : rowBase + 40 < 2 ^ 64)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    rw [ha2]; exact hm12
  have hm0q_u3 : u3.getMem (W (rowBase + 72)) = W ((w % modulus) * 2 ^ 64 / modulus) := by
    have hmem_lt : MEMORY_BYTES = 2 ^ 24 := rfl
    have ha1 := hu2_out (W (rowBase + 72)) (fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by omega : rowBase + 72 < 2 ^ 64)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    have ha2 := hu3_out (W (rowBase + 72)) (fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by omega : rowBase + 72 < 2 ^ 64)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    rw [ha2, ha1, Nat.mod_eq_of_lt hw]
    rw [Nat.mul_zero, Nat.add_zero] at hm0q; exact hm0q
  have hm1q_u3 : u3.getMem (W (rowBase + 80)) = W (w1 * 2 ^ 64 / modulus) := by
    have hmem_lt : MEMORY_BYTES = 2 ^ 24 := rfl
    have ha2 := hu3_out (W (rowBase + 80)) (fun r hr => by
      rw [bv_ofNat_toNat_of_lt (by omega : rowBase + 80 < 2 ^ 64)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    rw [ha2]; exact hm1q
  have hmat_u3 : MatrixRowAt u3 rowBase w :=
    matrixRowAt_of_words hm00_u3 hm01_u3 hm02_u3 hm10_u3 hm11_u3 hm12_u3
      (hw2_eq ▸ hm20) (hw2_eq ▸ hm21) (hw2_eq ▸ hm22)
      hm0q_u3 hm1q_u3 (hw2_eq ▸ hm2q)
  refine ⟨u3, 4 + st0 + st1 + st2, 4 + cyc0 + cyc1 + cyc2, by omega, by omega,
    ((hrunH.trans hrun0).trans hrun1).trans hrun2, hu3_pc,
    hu3_s6, hmat_u3, hregs_su2.trans hu3_regs (fun _ h => h) (fun _ h => h), ?_⟩
  · intro a ha
    have ha' := ha _ (List.mem_singleton.mpr rfl)
    have hr0 : ∀ rng ∈ [(rowBase + 24 * 0, rowBase + 24 * 1), (rowBase + 72 + 8 * 0, rowBase + 72 + 8 * 1)],
        a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
      intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
    have hr1 : ∀ rng ∈ [(rowBase + 24 * 1, rowBase + 24 * 2), (rowBase + 72 + 8 * 1, rowBase + 72 + 8 * 2)],
        a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
      intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
    have hr2 : ∀ rng ∈ [(rowBase + 24 * 2, rowBase + 24 * 3), (rowBase + 72 + 8 * 2, rowBase + 72 + 8 * 3)],
        a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
      intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega
    rw [hu3_out a hr2, hu2_out a hr1, hu1_out a hr0, SymState.memEq_of_nil (st := nttRowHeadBlock.res.st) rfl s _ a]

theorem ntt_table_rows_run {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    (h4 : base.toNat % 4 = 0) (hb64 : base.toNat + 4 * 181 < 2 ^ 64)
    (tblBase mul : Nat) (htbl8 : tblBase % 8 = 0) (hmul : mul < 2 ^ 128) (hbm : modulus * mul < 2 ^ 256) :
    ∀ (rem i : Nat) (s : MachineState),
      1 ≤ rem → tblBase + 96 * (i + rem) ≤ MEMORY_BYTES →
      s.pc = base + 4 * 46 → SynthConsts s →
      (s.getReg .x26).toNat % 2 = 0 →
      s.getReg .x22 = W (tblBase + 96 * i) →
      s.getReg .x23 = W (mul % 2 ^ 64) →
      s.getReg .x24 = W (mul / 2 ^ 64) →
      s.getReg .x25 = W rem →
      s.getReg .x15 = W ((mul ^ i % modulus) % 2 ^ 64) →
      s.getReg .x16 = W (((mul ^ i % modulus) / 2 ^ 64) % 2 ^ 64) →
      s.getReg .x17 = W ((mul ^ i % modulus) / 2 ^ 128) →
      ∃ t steps cyc,
        steps ≤ rem * 764 + (rem - 1) * 218 + 1 ∧
        cyc ≤ rem * 920 + (rem - 1) * 272 + 1 ∧
        Steps im s steps cyc t ∧ t.pc = s.getReg .x26 ∧
        t.getReg .x22 = W (tblBase + 96 * (i + rem)) ∧
        (∀ k, i ≤ k → k < i + rem → MatrixRowAt t (tblBase + 96 * k) (mul ^ k % modulus)) ∧
        RegsPreserved [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14,
          .x15, .x16, .x17, .x22, .x25, .x27, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(tblBase + 96 * i, tblBase + 96 * (i + rem))] s t := by
  intro rem
  induction rem with
  | zero => intro i s hge; omega
  | succ rem' ih =>
    intro i s _ hbound hp hconst hs10_even hs6 hs7 hs8 hs9 ha5 ha6 ha7
    have hmem_lt : MEMORY_BYTES = 2 ^ 24 := rfl
    have hw_lt : mul ^ i % modulus < modulus := Nat.mod_lt _ ntt_mod_pos
    obtain ⟨u1, st_r, cyc_r, hst_r, hcyc_r, hrun_r, hu1_pc, hu1_s6, hmat_i, hu1_regs, hu1_out⟩ :=
      ntt_row_run hc h4 hb64 hp hconst (rowBase := tblBase + 96 * i) (by omega) (by omega)
        hw_lt hs6 ha5 ha6 ha7
    have hu1_const : SynthConsts u1 :=
      ⟨hu1_regs _ (by decide) |>.trans hconst.1, hu1_regs _ (by decide) |>.trans hconst.2.1,
       hu1_regs _ (by decide) |>.trans hconst.2.2.1, hu1_regs _ (by decide) |>.trans hconst.2.2.2.1,
       hu1_regs _ (by decide) |>.trans hconst.2.2.2.2.1, hu1_regs _ (by decide) |>.trans hconst.2.2.2.2.2⟩
    have hu1_s9 : u1.getReg .x25 = W (rem' + 1) := (hu1_regs .x25 (by decide)).trans hs9
    have hcodeNH : CodeAt im (base + 4 * 83) nttNextWHeadCode :=
      CodeAt.sub hc 83 3 (by decide)
    let u2 := nttNextWHeadBlock.res.st.toState u1 (nttNextWHeadBlock.res.pc.eval u1 + ((base + 4 * 83) - 0x1000#64))
    have hrunNH : Steps im u1 3 3 u2 :=
      symRun_reloc nttNextWHeadBlock (by decide) hcodeNH u1 hu1_pc (by simp [Result.obligs, nttNextWHeadBlock.res, Oblig.all])
    have hu2_pres : RegsPreserved [.x22, .x25] u1 u2 := SymState.regsPreserved rfl u1 _
    have hu2_s6 : u2.getReg .x22 = W (tblBase + 96 * (i + 1)) := by
      simp only [u2, SymState.toState_getReg, nttNextWHeadBlock.res, RegFile.get, E.eval, BinOp.eval, hu1_s6]
      change W (tblBase + 96 * i + 72) + W 24 = W (tblBase + 96 * (i + 1))
      rw [← BitVec.ofNat_add]; apply congrArg W; omega
    have hu2_s9 : u2.getReg .x25 = W rem' := by
      simp only [u2, SymState.toState_getReg, nttNextWHeadBlock.res, RegFile.get, E.eval, BinOp.eval, hu1_s9]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : rem' + 1 < 2 ^ 64),
        show (18446744073709551615#64 : Word).toNat = 2 ^ 64 - 1 from rfl,
        bv_ofNat_toNat_of_lt (by omega : rem' < 2 ^ 64),
        show rem' + 1 + (2 ^ 64 - 1) = rem' + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    cases rem' with
    | zero =>
      have hu2_pc : u2.pc = base + 4 * 96 := by
        have hbr : (W (0 + 1) + 18446744073709551615#64 == 0#64) = true := rfl
        have hev : nttNextWHeadBlock.res.pc.eval u1 =
            if (W (0 + 1) + 18446744073709551615#64 == 0#64) = true then 0x1000#64 + 4 * 13 else 0x1000#64 + 4 * 3 := by
          simp only [nttNextWHeadBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu1_s9]; rfl
        dsimp only [u2]
        rw [SymState.toState_pc, hev, hbr, if_pos rfl]
        exact bv_reloc_off base _ _ _ rfl
      have hcodeDone : CodeAt im (base + 4 * 96) [0x000d0067#32] :=
        CodeAt.sub hc 96 1 (by decide)
      have hfetchDone : fetch im u2 = some (.base (.JALR .x0 .x26 0#12)) := by
        rw [CodeAt.fetch_at hcodeDone 0 0x000d0067#32 rfl u2 (hu2_pc.trans (BitVec.add_zero _).symm)]; rfl
      have hrunDone : Steps im u2 1 1 (u2.setPC (u2.getReg .x26 &&& ~~~1#64)) := Steps.of_jalr_reg hfetchDone
      have hregs_su2 : RegsPreserved [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14,
          .x22, .x25, .x27, .x28, .x29, .x30, .x31] s u2 :=
        hu1_regs.trans hu2_pres (fun _ hr => reg_mem_of_subset (by decide) hr)
          (fun _ hr => reg_mem_of_subset (by decide) hr)
      have hu2_s10 : u2.getReg .x26 = s.getReg .x26 := hregs_su2 .x26 (by decide)
      have hpc_final : u2.getReg .x26 &&& ~~~1#64 = s.getReg .x26 := by
        rw [hu2_s10, even_and_not_one hs10_even]
      refine ⟨u2.setPC (u2.getReg .x26 &&& ~~~1#64), st_r + 3 + 1, cyc_r + 3 + 1,
        by omega, by omega,
        (hrun_r.trans hrunNH).trans hrunDone, by dsimp only [MachineState.setPC]; exact hpc_final,
        by rw [MachineState.getReg_setPC]; exact hu2_s6, ?_,
        hregs_su2.trans (setPC_regsPreserved _ u2 _) (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ h => h), ?_⟩
      · intro k hki hklt
        obtain rfl : k = i := by omega
        intro j hj
        rw [MachineState.getMem_setPC, SymState.memEq_of_nil (st := nttNextWHeadBlock.res.st) rfl u1 _]
        exact hmat_i j hj
      · intro a ha
        rw [MachineState.getMem_setPC, SymState.memEq_of_nil (st := nttNextWHeadBlock.res.st) rfl u1 _ a]
        exact hu1_out a ha
    | succ rem'' =>
      have hne0 : (W (rem'' + 1) == 0#64) = false := by
        rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
        intro h
        have hnat := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega : rem'' + 1 < 2 ^ 64)] at hnat
        exact Nat.succ_ne_zero rem'' hnat
      have hu2_pc : u2.pc = base + 4 * 86 := by
        have hsub : W (rem'' + 1 + 1) + 18446744073709551615#64 = W (rem'' + 1) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : rem'' + 2 < 2 ^ 64),
            show (18446744073709551615#64 : Word).toNat = 2 ^ 64 - 1 from rfl,
            bv_ofNat_toNat_of_lt (by omega : rem'' + 1 < 2 ^ 64),
            show rem'' + 1 + 1 + (2 ^ 64 - 1) = (rem'' + 1) + 2 ^ 64 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hev : nttNextWHeadBlock.res.pc.eval u1 =
            if (W (rem'' + 1 + 1) + 18446744073709551615#64 == 0#64) = true then 0x1000#64 + 4 * 13 else 0x1000#64 + 4 * 3 := by
          simp only [nttNextWHeadBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu1_s9]; rfl
        dsimp only [u2]
        rw [SymState.toState_pc, hev, hsub, hne0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hcodeNM : CodeAt im (base + 4 * 86) nttNextWMulCode :=
        CodeAt.sub hc 86 5 (by decide)
      let u3 := nttNextWMulBlock.res.st.toState u2 (nttNextWMulBlock.res.pc.eval u2 + ((base + 4 * 86) - 0x1000#64))
      have hrunNM : Steps im u2 5 5 u3 :=
        symRun_reloc nttNextWMulBlock (by decide) hcodeNM u2 hu2_pc (by simp [Result.obligs, nttNextWMulBlock.res, Oblig.all])
      have hu3_pc : u3.pc = base + 4 * 91 := by
        simp only [u3, SymState.toState_pc, nttNextWMulBlock.res, E.eval]
        exact bv_reloc_off base _ _ _ rfl
      have hcodeJ : CodeAt im (base + 4 * 91) [0x018000ef#32] :=
        CodeAt.sub hc 91 1 (by decide)
      have hfetchJ : fetch im u3 = some (.base (.JAL .x1 24#21)) := by
        rw [CodeAt.fetch_at hcodeJ 0 0x018000ef#32 rfl u3 (hu3_pc.trans (BitVec.add_zero _).symm)]; rfl
      let u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 24#21)
      have hrunJ : Steps im u3 1 1 u4 := Steps.of_jal_reg hfetchJ
      have hu4_pc : u4.pc = base + 4 * 97 := by
        dsimp only [u4]; change u3.pc + signExtend21 24#21 = _; rw [hu3_pc, BitVec.add_assoc]; rfl
      have hu4_ra : u4.getReg .x1 = base + 4 * 92 := by
        dsimp only [u4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3_pc, BitVec.add_assoc]; rfl
      have hu4_ra_even : (u4.getReg .x1).toNat % 2 = 0 := by
        rw [hu4_ra]; exact base_add_4k_even h4 92 (by omega)
      have hregs_su2 : RegsPreserved [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14,
          .x22, .x25, .x27, .x28, .x29, .x30, .x31] s u2 :=
        hu1_regs.trans hu2_pres (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ hr => reg_mem_of_subset (by decide) hr)
      have hu3_pres : RegsPreserved [.x10, .x11, .x12, .x13, .x14] u2 u3 := SymState.regsPreserved rfl u2 _
      have hu2_const : SynthConsts u2 :=
        ⟨hregs_su2 _ (by decide) |>.trans hconst.1, hregs_su2 _ (by decide) |>.trans hconst.2.1,
         hregs_su2 _ (by decide) |>.trans hconst.2.2.1, hregs_su2 _ (by decide) |>.trans hconst.2.2.2.1,
         hregs_su2 _ (by decide) |>.trans hconst.2.2.2.2.1, hregs_su2 _ (by decide) |>.trans hconst.2.2.2.2.2⟩
      have hu3_const : SynthConsts u3 :=
        ⟨hu3_pres _ (by decide) |>.trans hu2_const.1, hu3_pres _ (by decide) |>.trans hu2_const.2.1,
         hu3_pres _ (by decide) |>.trans hu2_const.2.2.1, hu3_pres _ (by decide) |>.trans hu2_const.2.2.2.1,
         hu3_pres _ (by decide) |>.trans hu2_const.2.2.2.2.1, hu3_pres _ (by decide) |>.trans hu2_const.2.2.2.2.2⟩
      have hu4_const : SynthConsts u4 :=
        ⟨(jal_getReg_ne _ _ _ (by decide)).trans hu3_const.1,
         (jal_getReg_ne _ _ _ (by decide)).trans hu3_const.2.1,
         (jal_getReg_ne _ _ _ (by decide)).trans hu3_const.2.2.1,
         (jal_getReg_ne _ _ _ (by decide)).trans hu3_const.2.2.2.1,
         (jal_getReg_ne _ _ _ (by decide)).trans hu3_const.2.2.2.2.1,
         (jal_getReg_ne _ _ _ (by decide)).trans hu3_const.2.2.2.2.2⟩
      have hu3_args : u3.getReg .x10 = W ((mul ^ i % modulus) % 2 ^ 64) ∧
          u3.getReg .x11 = W (((mul ^ i % modulus) / 2 ^ 64) % 2 ^ 64) ∧
          u3.getReg .x12 = W ((mul ^ i % modulus) / 2 ^ 128) ∧
          u3.getReg .x13 = W (mul % 2 ^ 64) ∧
          u3.getReg .x14 = W (mul / 2 ^ 64) := by
        have ha5' := hregs_su2 .x15 (by decide) |>.trans ha5
        have ha6' := hregs_su2 .x16 (by decide) |>.trans ha6
        have ha7' := hregs_su2 .x17 (by decide) |>.trans ha7
        have hs7' := hregs_su2 .x23 (by decide) |>.trans hs7
        have hs8' := hregs_su2 .x24 (by decide) |>.trans hs8
        simp only [u3, SymState.toState_getReg, nttNextWMulBlock.res, RegFile.get, E.eval, ha5', ha6', ha7', hs7', hs8']
        exact ⟨trivial, trivial, trivial, trivial, trivial⟩
      obtain ⟨u5, st_mm, cyc_mm, hst_mm, hcyc_mm, hrun_mm, hu5_pc, hu5_10, hu5_11, hu5_12, hu5_regs, hu5_mem⟩ :=
        mulmod_run hc h4 hb64 hu4_pc hu4_const hu4_ra_even hw_lt hmul hbm
          (jal_getReg_ne _ _ _ (by decide) |>.trans hu3_args.1)
          (jal_getReg_ne _ _ _ (by decide) |>.trans hu3_args.2.1)
          (jal_getReg_ne _ _ _ (by decide) |>.trans hu3_args.2.2.1)
          (jal_getReg_ne _ _ _ (by decide) |>.trans hu3_args.2.2.2.1)
          (jal_getReg_ne _ _ _ (by decide) |>.trans hu3_args.2.2.2.2)
      rw [hu4_ra] at hu5_pc
      have hpow_succ : ((mul ^ i % modulus) * mul) % modulus = mul ^ (i + 1) % modulus := by
        rw [Nat.mod_mul_mod, pow_succ]
      rw [hpow_succ] at hu5_10 hu5_11 hu5_12
      have hcodeNP : CodeAt im (base + 4 * 92) nttNextWPostCode :=
        CodeAt.sub hc 92 4 (by decide)
      let u6 := nttNextWPostBlock.res.st.toState u5 (nttNextWPostBlock.res.pc.eval u5 + ((base + 4 * 92) - 0x1000#64))
      have hrunNP : Steps im u5 4 4 u6 :=
        symRun_reloc nttNextWPostBlock (by decide) hcodeNP u5 hu5_pc (by simp [Result.obligs, nttNextWPostBlock.res, Oblig.all])
      have hu6_pc : u6.pc = base + 4 * 46 := by
        simp only [u6, SymState.toState_pc, nttNextWPostBlock.res, E.eval]
        exact bv_reloc_off base _ _ _ rfl
      have hu6_pres : RegsPreserved [.x15, .x16, .x17] u5 u6 := SymState.regsPreserved rfl u5 _
      have hpres_u2_u6 : RegsPreserved [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x31] u2 u6 := by
        intro r hr
        have ha : r ∉ [Reg.x15, .x16, .x17] := reg_not_mem_of_subset (by decide) hr
        have hb : r ∉ [Reg.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x31] := reg_not_mem_of_subset (by decide) hr
        have h3' : r ∉ [Reg.x10, .x11, .x12, .x13, .x14] := reg_not_mem_of_subset (by decide) hr
        exact (hu6_pres r ha).trans ((hu5_regs r hb).trans ((jal_getReg_ne _ _ _ (fun e => hr (by subst e; decide))).trans
          (hu3_pres r h3')))
      have hu6_const : SynthConsts u6 :=
        ⟨hpres_u2_u6 _ (by decide) |>.trans hu2_const.1, hpres_u2_u6 _ (by decide) |>.trans hu2_const.2.1,
         hpres_u2_u6 _ (by decide) |>.trans hu2_const.2.2.1, hpres_u2_u6 _ (by decide) |>.trans hu2_const.2.2.2.1,
         hpres_u2_u6 _ (by decide) |>.trans hu2_const.2.2.2.2.1, hpres_u2_u6 _ (by decide) |>.trans hu2_const.2.2.2.2.2⟩
      have hu6_s10 : (u6.getReg .x26).toNat % 2 = 0 := by
        rw [hpres_u2_u6 .x26 (by decide), hregs_su2 .x26 (by decide)]; exact hs10_even
      have hu6_a5 : u6.getReg .x15 = W ((mul ^ (i + 1) % modulus) % 2 ^ 64) := by
        simp only [u6, SymState.toState_getReg, nttNextWPostBlock.res, RegFile.get, E.eval, hu5_10]
      have hu6_a6 : u6.getReg .x16 = W (((mul ^ (i + 1) % modulus) / 2 ^ 64) % 2 ^ 64) := by
        simp only [u6, SymState.toState_getReg, nttNextWPostBlock.res, RegFile.get, E.eval, hu5_11]
      have hu6_a7 : u6.getReg .x17 = W ((mul ^ (i + 1) % modulus) / 2 ^ 128) := by
        simp only [u6, SymState.toState_getReg, nttNextWPostBlock.res, RegFile.get, E.eval, hu5_12]
      have hmem_u1_u6 : ∀ a, u6.getMem a = u1.getMem a := fun a => by
        rw [SymState.memEq_of_nil (st := nttNextWPostBlock.res.st) rfl u5 _ a, hu5_mem a, jal_getMem,
          SymState.memEq_of_nil (st := nttNextWMulBlock.res.st) rfl u2 _ a,
          SymState.memEq_of_nil (st := nttNextWHeadBlock.res.st) rfl u1 _ a]
      obtain ⟨t, st_ih, cyc_ih, hst_ih, hcyc_ih, hrun_ih, htpc, hts6, htmat, htregs, htout⟩ :=
        ih (i + 1) u6 (by omega) (by omega) hu6_pc hu6_const hu6_s10
          ((hpres_u2_u6 .x22 (by decide)).trans hu2_s6)
          ((hpres_u2_u6 .x23 (by decide)).trans ((hregs_su2 .x23 (by decide)).trans hs7))
          ((hpres_u2_u6 .x24 (by decide)).trans ((hregs_su2 .x24 (by decide)).trans hs8))
          ((hpres_u2_u6 .x25 (by decide)).trans hu2_s9)
          hu6_a5 hu6_a6 hu6_a7
      have hsteps_bound : st_r + 3 + 5 + 1 + st_mm + 4 + st_ih ≤
          (rem'' + 1 + 1) * 764 + (rem'' + 1 + 1 - 1) * 218 + 1 := by
        have hstep_ih : st_ih ≤ (rem'' + 1) * 764 + rem'' * 218 + 1 := by simpa using hst_ih
        omega
      have hcyc_bound : cyc_r + 3 + 5 + 1 + cyc_mm + 4 + cyc_ih ≤
          (rem'' + 1 + 1) * 920 + (rem'' + 1 + 1 - 1) * 272 + 1 := by
        have hcyc_ih' : cyc_ih ≤ (rem'' + 1) * 920 + rem'' * 272 + 1 := by simpa using hcyc_ih
        omega
      have hregs_su6 : RegsPreserved [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14,
          .x15, .x16, .x17, .x22, .x25, .x27, .x28, .x29, .x30, .x31] s u6 :=
        hregs_su2.trans hpres_u2_u6 (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ hr => reg_mem_of_subset (by decide) hr)
      refine ⟨t, st_r + 3 + 5 + 1 + st_mm + 4 + st_ih, cyc_r + 3 + 5 + 1 + cyc_mm + 4 + cyc_ih,
        hsteps_bound, hcyc_bound,
        ((((((hrun_r.trans hrunNH).trans hrunNM).trans hrunJ).trans hrun_mm).trans hrunNP).trans hrun_ih),
        htpc.trans (hregs_su6 .x26 (by decide)),
        by rw [show i + (rem'' + 1 + 1) = i + 1 + (rem'' + 1) by omega]; exact hts6, ?_,
        hregs_su6.trans htregs (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hki hklt
        by_cases hkeq : k = i
        · subst hkeq
          intro j hj
          have hout : (W (tblBase + 96 * k + 8 * j)).toNat < tblBase + 96 * (k + 1) ∨
              tblBase + 96 * (k + 1 + (rem'' + 1)) ≤ (W (tblBase + 96 * k + 8 * j)).toNat := by
            rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hbound; omega)]; omega
          have heq_t := htout (W (tblBase + 96 * k + 8 * j)) (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hout)
          rw [heq_t, hmem_u1_u6]
          exact hmat_i j hj
        · exact htmat k (by omega) (by omega)
      · intro a ha
        have ha' := ha _ (List.mem_singleton.mpr rfl)
        have h1 := htout a (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega)
        have h2 := hu1_out a (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega)
        rw [h1, hmem_u1_u6, h2]

theorem ntt_table_run {im : Image} {base : Word} (hc : CodeAt im base nttBodyCode)
    (h4 : base.toNat % 4 = 0) (hb64 : base.toNat + 4 * 181 < 2 ^ 64)
    {tblBase mul n : Nat} (htbl8 : tblBase % 8 = 0) (hn1 : 1 ≤ n) (hn2 : tblBase + 96 * n ≤ MEMORY_BYTES)
    (hmul : mul < 2 ^ 128) (hbm : modulus * mul < 2 ^ 256)
    {s : MachineState} (hp : s.pc = base + 4 * 43) (hconst : SynthConsts s)
    (hs10_even : (s.getReg .x26).toNat % 2 = 0)
    (hs6 : s.getReg .x22 = W tblBase)
    (hs7 : s.getReg .x23 = W (mul % 2 ^ 64))
    (hs8 : s.getReg .x24 = W (mul / 2 ^ 64))
    (hs9 : s.getReg .x25 = W n) :
    ∃ t steps cyc,
      steps ≤ n * 764 + (n - 1) * 218 + 4 ∧
      cyc ≤ n * 920 + (n - 1) * 272 + 4 ∧
      Steps im s steps cyc t ∧ t.pc = s.getReg .x26 ∧
      t.getReg .x22 = W (tblBase + 96 * n) ∧
      (∀ k < n, MatrixRowAt t (tblBase + 96 * k) (mul ^ k % modulus)) ∧
      RegsPreserved [.x1, .x3, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14,
        .x15, .x16, .x17, .x22, .x25, .x27, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(tblBase, tblBase + 96 * n)] s t := by
  have hcodeTI : CodeAt im (base + 4 * 43) nttTableInitCode :=
    CodeAt.sub hc 43 3 (by decide)
  let u := nttTableInitBlock.res.st.toState s (nttTableInitBlock.res.pc.eval s + ((base + 4 * 43) - 0x1000#64))
  have hrunTI : Steps im s 3 3 u :=
    symRun_reloc nttTableInitBlock (by decide) hcodeTI s hp (by simp [Result.obligs, nttTableInitBlock.res, Oblig.all])
  have hupc : u.pc = base + 4 * 46 := by
    simp only [u, SymState.toState_pc, nttTableInitBlock.res, E.eval]
    exact bv_reloc_off base _ _ _ rfl
  have hupres : RegsPreserved [.x15, .x16, .x17] s u := SymState.regsPreserved rfl s _
  have hu_const : SynthConsts u :=
    ⟨hupres _ (by decide) |>.trans hconst.1, hupres _ (by decide) |>.trans hconst.2.1,
     hupres _ (by decide) |>.trans hconst.2.2.1, hupres _ (by decide) |>.trans hconst.2.2.2.1,
     hupres _ (by decide) |>.trans hconst.2.2.2.2.1, hupres _ (by decide) |>.trans hconst.2.2.2.2.2⟩
  have hu_a5 : u.getReg .x15 = W ((mul ^ 0 % modulus) % 2 ^ 64) := by
    rw [pow_zero, Nat.mod_eq_of_lt (by decide : 1 < modulus)]
    simp only [u, SymState.toState_getReg, nttTableInitBlock.res, RegFile.get, E.eval]; rfl
  have hu_a6 : u.getReg .x16 = W (((mul ^ 0 % modulus) / 2 ^ 64) % 2 ^ 64) := by
    rw [pow_zero, Nat.mod_eq_of_lt (by decide : 1 < modulus)]
    simp only [u, SymState.toState_getReg, nttTableInitBlock.res, RegFile.get, E.eval]; rfl
  have hu_a7 : u.getReg .x17 = W ((mul ^ 0 % modulus) / 2 ^ 128) := by
    rw [pow_zero, Nat.mod_eq_of_lt (by decide : 1 < modulus)]
    simp only [u, SymState.toState_getReg, nttTableInitBlock.res, RegFile.get, E.eval]; rfl
  obtain ⟨t, st_r, cyc_r, hst_r, hcyc_r, hrun_r, htpc, hts6, htmat, htregs, htout⟩ :=
    ntt_table_rows_run hc h4 hb64 tblBase mul htbl8 hmul hbm n 0 u hn1 (by simpa using hn2)
      hupc hu_const (by rw [hupres .x26 (by decide)]; exact hs10_even)
      (by simpa using (hupres .x22 (by decide)).trans hs6)
      ((hupres .x23 (by decide)).trans hs7)
      ((hupres .x24 (by decide)).trans hs8)
      ((hupres .x25 (by decide)).trans hs9)
      hu_a5 hu_a6 hu_a7
  refine ⟨t, 3 + st_r, 3 + cyc_r, by omega, by omega, hrunTI.trans hrun_r,
    htpc.trans (hupres .x26 (by decide)), by simpa using hts6,
    fun k hk => htmat k (Nat.zero_le k) (by simpa using hk),
    hupres.trans htregs (fun _ hr => reg_mem_of_subset (by decide) hr) (fun _ h => h),
    fun a ha => by rw [htout a (by simpa using ha), SymState.memEq_of_nil (st := nttTableInitBlock.res.st) rfl s _ a]⟩

private theorem list_drop_append_add {α : Type _} (l₁ l₂ : List α) (k : Nat) :
    (l₁ ++ l₂).drop (l₁.length + k) = l₂.drop k := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

theorem ntt_synth_run {im : Image} {base : Word} {nttBase : Nat}
    (hbase_ok : nttBase = 0xfe4b30 ∨ nttBase = 0xfb1340)
    (hc : CodeAt im base (nttSynthCode nttBase))
    (h4 : base.toNat % 4 = 0) (hb64 : base.toNat + 4 * 199 < 2 ^ 64)
    {s : MachineState} (hp : s.pc = base) :
    ∃ t steps cyc, steps ≤ 1118150 ∧ cyc ≤ 1357250 ∧
      Steps im s steps cyc t ∧ t.pc = base + 4 * 199 ∧
      t.getReg .x22 = W (nttBase + 109400) ∧
      DataAt Ntt.data nttBase t ∧
      MemEqOutside [(nttBase, nttBase + 109400)] s t := by
  have hnb8 : nttBase % 8 = 0 := by rcases hbase_ok with rfl | rfl <;> decide
  have hnbhi : nttBase + 109400 ≤ MEMORY_BYTES := by
    unfold MEMORY_BYTES; rcases hbase_ok with rfl | rfl <;> decide
  have hc_len : (nttSynthCode nttBase).length = 199 := nttSynthCode_length nttBase hbase_ok
  have hlenA : nttInitACode.length = 16 := rfl
  have hlenLi : (li32S6Code nttBase).length = 2 := by rcases hbase_ok with rfl | rfl <;> rfl
  have hlenBody : nttBodyCode.length = 181 := rfl
  have hcA : CodeAt im base nttInitACode := by
    have hsub := CodeAt.sub hc 0 16 (by rw [hc_len]; decide)
    have htake : ((nttSynthCode nttBase).drop 0).take 16 = nttInitACode := by
      change (nttInitACode ++ li32S6Code nttBase ++ nttBodyCode).take 16 = nttInitACode
      rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [BitVec.add_zero, htake] at hsub; exact hsub
  have hcLi : CodeAt im (base + 4 * 16) (li32S6Code nttBase) := by
    have hsub := CodeAt.sub hc 16 2 (by rw [hc_len]; decide)
    have htake : ((nttSynthCode nttBase).drop 16).take 2 = li32S6Code nttBase := by
      change ((nttInitACode ++ (li32S6Code nttBase ++ nttBodyCode)).drop 16).take 2 = li32S6Code nttBase
      rw [← Nat.add_zero 16, ← hlenA, list_drop_append_add, List.drop_zero,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [htake] at hsub; exact hsub
  have hcBody : CodeAt im (base + 4 * 18) nttBodyCode := by
    have hsub := CodeAt.sub hc 18 181 (by rw [hc_len])
    have htake : ((nttSynthCode nttBase).drop 18).take 181 = nttBodyCode := by
      change ((nttInitACode ++ li32S6Code nttBase ++ nttBodyCode).drop 18).take 181 = nttBodyCode
      have hl : (nttInitACode ++ li32S6Code nttBase).length = 18 := by rw [List.length_append, hlenA, hlenLi]
      rw [← Nat.add_zero 18, ← hl, list_drop_append_add, List.drop_zero, List.take_of_length_le (by omega)]
    rw [htake] at hsub; exact hsub
  have hbBody64 : (base + 4 * 18).toNat + 4 * 181 < 2 ^ 64 := by
    change (base + W (4 * 18)).toNat + 4 * 181 < 2 ^ 64
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide : 4 * 18 < 2 ^ 64)]; omega
  have h4Body : (base + 4 * 18).toNat % 4 = 0 := by
    change (base + W (4 * 18)).toNat % 4 = 0
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide : 4 * 18 < 2 ^ 64)]
    have : (base.toNat + 72) % 2 ^ 64 = base.toNat + 72 := Nat.mod_eq_of_lt (by omega)
    rw [this]; omega
  let u1 := nttInitABlock.res.st.toState s (nttInitABlock.res.pc.eval s + (base - 0x1000#64))
  have hrun1 : Steps im s 16 16 u1 :=
    symRun_reloc nttInitABlock (by decide) hcA s hp (by simp [Result.obligs, nttInitABlock.res, Oblig.all])
  have hu1_pc : u1.pc = base + 4 * 16 := by
    simp only [u1, SymState.toState_pc, nttInitABlock.res, E.eval]
    exact bv_reloc_eq base _ _ rfl
  have hu1_const : SynthConsts u1 := by
    simp only [SynthConsts, u1, SymState.toState_getReg, nttInitABlock.res, RegFile.get, E.eval]
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hli : ∃ u2, Steps im u1 2 2 u2 ∧ u2.pc = base + 4 * 18 ∧
      SynthConsts u2 ∧ u2.getReg .x22 = W nttBase ∧ ∀ a, u2.getMem a = u1.getMem a := by
    rcases hbase_ok with rfl | rfl
    · let u2 := li32S6KgBlock.res.st.toState u1 (li32S6KgBlock.res.pc.eval u1 + ((base + 4 * 16) - 0x1000#64))
      have hrun2 : Steps im u1 2 2 u2 :=
        symRun_reloc li32S6KgBlock (by decide) hcLi u1 hu1_pc (by simp [Result.obligs, li32S6KgBlock.res, Oblig.all])
      have hu2_pres : RegsPreserved [.x22] u1 u2 := SymState.regsPreserved rfl u1 _
      have hu2_pc : u2.pc = base + 4 * 18 := by
        simp only [u2, SymState.toState_pc, li32S6KgBlock.res, E.eval]
        exact bv_reloc_off base _ _ _ rfl
      exact ⟨u2, hrun2, hu2_pc,
        ⟨hu2_pres _ (by decide) |>.trans hu1_const.1, hu2_pres _ (by decide) |>.trans hu1_const.2.1,
         hu2_pres _ (by decide) |>.trans hu1_const.2.2.1, hu2_pres _ (by decide) |>.trans hu1_const.2.2.2.1,
         hu2_pres _ (by decide) |>.trans hu1_const.2.2.2.2.1, hu2_pres _ (by decide) |>.trans hu1_const.2.2.2.2.2⟩,
        by simp [u2, li32S6KgBlock.res, RegFile.get, E.eval],
        SymState.memEq_of_nil (st := li32S6KgBlock.res.st) rfl u1 _⟩
    · let u2 := li32S6SgBlock.res.st.toState u1 (li32S6SgBlock.res.pc.eval u1 + ((base + 4 * 16) - 0x1000#64))
      have hrun2 : Steps im u1 2 2 u2 :=
        symRun_reloc li32S6SgBlock (by decide) hcLi u1 hu1_pc (by simp [Result.obligs, li32S6SgBlock.res, Oblig.all])
      have hu2_pres : RegsPreserved [.x22] u1 u2 := SymState.regsPreserved rfl u1 _
      have hu2_pc : u2.pc = base + 4 * 18 := by
        simp only [u2, SymState.toState_pc, li32S6SgBlock.res, E.eval]
        exact bv_reloc_off base _ _ _ rfl
      exact ⟨u2, hrun2, hu2_pc,
        ⟨hu2_pres _ (by decide) |>.trans hu1_const.1, hu2_pres _ (by decide) |>.trans hu1_const.2.1,
         hu2_pres _ (by decide) |>.trans hu1_const.2.2.1, hu2_pres _ (by decide) |>.trans hu1_const.2.2.2.1,
         hu2_pres _ (by decide) |>.trans hu1_const.2.2.2.2.1, hu2_pres _ (by decide) |>.trans hu1_const.2.2.2.2.2⟩,
        by simp [u2, li32S6SgBlock.res, RegFile.get, E.eval],
        SymState.memEq_of_nil (st := li32S6SgBlock.res.st) rfl u1 _⟩
  obtain ⟨u2, hrun2, hu2_pc, hu2_const, hu2_s6, hu2_mem⟩ := hli
  have hcB : CodeAt im (base + 4 * 18) nttInitBCode := by
    have hsub := CodeAt.sub hcBody 0 23 (by decide)
    have htake : (nttBodyCode.drop 0).take 23 = nttInitBCode := rfl
    rw [BitVec.add_zero, htake] at hsub
    exact hsub
  have hobligB : nttInitBBlock.res.obligs u2 := by
    simp only [Result.obligs, nttInitBBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero, hu2_s6]
    have hm : MEMORY_BYTES = 2 ^ 24 := rfl
    have ha (k : Nat) (hk : k ≤ 48) (hk8 : k % 8 = 0) : accessValid (W nttBase + W k) 8 = true := by
      rw [bv_ofNat_add]; exact accessValid_of_align8 (by omega) (by omega)
    have h0 := ha 0 (by decide) (by decide)
    rw [show (W 0 : Word) = 0#64 from rfl, BitVec.add_zero] at h0
    simp [h0, ha 8 (by decide) (by decide), ha 16 (by decide) (by decide),
      ha 24 (by decide) (by decide), ha 32 (by decide) (by decide), ha 40 (by decide) (by decide),
      ha 48 (by decide) (by decide)]
  let u3 := nttInitBBlock.res.st.toState u2 (nttInitBBlock.res.pc.eval u2 + ((base + 4 * 18) - 0x1000#64))
  have hrunB : Steps im u2 23 23 u3 := symRun_reloc nttInitBBlock (by decide) hcB u2 hu2_pc hobligB
  have hu3_pc : u3.pc = (base + 4 * 18) + 4 * 23 := by
    simp only [u3, SymState.toState_pc, nttInitBBlock.res, E.eval]
    exact bv_reloc_eq (base + 4 * 18) _ _ rfl
  have hu3_pres : RegsPreserved [.x5, .x6, .x22, .x23, .x24, .x25] u2 u3 := SymState.regsPreserved rfl u2 _
  have hu3_const : SynthConsts u3 :=
    ⟨hu3_pres _ (by decide) |>.trans hu2_const.1, hu3_pres _ (by decide) |>.trans hu2_const.2.1,
     hu3_pres _ (by decide) |>.trans hu2_const.2.2.1, hu3_pres _ (by decide) |>.trans hu2_const.2.2.2.1,
     hu3_pres _ (by decide) |>.trans hu2_const.2.2.2.2.1, hu3_pres _ (by decide) |>.trans hu2_const.2.2.2.2.2⟩
  have hu3_out : MemEqOutside [(nttBase, nttBase + 56)] u2 u3 := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have hrng := ha _ (List.mem_singleton.mpr rfl)
    have hw_lt (k : Nat) (hk : k ≤ 48) : nttBase ≤ (W nttBase + W k).toNat ∧ (W nttBase + W k).toNat < nttBase + 56 := by
      rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hnbhi; omega)]; omega
    simp only [nttInitBBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Addr.eval, E.eval, hu2_s6]
      intro e; rw [e] at hrng
      have h := hw_lt 48 (by decide); change nttBase ≤ (W nttBase + 48#64).toNat ∧ (W nttBase + 48#64).toNat < nttBase + 56 at h; omega
    · simp only [Addr.eval, E.eval, hu2_s6]
      intro e; rw [e] at hrng
      have h := hw_lt 40 (by decide); change nttBase ≤ (W nttBase + 40#64).toNat ∧ (W nttBase + 40#64).toNat < nttBase + 56 at h; omega
    · simp only [Addr.eval, E.eval, hu2_s6]
      intro e; rw [e] at hrng
      have h := hw_lt 32 (by decide); change nttBase ≤ (W nttBase + 32#64).toNat ∧ (W nttBase + 32#64).toNat < nttBase + 56 at h; omega
    · simp only [Addr.eval, E.eval, hu2_s6]
      intro e; rw [e] at hrng
      have h := hw_lt 24 (by decide); change nttBase ≤ (W nttBase + 24#64).toNat ∧ (W nttBase + 24#64).toNat < nttBase + 56 at h; omega
    · simp only [Addr.eval, E.eval, hu2_s6]
      intro e; rw [e] at hrng
      have h := hw_lt 16 (by decide); change nttBase ≤ (W nttBase + 16#64).toNat ∧ (W nttBase + 16#64).toNat < nttBase + 56 at h; omega
    · simp only [Addr.eval, E.eval, hu2_s6]
      intro e; rw [e] at hrng
      have h := hw_lt 8 (by decide); change nttBase ≤ (W nttBase + 8#64).toNat ∧ (W nttBase + 8#64).toNat < nttBase + 56 at h; omega
    · simp only [Addr.eval, E.eval, BitVec.add_zero, hu2_s6]
      intro e; rw [e, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hnbhi; omega)] at hrng; omega
  have hu3_hdr : ∀ i (hi : i < 7), u3.getMem (W (nttBase + 8 * i)) = W (Ntt.headerWords[i]' (by rw [headerWords_len]; exact hi)) := by
    intro i hi
    have hhdr : Ntt.headerWords[i]' (by rw [headerWords_len]; exact hi) =
        if i = 0 then radix - 1
        else if i = 1 then 2 ^ 64 / 135
        else if i = 2 then high
        else if i = 3 then correction
        else if i = 4 then 64 * radix - 64 * correction
        else if i = 5 then 64 * radix - 64
        else 64 * high - 64 := by
      interval_cases i <;> rfl
    rw [hhdr]
    have hne (x y : Nat) (hx : x ≤ 48) (hy : y ≤ 48) (hxy : x ≠ y) : W (nttBase + x) ≠ W (nttBase + y) := by
      dsimp only [W]; rw [BitVec.ofNat_add, BitVec.ofNat_add]; exact bv_add_inj_nat (by omega) (by omega) hxy
    simp only [u3, SymState.toState_getMem, nttInitBBlock.res, memEval_cons, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, hu2_s6, hu2_const.2.1, hu2_const.2.2.1, hu2_const.2.2.2.2.1, hu2_const.2.2.2.2.2, bv_ofNat_add]
    interval_cases i <;> simp only [Nat.reduceEqDiff, ↓reduceIte]
    · rw [show (8 * 0 : Nat) = 0 from rfl,
        if_neg (hne 0 48 (by decide) (by decide) (by decide)), if_neg (hne 0 40 (by decide) (by decide) (by decide)),
        if_neg (hne 0 32 (by decide) (by decide) (by decide)), if_neg (hne 0 24 (by decide) (by decide) (by decide)),
        if_neg (hne 0 16 (by decide) (by decide) (by decide)), if_neg (hne 0 8 (by decide) (by decide) (by decide)),
        Nat.add_zero, if_pos rfl]
    · rw [if_neg (hne 8 48 (by decide) (by decide) (by decide)),
        if_neg (hne 8 40 (by decide) (by decide) (by decide)), if_neg (hne 8 32 (by decide) (by decide) (by decide)),
        if_neg (hne 8 24 (by decide) (by decide) (by decide)), if_neg (hne 8 16 (by decide) (by decide) (by decide))]
      decide
    · rw [if_neg (hne 16 48 (by decide) (by decide) (by decide)),
        if_neg (hne 16 40 (by decide) (by decide) (by decide)), if_neg (hne 16 32 (by decide) (by decide) (by decide)),
        if_neg (hne 16 24 (by decide) (by decide) (by decide))]
      decide
    · rw [if_neg (hne 24 48 (by decide) (by decide) (by decide)),
        if_neg (hne 24 40 (by decide) (by decide) (by decide)), if_neg (hne 24 32 (by decide) (by decide) (by decide))]
    · rw [if_neg (hne 32 48 (by decide) (by decide) (by decide)),
        if_neg (hne 32 40 (by decide) (by decide) (by decide))]
      decide
    · rw [if_neg (hne 40 48 (by decide) (by decide) (by decide))]
      decide
    · decide
  have hu3_s6 : u3.getReg .x22 = W (nttBase + 56) := by
    simp only [u3, SymState.toState_getReg, nttInitBBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_s6]
    rw [← BitVec.ofNat_add]
  have hu3_s7 : u3.getReg .x23 = W 2 := by
    simp only [u3, SymState.toState_getReg, nttInitBBlock.res, RegFile.get, E.eval]
  have hu3_s8 : u3.getReg .x24 = W 0 := by
    simp only [u3, SymState.toState_getReg, nttInitBBlock.res, RegFile.get, E.eval]
  have hu3_s9 : u3.getReg .x25 = W 627 := by
    simp only [u3, SymState.toState_getReg, nttInitBBlock.res, RegFile.get, E.eval]
  have hcJ0 : CodeAt im ((base + 4 * 18) + 4 * 23) [0x05000d6f#32] :=
    CodeAt.sub hcBody 23 1 (by decide)
  have hfJ0 : fetch im u3 = some (.base (.JAL .x26 80#21)) := by
    rw [CodeAt.fetch_at hcJ0 0 0x05000d6f#32 rfl u3 (hu3_pc.trans (BitVec.add_zero _).symm)]; rfl
  let u4 := (u3.setReg .x26 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 80#21)
  have hrunJ0 : Steps im u3 1 1 u4 := Steps.of_jal_reg hfJ0
  have hu4_pc : u4.pc = (base + 4 * 18) + 4 * 43 := by
    dsimp only [u4]; change u3.pc + signExtend21 80#21 = _; rw [hu3_pc, BitVec.add_assoc]; rfl
  have hu4_s10 : u4.getReg .x26 = (base + 4 * 18) + 4 * 24 := by
    dsimp only [u4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3_pc, BitVec.add_assoc]; rfl
  have hu4_s10_even : (u4.getReg .x26).toNat % 2 = 0 := by
    rw [hu4_s10]; exact base_add_4k_even h4Body 24 (by decide)
  have hu4_const : SynthConsts u4 :=
    ⟨by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu3_const.1,
     by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu3_const.2.1,
     by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu3_const.2.2.1,
     by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu3_const.2.2.2.1,
     by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu3_const.2.2.2.2.1,
     by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu3_const.2.2.2.2.2⟩
  obtain ⟨u5, st_t0, cyc_t0, hst_t0, hcyc_t0, hrun_t0, hu5_pc, hu5_s6, hmat_tw, hu5_regs, hu5_out⟩ :=
    ntt_table_run hcBody h4Body hbBody64 (tblBase := nttBase + 56) (mul := 2) (n := 627)
      (by omega) (by decide) (by unfold MEMORY_BYTES at hnbhi ⊢; omega) (by decide) ntt_two_prod_lt hu4_pc hu4_const
      hu4_s10_even
      (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu3_s6)
      (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu3_s7)
      (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu3_s8)
      (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu3_s9)
  rw [hu4_s10] at hu5_pc
  have hu5_const : SynthConsts u5 :=
    ⟨hu5_regs _ (by decide) |>.trans hu4_const.1, hu5_regs _ (by decide) |>.trans hu4_const.2.1,
     hu5_regs _ (by decide) |>.trans hu4_const.2.2.1, hu5_regs _ (by decide) |>.trans hu4_const.2.2.2.1,
     hu5_regs _ (by decide) |>.trans hu4_const.2.2.2.2.1, hu5_regs _ (by decide) |>.trans hu4_const.2.2.2.2.2⟩
  have hcC : CodeAt im ((base + 4 * 18) + 4 * 24) nttInitCCode :=
    CodeAt.sub hcBody 24 17 (by decide)
  let u6 := nttInitCBlock.res.st.toState u5 (nttInitCBlock.res.pc.eval u5 + (((base + 4 * 18) + 4 * 24) - 0x1000#64))
  have hrunC : Steps im u5 17 17 u6 :=
    symRun_reloc nttInitCBlock (by decide) hcC u5 hu5_pc (by simp [Result.obligs, nttInitCBlock.res, Oblig.all])
  have hu6_pc : u6.pc = (base + 4 * 18) + 4 * 41 := by
    simp only [u6, SymState.toState_pc, nttInitCBlock.res, E.eval]
    exact bv_reloc_off (base + 4 * 18) _ _ _ rfl
  have hu6_pres : RegsPreserved [.x23, .x24, .x25] u5 u6 := SymState.regsPreserved rfl u5 _
  have hu6_const : SynthConsts u6 :=
    ⟨hu6_pres _ (by decide) |>.trans hu5_const.1, hu6_pres _ (by decide) |>.trans hu5_const.2.1,
     hu6_pres _ (by decide) |>.trans hu5_const.2.2.1, hu6_pres _ (by decide) |>.trans hu5_const.2.2.2.1,
     hu6_pres _ (by decide) |>.trans hu5_const.2.2.2.2.1, hu6_pres _ (by decide) |>.trans hu5_const.2.2.2.2.2⟩
  have hu6_s6 : u6.getReg .x22 = W (nttBase + Ntt.twiddleOffset) := by
    have htw_eq : nttBase + 56 + 96 * 627 = nttBase + Ntt.twiddleOffset := rfl
    rw [← htw_eq]
    exact (hu6_pres .x22 (by decide)).trans hu5_s6
  have hu6_s7 : u6.getReg .x23 = W (Ntt.root1024 % 2 ^ 64) := by
    simp only [u6, SymState.toState_getReg, nttInitCBlock.res, RegFile.get, E.eval]; decide
  have hu6_s8 : u6.getReg .x24 = W (Ntt.root1024 / 2 ^ 64) := by
    simp only [u6, SymState.toState_getReg, nttInitCBlock.res, RegFile.get, E.eval]; decide
  have hu6_s9 : u6.getReg .x25 = W 512 := by
    simp only [u6, SymState.toState_getReg, nttInitCBlock.res, RegFile.get, E.eval]
  have hcJ1 : CodeAt im ((base + 4 * 18) + 4 * 41) [0x00800d6f#32] :=
    CodeAt.sub hcBody 41 1 (by decide)
  have hfJ1 : fetch im u6 = some (.base (.JAL .x26 8#21)) := by
    rw [CodeAt.fetch_at hcJ1 0 0x00800d6f#32 rfl u6 (hu6_pc.trans (BitVec.add_zero _).symm)]; rfl
  let u7 := (u6.setReg .x26 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 8#21)
  have hrunJ1 : Steps im u6 1 1 u7 := Steps.of_jal_reg hfJ1
  have hu7_pc : u7.pc = (base + 4 * 18) + 4 * 43 := by
    dsimp only [u7]; change u6.pc + signExtend21 8#21 = _; rw [hu6_pc, BitVec.add_assoc]; rfl
  have hu7_s10 : u7.getReg .x26 = (base + 4 * 18) + 4 * 42 := by
    dsimp only [u7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu6_pc, BitVec.add_assoc]; rfl
  have hu7_s10_even : (u7.getReg .x26).toNat % 2 = 0 := by
    rw [hu7_s10]; exact base_add_4k_even h4Body 42 (by decide)
  have hu7_const : SynthConsts u7 :=
    ⟨by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu6_const.1,
     by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu6_const.2.1,
     by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu6_const.2.2.1,
     by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu6_const.2.2.2.1,
     by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu6_const.2.2.2.2.1,
     by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu6_const.2.2.2.2.2⟩
  obtain ⟨u8, st_t1, cyc_t1, hst_t1, hcyc_t1, hrun_t1, hu8_pc, hu8_s6, hmat_td, _, hu8_out⟩ :=
    ntt_table_run hcBody h4Body hbBody64 (tblBase := nttBase + Ntt.twiddleOffset) (mul := Ntt.root1024) (n := 512)
      (by unfold Ntt.twiddleOffset; omega) (by decide)
      (by unfold Ntt.twiddleOffset; unfold MEMORY_BYTES at hnbhi ⊢; omega) ntt_root1024_lt ntt_root1024_prod_lt
      hu7_pc hu7_const hu7_s10_even
      (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu6_s6)
      (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu6_s7)
      (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu6_s8)
      (by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact hu6_s9)
  rw [hu7_s10] at hu8_pc
  have hcJ2 : CodeAt im ((base + 4 * 18) + 4 * 42) [0x22c0006f#32] :=
    CodeAt.sub hcBody 42 1 (by decide)
  have hfJ2 : fetch im u8 = some (.base (.JAL .x0 556#21)) := by
    rw [CodeAt.fetch_at hcJ2 0 0x22c0006f#32 rfl u8 (hu8_pc.trans (BitVec.add_zero _).symm)]; rfl
  have hrunJ2 : Steps im u8 1 1 (u8.setPC (u8.pc + signExtend21 556#21)) := Steps.of_j hfJ2
  let t := u8.setPC (u8.pc + signExtend21 556#21)
  have ht_pc : t.pc = base + 4 * 199 := by
    dsimp only [t]; change u8.pc + signExtend21 556#21 = _; rw [hu8_pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have ht_s6 : t.getReg .x22 = W (nttBase + 109400) := by
    have h109400 : nttBase + Ntt.twiddleOffset + 96 * 512 = nttBase + 109400 := by
      unfold Ntt.twiddleOffset; omega
    rw [← h109400]
    exact hu8_s6
  have ht_data : DataAt Ntt.data nttBase t := by
    refine dataAt_ntt_of_sections ?_ ?_ ?_
    · intro i hi
      rw [MachineState.getMem_setPC]
      have h1 : u8.getMem (W (nttBase + 8 * i)) = u7.getMem (W (nttBase + 8 * i)) :=
        hu8_out _ (fun r hr => by
          rw [List.mem_singleton] at hr; subst hr
          rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hnbhi; omega)]
          unfold Ntt.twiddleOffset; omega)
      have h2 : u7.getMem (W (nttBase + 8 * i)) = u5.getMem (W (nttBase + 8 * i)) := by
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.memEq_of_nil (st := nttInitCBlock.res.st) rfl u5 _]
      have h3 : u5.getMem (W (nttBase + 8 * i)) = u3.getMem (W (nttBase + 8 * i)) := by
        rw [hu5_out _ (fun r hr => by
          rw [List.mem_singleton] at hr; subst hr
          rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hnbhi; omega)]; omega)]
        rfl
      rw [h1, h2, h3]
      exact hu3_hdr i hi
    · intro i hi j hj
      rw [MachineState.getMem_setPC]
      have h1 : u8.getMem (W (nttBase + 56 + 96 * i + 8 * j)) =
          u7.getMem (W (nttBase + 56 + 96 * i + 8 * j)) :=
        hu8_out _ (fun r hr => by
          rw [List.mem_singleton] at hr; subst hr
          rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hnbhi; omega)]
          unfold Ntt.twiddleOffset; omega)
      rw [h1, MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.memEq_of_nil (st := nttInitCBlock.res.st) rfl u5 _]
      simpa [Nat.add_assoc] using hmat_tw i hi j hj
    · intro i hi j hj
      rw [MachineState.getMem_setPC]
      simpa [Nat.add_assoc] using hmat_td i hi j hj
  have ht_out : MemEqOutside [(nttBase, nttBase + 109400)] s t := by
    intro a ha
    have ha' := ha _ (List.mem_singleton.mpr rfl)
    rw [MachineState.getMem_setPC]
    have h1 := hu8_out a (fun r hr => by rw [List.mem_singleton] at hr; subst hr; unfold Ntt.twiddleOffset at *; omega)
    have h2 : u7.getMem a = u5.getMem a := by
      rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.memEq_of_nil (st := nttInitCBlock.res.st) rfl u5 _]
    have h3 := hu5_out a (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega)
    have h4' : u4.getMem a = u3.getMem a := by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
    have h5 := hu3_out a (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega)
    rw [h1, h2, h3, h4', h5, hu2_mem a, SymState.memEq_of_nil (st := nttInitABlock.res.st) rfl s _ a]
  exact ⟨t, 16 + 2 + 23 + 1 + st_t0 + 17 + 1 + st_t1 + 1,
    16 + 2 + 23 + 1 + cyc_t0 + 17 + 1 + cyc_t1 + 1,
    by omega, by omega,
    ((((((((hrun1.trans hrun2).trans hrunB).trans hrunJ0).trans hrun_t0).trans hrunC).trans hrunJ1).trans hrun_t1).trans hrunJ2),
    ht_pc, ht_s6, ht_data, ht_out⟩

/-! ### 7. Keygen Boot Image & `kg_boot_run` -/

/-- The unpacking stage of the key generator: `a0` = the packed stream (the initial
`sp`), `sp` = `a1` = the base `0xfff690` of the region, `a2` = the memory limit; then the unpacking
loop; then the jump to the boot code at `0x3338`. -/
def kgLzSetupCode : List (BitVec 32) :=
  [0x00010513#32, 0x00fff137#32, 0x69010113#32, 0x00010593#32, 0x01000637#32]

def kgLzStage : List (BitVec 32) := kgLzSetupCode ++ (Lz.lzLoopCode ++ [0xbe5ff06f#32])

theorem kgLzStage_length : kgLzStage.length = 32 := rfl

shrincs_block kgLzSetupBlock := symRun {} kgLzSetupCode 0x1000#64 5

/-- The packed data segment of the key generator (it unpacks to the book and the fold table). -/
def kgLzData : List Byte := Lz.natBytes 732 Lz.kgLzNat

theorem kgLzData_length : kgLzData.length = 732 := Lz.natBytes_length _ _

theorem kg_book_ok : Lz.bytesMatch (Sr.Packed.Setup.book 3) Lz.kgLzOut 0 = true := by decide +kernel

theorem kg_fold_ok : Lz.bytesMatch (paddedFoldTable (row91 3)) Lz.kgLzOut 864 = true := by
  decide +kernel

/-- The unpacked region of the key generator holds the book and the fold table. -/
theorem kg_data_match :
    Lz.bytesMatch (Sr.Packed.Setup.book 3 ++ paddedFoldTable (row91 3)) Lz.kgLzOut 0 = true := by
  rw [Lz.bytesMatch_append, Sr.Packed.Setup.top_bounds.2.2.2, kg_book_ok, Bool.true_and]
  exact kg_fold_ok

def bootKgImage (oldKg : Image) : Image :=
  ⟨((0x6d80206f#32 :: oldKg.code.tail) ++ kgBootCode) ++ kgLzStage, kgLzData⟩

theorem bootKgImage_byteSize {oldKg : Image} (hcode : oldKg.code.length = 2254) :
    (bootKgImage oldKg).byteSize = 10804 := by
  unfold bootKgImage Image.byteSize
  have htail : oldKg.code.tail.length = 2253 := by rw [List.length_tail, hcode]
  have hlen : (((0x6d80206f#32 :: oldKg.code.tail) ++ kgBootCode) ++ kgLzStage).length = 2518 := by
    rw [List.length_append, List.length_append, List.length_cons, htail, kgBootCode_length,
      kgLzStage_length]
  rw [hlen, kgLzData_length]

theorem bootKgImage_dataBase (oldKg : Image) :
    dataBase (bootKgImage oldKg) = 0xfffd20 := by
  change 16 * ((MEMORY_BYTES - kgLzData.length) / 16) = 0xfffd20
  rw [kgLzData_length]
  rfl

theorem bootKgImage_code_eq {oldKg : Image} (hcode : oldKg.code.length = 2254) :
    ∀ i, 1 ≤ i → i < oldKg.code.length → (bootKgImage oldKg).code[i]? = oldKg.code[i]? := by
  intro i hi1 hlt
  unfold bootKgImage
  rw [List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_tail]; omega),
    List.getElem?_append_left (by simp only [List.length_cons, List.length_tail]; omega)]
  cases i with
  | zero => omega
  | succ k =>
    match oldKg with
    | ⟨[], _⟩ => simp at hcode
    | ⟨_ :: _, _⟩ => rfl

/-! ### 7. Keygen Boot Image & `kg_boot_run` -/

/-- The initial state of the key generator with the packed data segment: the data words, the
seed words, and zero words between the secret key and the data segment and above its last byte. -/
private theorem kg_read_initial (sub : Submission) (sk : SecretKey) (hk : sub.layout.secretKey = 0)
    {im : Image} (himg : sub.image .keygen = im) (hdb : dataBase im = 0xfffd20)
    (hdlen : im.data.length = 732) :
    let s := initialState sub .keygen sk
    s.pc = 0x1000#64 ∧ s.getReg .x2 = W 0xfffd20 ∧ DataAt im.data 0xfffd20 s ∧
      (∀ a : Word, 32 ≤ a.toNat → (a.toNat < 0xfffd20 ∨ 0xfffffc ≤ a.toNat) → s.getMem a = 0#64) ∧
      s.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      s.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 := by
  let a := dataSt 0xfffd20 im.data
  let b := a.writeBytesAsWords (W 0) (bytes sk)
  have init : initialState sub .keygen sk = b.setReg .x2 (W 0xfffd20) := by
    have h0 : initialState sub .keygen sk =
        ((initialMachine.writeBytesAsWords (W (dataBase im)) im.data).writeBytesAsWords
          (W 0) (bytes sk)).setReg .x2 (W (dataBase im)) := by
      simp only [initialState, himg, inputBuffers, hk, List.foldl_cons, List.foldl_nil]
    rwa [hdb] at h0
  have keep (q : Word) (hq : 32 ≤ q.toNat) : b.getMem q = a.getMem q :=
    load_ne a 0 32 _ q (len_bytes sk) (by decide) (Or.inr hq)
  dsimp only
  rw [init]
  refine ⟨?_, MachineState.getReg_setReg_eq (by decide), ?_, ?_, ?_, ?_⟩
  · simp only [b, a, dataSt, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  · intro j hj
    have hi : 32 ≤ (W (0xfffd20 + 8 * j)).toNat := by
      rw [bv_ofNat_toNat_of_lt (by rw [hdlen] at hj; omega)]; omega
    exact (keep _ hi).trans
      (load_word im.data j 0xfffd20 initialMachine (by rw [hdlen]; decide) hj)
  · intro q hlo hhi
    exact (keep q hlo).trans ((load_ne initialMachine 0xfffd20 732 im.data q hdlen (by decide)
      (hhi.elim .inl (fun h => .inr (by omega)))).trans rfl)
  · exact (load_bytes a 0 sk rfl (by decide) 2 (by decide)).trans (S2795.Machine.RodInit.seed_lo sk)
  · exact (load_bytes a 0 sk rfl (by decide) 3 (by decide)).trans (S2795.Machine.RodInit.seed_hi sk)

/-- The boot code proper, entered at `0x3338`: it synthesizes `Ntt.data` at `0xfe4b30` and keeps
the memory below it and from `0xfff690` up.  It is stated for an arbitrary image and state. -/
private theorem kg_boot_body {im : Image} (hcBoot : CodeAt im 0x3338#64 kgBootCode)
    (s : MachineState) (hs1_pc : s.pc = 0x3338#64) :
    ∃ a k cyc, k ≤ 1118183 ∧ cyc ≤ 1357283 ∧ Steps im s k cyc a ∧
      a.pc = 0x13dc#64 ∧ a.getReg .x2 = W 0xfe4b30 ∧
      DataAt Ntt.data 0xfe4b30 a ∧
      (∀ p : Word, (p.toNat < 0xfe4b30 ∨ 0xfff690 ≤ p.toNat) → a.getMem p = s.getMem p) := by
  have hcNtt : CodeAt im 0x3338#64 (nttSynthCode 0xfe4b30) := by
    have hsub := CodeAt.sub hcBoot 0 199 (by rw [kgBootCode_length]; decide)
    have htake : (kgBootCode.drop 0).take 199 = nttSynthCode 0xfe4b30 := rfl
    rw [BitVec.add_zero, htake] at hsub
    exact hsub
  obtain ⟨u, st_n, cyc_n, hst_n, hcyc_n, hrun_n, hu_pc, _, hu_ntt, hu_out⟩ :=
    ntt_synth_run (Or.inl rfl) hcNtt (by decide) (by decide) hs1_pc
  have hcClean : CodeAt im 0x3654#64 kgCleanupCode := by
    have hsub := CodeAt.sub hcBoot 199 33 (by rw [kgBootCode_length])
    have heqpc : (0x3338#64 : Word) + W (4 * 199) = 0x3654#64 := rfl
    have htake : (kgBootCode.drop 199).take 33 = kgCleanupCode := rfl
    rw [heqpc, htake] at hsub; exact hsub
  let a := kgCleanupBlock.res.toState u
  have hrunC : Steps im u 33 33 a :=
    symRun_sound kgCleanupBlock hcClean u (by rw [hu_pc]; rfl) (by simp [Result.obligs, kgCleanupBlock.res, Oblig.all])
  have ha_pc : a.pc = 0x13dc#64 := rfl
  have ha_x2 : a.getReg .x2 = W 0xfe4b30 := by
    simp only [a, Result.toState_getReg, kgCleanupBlock.res, RegFile.get, E.eval]
  have ha_mem : ∀ p, a.getMem p = u.getMem p := SymState.memEq_of_nil (st := kgCleanupBlock.res.st) rfl u _
  refine ⟨a, st_n + 33, cyc_n + 33, by omega, by omega, hrun_n.trans hrunC, ha_pc, ha_x2, ?_, ?_⟩
  · intro i hi; rw [ha_mem]; exact hu_ntt i hi
  · intro p hp
    rw [ha_mem]
    exact hu_out p (fun r hr => by rw [List.mem_singleton] at hr; subst hr; omega)

/-- The setup words of the unpacking stage. -/
private theorem kg_lz_setup {im : Image} {pc : Word} (hc : CodeAt im pc kgLzSetupCode)
    (s : MachineState) (hp : s.pc = pc) {d : Nat} (h2 : s.getReg .x2 = W d) :
    ∃ u, Steps im s 5 5 u ∧ u.pc = pc + W (4 * 5) ∧
      u.getReg .x10 = W d ∧ u.getReg .x11 = W 0xfff690 ∧ u.getReg .x12 = W 0x1000000 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc kgLzSetupBlock (by decide) hc s hp
    (by simp [Result.obligs, kgLzSetupBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, kgLzSetupBlock.res, RegFile.get, E.eval, h2]
  · simp only [SymState.toState_getReg, kgLzSetupBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, kgLzSetupBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

/-- The unpacking stage of the key generator, for any image that holds it at `0x36d8`: from the
packed data at `0xfffd20` (the initial `sp`) to the list `target`
in `[0xfff690, 2^24)`, ending at the entry `0x3338` of the boot code. -/
theorem kg_lz_run {im : Image} (hc : CodeAt im 0x36d8#64 kgLzStage) {target : List Byte}
    (hlen : target.length = 2416) (hm : Lz.bytesMatch target Lz.kgLzOut 0 = true)
    (s : MachineState) (hpc : s.pc = 0x36d8#64) (hsp : s.getReg .x2 = W 0xfffd20)
    (hdata : DataAt kgLzData 0xfffd20 s)
    (hzero : ∀ a : Word, 0xfff690 ≤ a.toNat → (a.toNat < 0xfffd20 ∨ 0xfffffc ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t k, k ≤ 20390 ∧ Steps im s k k t ∧ t.pc = 0x3338#64 ∧ DataAt target 0xfff690 t ∧
      MemEqOutside [(0xfff690, 0x1000000)] s t := by
  have hcSetup : CodeAt im 0x36d8#64 kgLzSetupCode := CodeAt.sub hc 0 5 (by decide)
  have hcLoop : CodeAt im 0x36ec#64 Lz.lzLoopCode := CodeAt.sub hc 5 26 (by decide)
  have hcJ : CodeAt im 0x3754#64 [0xbe5ff06f#32] := CodeAt.sub hc 31 1 (by decide)
  obtain ⟨u, st1, hu_pc, hu10, hu11, hu12, hu_mem⟩ := kg_lz_setup hcSetup s hpc hsp
  obtain ⟨v, j, hj, st2, hv_pc, _, hv_data, hv_out⟩ :=
    Lz.unpack_run hcLoop (B := 0xfff690) (n := 2416) (k := 1680) (c := 732) (pad := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      Lz.kgLzNat_lt Lz.kgLz_run hlen hm u hu_pc hu10 hu11 hu12
      (fun i hi => (hu_mem _).trans (hdata i hi))
      (fun a hlo _ hor => (hu_mem a).trans (hzero a hlo hor))
  have hf : fetch im v = some (.base (.JAL .x0 0x1ffbe4#21)) := by
    rw [CodeAt.fetch_at hcJ 0 0xbe5ff06f#32 rfl v (hv_pc.trans (by decide))]; rfl
  refine ⟨v.setPC (v.pc + signExtend21 0x1ffbe4#21), 5 + j + 1, by omega,
    (st1.trans st2).trans (Steps.of_j hf), ?_, ?_, ?_⟩
  · change v.pc + signExtend21 0x1ffbe4#21 = _
    rw [hv_pc]; decide
  · intro i hi
    exact MachineState.getMem_setPC.trans (hv_data i hi)
  · intro a ha
    exact MachineState.getMem_setPC.trans ((hv_out a ha).trans (hu_mem a))

private theorem kg_boot_run_gen (oldKg : Image) (hold_len : oldKg.code.length = 2254)
    (sub : Submission) (sk : SecretKey) (hk : sub.layout.secretKey = 0)
    (himg : sub.image .keygen = bootKgImage oldKg) :
    let im := bootKgImage oldKg
    let s := initialState sub .keygen sk
    ∃ a k cyc, k ≤ 1140000 ∧ cyc ≤ 1380000 ∧ Steps im s k cyc a ∧
      a.pc = 0x13dc#64 ∧ a.getReg .x2 = W 0xfe4b30 ∧
      DataAt Ntt.data 0xfe4b30 a ∧
      DataAt (paddedFoldTable (row91 3)) 0xfff9f0 a ∧
      DataAt (Sr.Packed.Setup.book 3) 0xfff690 a ∧
      Survive.Keygen.zeroPairs a ∧
      a.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      a.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 := by
  intro im s
  have him_db : dataBase im = 0xfffd20 := bootKgImage_dataBase oldKg
  obtain ⟨hpc0, hsp0, hdata0, hzero0, hlo0, hhi0⟩ :=
    kg_read_initial sub sk hk himg him_db kgLzData_length
  have hc0 : CodeAt im 0x1000#64 [0x6d80206f#32] :=
    ⟨by decide, by decide, by decide, ⟨(oldKg.code.tail ++ kgBootCode) ++ kgLzStage, by simp [im, bootKgImage]⟩⟩
  have hf0 : fetch im s = some (.base (.JAL .x0 0x26d8#21)) := by
    rw [CodeAt.fetch_at hc0 0 0x6d80206f#32 rfl s (hpc0.trans (BitVec.add_zero _).symm)]; rfl
  let s1 := s.setPC (s.pc + signExtend21 0x26d8#21)
  have hrun0 : Steps im s 1 1 s1 := Steps.of_j hf0
  have hs1_pc : s1.pc = 0x36d8#64 := by
    dsimp only [s1]; change s.pc + signExtend21 0x26d8#21 = _; rw [hpc0]; rfl
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun _ => MachineState.getMem_setPC
  have hs1_x2 : s1.getReg .x2 = W 0xfffd20 := MachineState.getReg_setPC.trans hsp0
  have hcBoot : CodeAt im 0x3338#64 kgBootCode := by
    apply CodeAt.of_append (pre := 0x6d80206f#32 :: oldKg.code.tail) (post := kgLzStage)
    · rfl
    · rw [List.length_cons, List.length_tail, hold_len]; rfl
    · rw [List.length_cons, List.length_tail, hold_len, kgBootCode_length]; decide
  have hcStage : CodeAt im 0x36d8#64 kgLzStage := by
    apply CodeAt.of_append (pre := (0x6d80206f#32 :: oldKg.code.tail) ++ kgBootCode) (post := [])
    · rw [List.append_nil]; rfl
    · rw [List.length_append, List.length_cons, List.length_tail, hold_len, kgBootCode_length]; rfl
    · rw [List.length_append, List.length_cons, List.length_tail, hold_len, kgBootCode_length,
        kgLzStage_length]; decide
  have hblen : (Sr.Packed.Setup.book 3).length = 864 := Sr.Packed.Setup.top_bounds.2.2.2
  have hflen : (paddedFoldTable (row91 3)).length = 1552 := table_size
  obtain ⟨t, k1, hk1, hrunLz, ht_pc, ht_data, ht_out⟩ :=
    kg_lz_run hcStage (by rw [List.length_append, hblen, hflen]) kg_data_match s1 hs1_pc hs1_x2
      (fun i hi => (hs1_mem _).trans (hdata0 i hi))
      (fun a hlo hhi => (hs1_mem a).trans (hzero0 a (by omega) hhi))
  have ht_lo : ∀ a : Word, a.toNat < 0xfff690 → t.getMem a = s.getMem a := fun a ha =>
    (ht_out a (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact .inl ha)).trans
      (hs1_mem a)
  obtain ⟨a, k2, c2, hk2, hc2, hrunBody, ha_pc, ha_x2, ha_ntt, ha_keep⟩ :=
    kg_boot_body hcBoot t ht_pc
  refine ⟨a, 1 + k1 + k2, 1 + k1 + c2, by omega, by omega, (hrun0.trans hrunLz).trans hrunBody,
    ha_pc, ha_x2, ha_ntt, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hflen] at hi
    have hb : 0xfff9f0 + 8 * i < 2 ^ 64 := by omega
    rw [ha_keep _ (.inr (by rw [bv_ofNat_toNat_of_lt hb]; omega))]
    have hd := ht_data (108 + i) (by rw [List.length_append, hblen, hflen]; omega)
    rw [show 0xfff690 + 8 * (108 + i) = 0xfff9f0 + 8 * i by omega,
      show 8 * (108 + i) = (Sr.Packed.Setup.book 3).length + 8 * i by rw [hblen]; omega,
      list_drop_append_add] at hd
    exact hd
  · intro i hi
    have hb : 0xfff690 + 8 * i < 2 ^ 64 := by rw [hblen] at hi; omega
    rw [ha_keep _ (.inr (by rw [bv_ofNat_toNat_of_lt hb]; omega))]
    have hd := ht_data i (by rw [List.length_append]; omega)
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)] at hd
    exact hd
  · intro n hn hne
    have e : (W n).toNat = n := bv_ofNat_toNat_of_lt (by omega)
    rw [ha_keep _ (.inl (by rw [e]; omega)), ht_lo _ (by rw [e]; omega)]
    exact hzero0 _ (by rw [e]; omega) (.inl (by rw [e]; omega))
  · rw [ha_keep 16 (.inl (by decide)), ht_lo 16 (by decide)]; exact hlo0
  · rw [ha_keep 24 (.inl (by decide)), ht_lo 24 (by decide)]; exact hhi0

theorem kg_boot_run (sub : Submission) (sk : SecretKey) (hk : sub.layout.secretKey = 0)
    (himg : sub.image .keygen = bootKgImage (Survive.Keygen.program Survive.Keygen.continuation)) :
    let im := bootKgImage (Survive.Keygen.program Survive.Keygen.continuation)
    let s := initialState sub .keygen sk
    ∃ a k cyc, k ≤ 1140000 ∧ cyc ≤ 1380000 ∧ Steps im s k cyc a ∧
      a.pc = 0x13dc#64 ∧ a.getReg .x2 = W 0xfe4b30 ∧
      DataAt Ntt.data 0xfe4b30 a ∧
      DataAt (paddedFoldTable (row91 3)) 0xfff9f0 a ∧
      DataAt (Sr.Packed.Setup.book 3) 0xfff690 a ∧
      Survive.Keygen.zeroPairs a ∧
      a.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      a.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 :=
  kg_boot_run_gen (Survive.Keygen.program Survive.Keygen.continuation)
    Survive.Keygen.keygen_extent.1 sub sk hk himg

end ShrincsGolfCandidate.S2769.Machine.BootNtt
