import ShrincsGolfCandidate.Match.Machine.DpJoin
import ShrincsGolfCandidate.Match.Machine.RankCwInstall
set_option debug.skipKernelTC true

/-! # Unified DP-table generator (`PairedDpGen`)

Position-independent RV64I table generator (`dpCode`, 195 words) plus 344-byte
schedule (`dpDesc`) that synthesizes all four dynamic-programming regions shared
by the verifier and signer:
- `PairedDisk.block` at `0xfea4e0` (32,904 bytes)
- `RO_DP_43` at `0xff4a40` (12,520 bytes)
- `RO_DP_43_TAIL` at `0xff7b28` (4,872 bytes)
- `RO_DP_54_CUT1` at `0xff8e30` (16,704 bytes)
totaling 67,000 bytes in 77,057 cycles using 9 pre-zeroed scratch buffers in
`[0xfe0600, 0xfe9600)`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.PairedDpGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open NttBoot Survive WDp

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

abbrev W := BitVec.ofNat 64

/-! ### 1. Code and schedule constants -/

def dpCode : List (BitVec 32) := [
  0x00365313#32, 0x04030a63#32, 0x00053e03#32, 0x01c5b023#32, 0x00853e03#32, 0x01c5b423#32, 0x01053e03#32, 0x01c5b823#32,
  0x01853e03#32, 0x01c5bc23#32, 0x02053e03#32, 0x03c5b023#32, 0x02853e03#32, 0x03c5b423#32, 0x03053e03#32, 0x03c5b823#32,
  0x03853e03#32, 0x03c5bc23#32, 0x04050513#32, 0x04058593#32, 0xfff30313#32, 0xfa031ae3#32, 0x00767613#32, 0x00060e63#32,
  0x00053e03#32, 0x01c5b023#32, 0x00850513#32, 0x00858593#32, 0xfff60613#32, 0xfe0616e3#32, 0x00008067#32, 0x00000293#32,
  0x00500313#32, 0x00053e03#32, 0x01c282b3#32, 0x0055b023#32, 0x00853e03#32, 0x01c282b3#32, 0x0055b423#32, 0x01053e03#32,
  0x01c282b3#32, 0x0055b823#32, 0x01853e03#32, 0x01c282b3#32, 0x0055bc23#32, 0x02053e03#32, 0x01c282b3#32, 0x0255b023#32,
  0x02853e03#32, 0x01c282b3#32, 0x0255b423#32, 0x03053e03#32, 0x01c282b3#32, 0x0255b823#32, 0x03853e03#32, 0x01c282b3#32,
  0x0255bc23#32, 0x04050513#32, 0x04058593#32, 0xfff30313#32, 0xf8031ae3#32, 0x40c503b3#32, 0xffb68693#32, 0x00053e03#32,
  0x01c282b3#32, 0x0003be03#32, 0x41c282b3#32, 0x0055b023#32, 0x00853e03#32, 0x01c282b3#32, 0x0083be03#32, 0x41c282b3#32,
  0x0055b423#32, 0x01053e03#32, 0x01c282b3#32, 0x0103be03#32, 0x41c282b3#32, 0x0055b823#32, 0x01853e03#32, 0x01c282b3#32,
  0x0183be03#32, 0x41c282b3#32, 0x0055bc23#32, 0x02053e03#32, 0x01c282b3#32, 0x0203be03#32, 0x41c282b3#32, 0x0255b023#32,
  0x02853e03#32, 0x01c282b3#32, 0x0283be03#32, 0x41c282b3#32, 0x0255b423#32, 0x03053e03#32, 0x01c282b3#32, 0x0303be03#32,
  0x41c282b3#32, 0x0255b823#32, 0x03853e03#32, 0x01c282b3#32, 0x0383be03#32, 0x41c282b3#32, 0x0255bc23#32, 0x04050513#32,
  0x04038393#32, 0x04058593#32, 0xfff68693#32, 0xf40698e3#32, 0x00008067#32, 0x00fea937#32, 0x4e090913#32, 0x00ff59b7#32,
  0xa4098993#32, 0x00fe1b37#32, 0x800b0b13#32, 0x000a4283#32, 0x12028c63#32, 0x001a4303#32, 0x002a4383#32, 0x003a4703#32,
  0x004a0a13#32, 0x00200793#32, 0x06f28263#32, 0x00300793#32, 0x0af28263#32, 0x00100793#32, 0x02f28063#32, 0x00400793#32,
  0x0cf28863#32, 0x00839393#32, 0x00730333#32, 0x00331313#32, 0x006989b3#32, 0xfb9ff06f#32, 0x00c31313#32, 0x006b0333#32,
  0x00100793#32, 0x00f33023#32, 0x0013f713#32, 0x00070663#32, 0x00f93023#32, 0x00890913#32, 0x0023f713#32, 0xf80708e3#32,
  0x00f9b023#32, 0x00898993#32, 0xf85ff06f#32, 0x00435513#32, 0x00c51513#32, 0x00ab0533#32, 0x00f37593#32, 0x00e00793#32,
  0x00f58c63#32, 0x00f00793#32, 0x00f58c63#32, 0x00c59593#32, 0x00bb05b3#32, 0x0100006f#32, 0x00090593#32, 0x0080006f#32,
  0x00098593#32, 0x00339613#32, 0x00070693#32, 0xdf1ff0ef#32, 0xf3dff06f#32, 0x00f37513#32, 0x00c51513#32, 0x00ab0533#32,
  0x00871713#32, 0x00e38633#32, 0x00435313#32, 0x00031a63#32, 0x00090593#32, 0xd4dff0ef#32, 0x00058913#32, 0xf11ff06f#32,
  0x00098593#32, 0xd3dff0ef#32, 0x00058993#32, 0xf01ff06f#32, 0x00331313#32, 0x00690333#32, 0x6f000793#32, 0x00f787b3#32,
  0x00f903b3#32, 0x00500713#32, 0x00033e03#32, 0x01c3b023#32, 0xff830313#32, 0x00838393#32, 0xfff70713#32, 0xfe0716e3#32,
  0x00038913#32, 0xec9ff06f#32, 0x000a8067#32
]

theorem dpCode_length : dpCode.length = 195 := by decide +kernel

def dpDesc : List Byte := [
  0x01#8, 0x07#8, 0x02#8, 0x00#8, 0x02#8, 0x78#8, 0x2b#8, 0x06#8, 0x03#8, 0x18#8, 0x16#8, 0x00#8, 0x02#8, 0x87#8, 0x2b#8, 0x0b#8,
  0x03#8, 0x17#8, 0x2b#8, 0x00#8, 0x02#8, 0x78#8, 0x2b#8, 0x10#8, 0x03#8, 0x18#8, 0x40#8, 0x00#8, 0x02#8, 0x87#8, 0x2b#8, 0x16#8,
  0x03#8, 0x17#8, 0x55#8, 0x00#8, 0x02#8, 0x78#8, 0x2b#8, 0x1b#8, 0x03#8, 0x18#8, 0x6a#8, 0x00#8, 0x02#8, 0x87#8, 0x2b#8, 0x20#8,
  0x03#8, 0x17#8, 0x7f#8, 0x00#8, 0x02#8, 0x78#8, 0x2b#8, 0x25#8, 0x03#8, 0x18#8, 0x94#8, 0x00#8, 0x02#8, 0x87#8, 0x2b#8, 0x2b#8,
  0x03#8, 0x17#8, 0xa9#8, 0x00#8, 0x02#8, 0x78#8, 0x2b#8, 0x30#8, 0x03#8, 0x18#8, 0xbe#8, 0x00#8, 0x02#8, 0x84#8, 0x2b#8, 0x32#8,
  0x03#8, 0x14#8, 0xd3#8, 0x00#8, 0x02#8, 0x4f#8, 0x2b#8, 0x32#8, 0x05#8, 0x8f#8, 0x01#8, 0x00#8, 0x02#8, 0x85#8, 0x2a#8, 0x32#8,
  0x03#8, 0x15#8, 0xd2#8, 0x00#8, 0x02#8, 0x5f#8, 0x2a#8, 0x32#8, 0x05#8, 0x8f#8, 0x01#8, 0x00#8, 0x01#8, 0x00#8, 0x01#8, 0x00#8,
  0x02#8, 0x01#8, 0x35#8, 0x07#8, 0x03#8, 0x01#8, 0x1b#8, 0x00#8, 0x02#8, 0x10#8, 0x35#8, 0x0e#8, 0x03#8, 0x00#8, 0x35#8, 0x00#8,
  0x02#8, 0x01#8, 0x35#8, 0x14#8, 0x03#8, 0x01#8, 0x4f#8, 0x00#8, 0x02#8, 0x10#8, 0x35#8, 0x1b#8, 0x03#8, 0x00#8, 0x69#8, 0x00#8,
  0x02#8, 0x01#8, 0x35#8, 0x21#8, 0x03#8, 0x01#8, 0x83#8, 0x00#8, 0x02#8, 0x10#8, 0x35#8, 0x28#8, 0x03#8, 0x00#8, 0x9d#8, 0x00#8,
  0x02#8, 0x01#8, 0x35#8, 0x2e#8, 0x03#8, 0x01#8, 0xb7#8, 0x00#8, 0x02#8, 0x10#8, 0x35#8, 0x35#8, 0x03#8, 0x00#8, 0xd1#8, 0x00#8,
  0x02#8, 0x01#8, 0x35#8, 0x38#8, 0x03#8, 0x01#8, 0xeb#8, 0x00#8, 0x02#8, 0x10#8, 0x35#8, 0x38#8, 0x03#8, 0x00#8, 0xb7#8, 0x01#8,
  0x02#8, 0x0e#8, 0x35#8, 0x38#8, 0x04#8, 0x80#8, 0x00#8, 0x00#8, 0x01#8, 0x02#8, 0x03#8, 0x00#8, 0x02#8, 0x23#8, 0x36#8, 0x07#8,
  0x03#8, 0x03#8, 0x1b#8, 0x00#8, 0x03#8, 0x13#8, 0x1b#8, 0x00#8, 0x02#8, 0x32#8, 0x36#8, 0x0e#8, 0x03#8, 0x02#8, 0x36#8, 0x00#8,
  0x03#8, 0x12#8, 0x36#8, 0x00#8, 0x02#8, 0x23#8, 0x36#8, 0x14#8, 0x03#8, 0x03#8, 0x50#8, 0x00#8, 0x03#8, 0x13#8, 0x50#8, 0x00#8,
  0x02#8, 0x32#8, 0x36#8, 0x1b#8, 0x03#8, 0x02#8, 0x6b#8, 0x00#8, 0x03#8, 0x12#8, 0x6b#8, 0x00#8, 0x02#8, 0x23#8, 0x36#8, 0x22#8,
  0x03#8, 0x03#8, 0x85#8, 0x00#8, 0x03#8, 0x13#8, 0x85#8, 0x00#8, 0x02#8, 0x32#8, 0x36#8, 0x28#8, 0x03#8, 0x02#8, 0xa0#8, 0x00#8,
  0x03#8, 0x12#8, 0xa0#8, 0x00#8, 0x02#8, 0x23#8, 0x36#8, 0x2f#8, 0x03#8, 0x03#8, 0xba#8, 0x00#8, 0x03#8, 0x13#8, 0xba#8, 0x00#8,
  0x02#8, 0x32#8, 0x36#8, 0x36#8, 0x03#8, 0x02#8, 0xd5#8, 0x00#8, 0x03#8, 0x12#8, 0xd5#8, 0x00#8, 0x02#8, 0x24#8, 0x35#8, 0x38#8,
  0x03#8, 0x04#8, 0x8c#8, 0x01#8, 0x03#8, 0x04#8, 0xef#8, 0x00#8, 0x02#8, 0x4e#8, 0x35#8, 0x38#8, 0x04#8, 0x54#8, 0x00#8, 0x00#8,
  0x02#8, 0x25#8, 0x36#8, 0x38#8, 0x03#8, 0x15#8, 0xef#8, 0x00#8, 0x02#8, 0x56#8, 0x36#8, 0x38#8, 0x03#8, 0x16#8, 0xbc#8, 0x01#8,
  0x02#8, 0x6f#8, 0x35#8, 0x38#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8
]

theorem dpDesc_length : dpDesc.length = 344 := by decide +kernel

abbrev sgEntryWord : BitVec 32 := 0x5c90606f#32

/-! ### 2. Small arithmetic and relocation helpers -/

private theorem bv_reloc_off (pc : Word) (a b c : Word) (h : b + (a - 0x1000#64) = c) :
    b + (pc + a - 0x1000#64) = pc + c := by
  rw [← h]; bv_omega

private theorem bv_add_neg {n k : Nat} (hk : k ≤ n) (hb : n < 2 ^ 64) (c : Word)
    (hc : c.toNat = 2 ^ 64 - k) :
    W n + c = W (n - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hb, hc, bv_ofNat_toNat_of_lt (by omega)]
  have h1 : n + (2 ^ 64 - k) = (n - k) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem bv_add_neg1 {n : Nat} (hn : 1 ≤ n) (hb : n < 2 ^ 64) :
    W n + 0xffffffffffffffff#64 = W (n - 1) :=
  bv_add_neg hn hb 0xffffffffffffffff#64 (by decide)

private theorem bv_even_and_not1 (a : Word) (h : a.toNat % 2 = 0) :
    a &&& ~~~1#64 = a := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (~~~1#64 : Word).toNat = 2 ^ 64 - 2 := by decide
  have hlt : a.toNat < 2 ^ 64 := a.isLt
  rw [BitVec.toNat_and, h1]
  have h2 : a.toNat &&& (2 ^ 64 - 2) = a.toNat := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, show (2 ^ 64 - 2) % 2 = 0 by decide]
      simp [h]
    | succ j =>
      by_cases hj : j + 1 < 64
      · have hbit : (2 ^ 64 - 2).testBit (j + 1) = true := by
          have : 2 ^ 64 - 2 = 2 * (2 ^ 63 - 1) := by decide
          rw [this, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide), Nat.testBit_two_pow_sub_one]
          simp [show j < 63 by omega]
        rw [hbit, Bool.and_true]
      · have hzero : a.toNat.testBit (j + 1) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hzero, Bool.false_and]
  exact h2

private theorem bv_bne_zero_iff {n : Nat} (hb : n < 2 ^ 64) :
    (W n != 0#64) = decide (n ≠ 0) := by
  by_cases h : n = 0
  · subst h; rfl
  · have hne : W n ≠ 0#64 := by
      intro e
      have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt hb] at this
      simp at this; omega
    simp [hne, h]

private theorem accessValid_8 (a : Nat) (ha : a % 8 = 0) (hb : a + 8 ≤ MEMORY_BYTES) :
    accessValid (W a) 8 = true := by
  apply accessValid_of_nat
  · rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hb; omega)]; exact hb
  · rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hb; omega)]; exact ha

private theorem bv_srli3 {n : Nat} (hb : n < 2 ^ 64) : W n >>> ((3#64 : Word).toNat % 64) = W (n / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hb, bv_ofNat_toNat_of_lt (by omega : n / 8 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow]
  rfl

private theorem bv_andi7 {n : Nat} (hb : n < 2 ^ 64) : (W n &&& 7#64) = W (n % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hb, bv_ofNat_toNat_of_lt (by omega : n % 8 < 2 ^ 64)]
  exact Nat.and_two_pow_sub_one_eq_mod n 3

/-! ### 3. Subroutine 1: `COPY_LOOP` (words 0..30) -/

abbrev cpHeadCode : List (BitVec 32) := (dpCode.drop 0).take 2
abbrev cp8xL0Code : List (BitVec 32) := (dpCode.drop 2).take 2
abbrev cp8xL1Code : List (BitVec 32) := (dpCode.drop 4).take 2
abbrev cp8xL2Code : List (BitVec 32) := (dpCode.drop 6).take 2
abbrev cp8xL3Code : List (BitVec 32) := (dpCode.drop 8).take 2
abbrev cp8xL4Code : List (BitVec 32) := (dpCode.drop 10).take 2
abbrev cp8xL5Code : List (BitVec 32) := (dpCode.drop 12).take 2
abbrev cp8xL6Code : List (BitVec 32) := (dpCode.drop 14).take 2
abbrev cp8xL7Code : List (BitVec 32) := (dpCode.drop 16).take 2
abbrev cp8xTlCode : List (BitVec 32) := (dpCode.drop 18).take 4
abbrev cpTailCode : List (BitVec 32) := (dpCode.drop 22).take 2
abbrev cp1xCode   : List (BitVec 32) := (dpCode.drop 24).take 6

shrincs_block cpHeadBlock := symRun {} cpHeadCode 0x1000#64 2
shrincs_block cp8xL0Block := symRun {} cp8xL0Code 0x1000#64 2
shrincs_block cp8xL1Block := symRun {} cp8xL1Code 0x1000#64 2
shrincs_block cp8xL2Block := symRun {} cp8xL2Code 0x1000#64 2
shrincs_block cp8xL3Block := symRun {} cp8xL3Code 0x1000#64 2
shrincs_block cp8xL4Block := symRun {} cp8xL4Code 0x1000#64 2
shrincs_block cp8xL5Block := symRun {} cp8xL5Code 0x1000#64 2
shrincs_block cp8xL6Block := symRun {} cp8xL6Code 0x1000#64 2
shrincs_block cp8xL7Block := symRun {} cp8xL7Code 0x1000#64 2
shrincs_block cp8xTlBlock := symRun {} cp8xTlCode 0x1000#64 4
shrincs_block cpTailBlock := symRun {} cpTailCode 0x1000#64 2
shrincs_block cp1xBlock   := symRun {} cp1xCode   0x1000#64 6

def copySteps (n : Nat) : Nat :=
  2 + (if n / 8 = 0 then 0 else 20 * (n / 8)) + 2 + (if n % 8 = 0 then 0 else 6 * (n % 8)) + 1

private theorem cp8x_lane {im : Image} {pc : Word} {code : List (BitVec 32)} {r : Result}
    (hb : symRun {} code 0x1000#64 2 = some r) (hindep : allPcIndep code = true)
    {s : MachineState} {src dst off pOff : Nat}
    (hsub : CodeAt im (pc + W pOff) code) (hpc : s.pc = pc + W pOff)
    (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W dst)
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0) (ho8 : off % 8 = 0)
    (hsb : src + off + 8 ≤ MEMORY_BYTES) (hdb : dst + off + 8 ≤ MEMORY_BYTES)
    (hres : r = ⟨⟨RegFile.init.set .x28 (.ld (.bin .add (.reg .x10) (.c (W off)))),
        [(⟨some (.reg .x11), W off⟩, .ld (.bin .add (.reg .x10) (.c (W off))))],
        [.valid ⟨some (.reg .x11), W off⟩ 8, .valid ⟨some (.reg .x10), W off⟩ 8]⟩,
        .c (0x1000#64 + 8#64), .fuel, 2, 2⟩ ∨
      (off = 0 ∧ r = ⟨⟨RegFile.init.set .x28 (.ld (.reg .x10)),
        [(⟨some (.reg .x11), 0#64⟩, .ld (.reg .x10))],
        [.valid ⟨some (.reg .x11), 0#64⟩ 8, .valid ⟨some (.reg .x10), 0#64⟩ 8]⟩,
        .c (0x1000#64 + 8#64), .fuel, 2, 2⟩)) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc + W (pOff + 8) ∧
      RegsPreserved [.x28] s t ∧
      MemEqOutside [(dst + off, dst + off + 8)] s t ∧
      t.getMem (W (dst + off)) = s.getMem (W (src + off)) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  rcases hres with rfl | ⟨rfl, rfl⟩
  · let st0 : SymState := ⟨RegFile.init.set .x28 (.ld (.bin .add (.reg .x10) (.c (W off)))),
        [(⟨some (.reg .x11), W off⟩, .ld (.bin .add (.reg .x10) (.c (W off))))],
        [.valid ⟨some (.reg .x11), W off⟩ 8, .valid ⟨some (.reg .x10), W off⟩ 8]⟩
    let t := st0.toState s (E.eval s (.c (0x1000#64 + 8#64)) + ((pc + W pOff) - 0x1000#64))
    have hrun : Steps im s 2 2 t := symRun_reloc hb hindep hsub s hpc (by
      simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, h11, bv_ofNat_add]
      exact ⟨accessValid_8 _ (by omega) (by omega), accessValid_8 _ (by omega) (by omega)⟩)
    refine ⟨t, hrun, ?_, SymState.regsPreserved rfl s _, ?_, ?_⟩
    · simp only [t, SymState.toState_pc, E.eval]
      rw [show W (pOff + 8) = W pOff + 8#64 from (bv_ofNat_add pOff 8).symm]; bv_omega
    · refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
      have hout := ha (dst + off, dst + off + 8) (List.mem_cons_self ..)
      simp only [st0, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; rintro rfl
      simp only [Addr.eval, E.eval, h11, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega : dst + off < 2 ^ 64)] at hout
      omega
    · simp only [t, st0, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
        h10, h11, bv_ofNat_add, ↓reduceIte]
  · let st0 : SymState := ⟨RegFile.init.set .x28 (.ld (.reg .x10)),
        [(⟨some (.reg .x11), 0#64⟩, .ld (.reg .x10))],
        [.valid ⟨some (.reg .x11), 0#64⟩ 8, .valid ⟨some (.reg .x10), 0#64⟩ 8]⟩
    let t := st0.toState s (E.eval s (.c (0x1000#64 + 8#64)) + ((pc + W pOff) - 0x1000#64))
    have hrun : Steps im s 2 2 t := symRun_reloc hb hindep hsub s hpc (by
      simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, h11, BitVec.add_zero]
      exact ⟨accessValid_8 _ (by omega) (by omega), accessValid_8 _ (by omega) (by omega)⟩)
    refine ⟨t, hrun, ?_, SymState.regsPreserved rfl s _, ?_, ?_⟩
    · simp only [t, SymState.toState_pc, E.eval]
      rw [show W (pOff + 8) = W pOff + 8#64 from (bv_ofNat_add pOff 8).symm]; bv_omega
    · refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
      have hout := ha (dst + 0, dst + 0 + 8) (List.mem_cons_self ..)
      simp only [st0, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; rintro rfl
      simp only [Addr.eval, E.eval, h11, BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega : dst < 2 ^ 64)] at hout
      omega
    · simp only [t, st0, SymState.toState_getMem, memEval, Addr.eval, E.eval,
        h10, h11, BitVec.add_zero, Nat.add_zero, ↓reduceIte]

private theorem cp8x_step {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {src dst k : Nat}
    (hpc : s.pc = pc + 8#64)
    (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W dst) (h6 : s.getReg .x6 = W (k + 1))
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0)
    (hsb : src + 64 ≤ MEMORY_BYTES) (hdb : dst + 64 ≤ MEMORY_BYTES) (hk : k + 1 < 2 ^ 64)
    (hdisj : dst + 64 ≤ src ∨ src + 64 ≤ dst) :
    ∃ t, Steps im s 20 20 t ∧
      t.pc = (if k = 0 then pc + 88#64 else pc + 8#64) ∧
      t.getReg .x10 = W (src + 64) ∧ t.getReg .x11 = W (dst + 64) ∧ t.getReg .x6 = W k ∧
      RegsPreserved [.x6, .x10, .x11, .x28] s t ∧
      MemEqOutside [(dst, dst + 64)] s t ∧
      (∀ i < 8, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨u1, r1, p1, rp1, fr1, w1⟩ := cp8x_lane cp8xL0Block (by decide) (off := 0) (pOff := 8)
    (CodeAt.sub hc 2 2 (by decide)) hpc h10 h11 hs8 hd8 (by decide) (by omega) (by omega) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨u2, r2, p2, rp2, fr2, w2⟩ := cp8x_lane cp8xL1Block (by decide) (off := 8) (pOff := 16)
    (CodeAt.sub hc 4 2 (by decide)) p1 ((rp1 .x10 (by decide)).trans h10) ((rp1 .x11 (by decide)).trans h11)
    hs8 hd8 (by decide) (by omega) (by omega) (Or.inl rfl)
  obtain ⟨u3, r3, p3, rp3, fr3, w3⟩ := cp8x_lane cp8xL2Block (by decide) (off := 16) (pOff := 24)
    (CodeAt.sub hc 6 2 (by decide)) p2 ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10))
    ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11))
    hs8 hd8 (by decide) (by omega) (by omega) (Or.inl rfl)
  obtain ⟨u4, r4, p4, rp4, fr4, w4⟩ := cp8x_lane cp8xL3Block (by decide) (off := 24) (pOff := 32)
    (CodeAt.sub hc 8 2 (by decide)) p3
    ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10)))
    ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11)))
    hs8 hd8 (by decide) (by omega) (by omega) (Or.inl rfl)
  obtain ⟨u5, r5, p5, rp5, fr5, w5⟩ := cp8x_lane cp8xL4Block (by decide) (off := 32) (pOff := 40)
    (CodeAt.sub hc 10 2 (by decide)) p4
    ((rp4 .x10 (by decide)).trans ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10))))
    ((rp4 .x11 (by decide)).trans ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11))))
    hs8 hd8 (by decide) (by omega) (by omega) (Or.inl rfl)
  obtain ⟨u6, r6, p6, rp6, fr6, w6⟩ := cp8x_lane cp8xL5Block (by decide) (off := 40) (pOff := 48)
    (CodeAt.sub hc 12 2 (by decide)) p5
    ((rp5 .x10 (by decide)).trans ((rp4 .x10 (by decide)).trans ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10)))))
    ((rp5 .x11 (by decide)).trans ((rp4 .x11 (by decide)).trans ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11)))))
    hs8 hd8 (by decide) (by omega) (by omega) (Or.inl rfl)
  obtain ⟨u7, r7, p7, rp7, fr7, w7⟩ := cp8x_lane cp8xL6Block (by decide) (off := 48) (pOff := 56)
    (CodeAt.sub hc 14 2 (by decide)) p6
    ((rp6 .x10 (by decide)).trans ((rp5 .x10 (by decide)).trans ((rp4 .x10 (by decide)).trans ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10))))))
    ((rp6 .x11 (by decide)).trans ((rp5 .x11 (by decide)).trans ((rp4 .x11 (by decide)).trans ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11))))))
    hs8 hd8 (by decide) (by omega) (by omega) (Or.inl rfl)
  obtain ⟨u8, r8, p8, rp8, fr8, w8⟩ := cp8x_lane cp8xL7Block (by decide) (off := 56) (pOff := 64)
    (CodeAt.sub hc 16 2 (by decide)) p7
    ((rp7 .x10 (by decide)).trans ((rp6 .x10 (by decide)).trans ((rp5 .x10 (by decide)).trans ((rp4 .x10 (by decide)).trans ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10)))))))
    ((rp7 .x11 (by decide)).trans ((rp6 .x11 (by decide)).trans ((rp5 .x11 (by decide)).trans ((rp4 .x11 (by decide)).trans ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11)))))))
    hs8 hd8 (by decide) (by omega) (by omega) (Or.inl rfl)
  have hrp8 : RegsPreserved [.x28] s u8 := fun r hr =>
    (rp8 r hr).trans ((rp7 r hr).trans ((rp6 r hr).trans ((rp5 r hr).trans
      ((rp4 r hr).trans ((rp3 r hr).trans ((rp2 r hr).trans (rp1 r hr)))))))
  have hsubT : CodeAt im (pc + 72#64) cp8xTlCode := CodeAt.sub hc 18 4 (by decide)
  let t := cp8xTlBlock.res.st.toState u8 (cp8xTlBlock.res.pc.eval u8 + ((pc + 72#64) - 0x1000#64))
  have rT : Steps im u8 4 4 t := symRun_reloc cp8xTlBlock (by decide) hsubT u8 p8 trivial
  have rpT : RegsPreserved [.x6, .x10, .x11] u8 t := SymState.regsPreserved rfl u8 _
  have hmT : ∀ a, t.getMem a = u8.getMem a := SymState.memEq_of_nil rfl u8 _
  have hu8_10 : u8.getReg .x10 = W src := (hrp8 .x10 (by decide)).trans h10
  have hu8_11 : u8.getReg .x11 = W dst := (hrp8 .x11 (by decide)).trans h11
  have hu8_6  : u8.getReg .x6  = W (k + 1) := (hrp8 .x6 (by decide)).trans h6
  have htpc : t.pc = if k = 0 then pc + 88#64 else pc + 8#64 := by
    simp only [t, SymState.toState_pc, cp8xTlBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu8_6]
    rw [bv_add_neg1 (by omega) hk, show k + 1 - 1 = k by omega, bv_bne_zero_iff (by omega)]
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]
      exact bv_reloc_off pc _ _ _ rfl
    · rw [if_neg hk0, if_pos (by simp [hk0])]
      exact bv_reloc_off pc _ _ _ rfl
  refine ⟨t, Steps.of_eq ((((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans rT) rfl rfl,
    htpc,
    by simp only [t, SymState.toState_getReg, cp8xTlBlock.res, RegFile.get, E.eval, BinOp.eval, hu8_10]; exact bv_ofNat_add src 64,
    by simp only [t, SymState.toState_getReg, cp8xTlBlock.res, RegFile.get, E.eval, BinOp.eval, hu8_11]; exact bv_ofNat_add dst 64,
    by simp only [t, SymState.toState_getReg, cp8xTlBlock.res, RegFile.get, E.eval, BinOp.eval, hu8_6]; exact bv_add_neg1 (by omega) hk,
    fun r hr => (rpT r (by simp at hr ⊢; tauto)).trans (hrp8 r (by simp at hr ⊢; tauto)),
    ?_, ?_⟩
  · intro a ha
    have hout := ha (dst, dst + 64) (List.mem_cons_self ..)
    exact (hmT a).trans ((fr8 a (by simp; omega)).trans ((fr7 a (by simp; omega)).trans
      ((fr6 a (by simp; omega)).trans ((fr5 a (by simp; omega)).trans
      ((fr4 a (by simp; omega)).trans ((fr3 a (by simp; omega)).trans
      ((fr2 a (by simp; omega)).trans (fr1 a (by simp; omega)))))))))
  · intro i hi
    rw [hmT]
    interval_cases i
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega),
          fr4 _ (by simp; omega),
          fr3 _ (by simp; omega),
          fr2 _ (by simp; omega)]; exact w1
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega),
          fr4 _ (by simp; omega),
          fr3 _ (by simp; omega), w2,
          fr1 _ (by simp; omega)]
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega),
          fr4 _ (by simp; omega), w3,
          fr2 _ (by simp; omega),
          fr1 _ (by simp; omega)]
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega), w4,
          fr3 _ (by simp; omega),
          fr2 _ (by simp; omega),
          fr1 _ (by simp; omega)]
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega), w5,
          fr4 _ (by simp; omega),
          fr3 _ (by simp; omega),
          fr2 _ (by simp; omega),
          fr1 _ (by simp; omega)]
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega), w6,
          fr5 _ (by simp; omega),
          fr4 _ (by simp; omega),
          fr3 _ (by simp; omega),
          fr2 _ (by simp; omega),
          fr1 _ (by simp; omega)]
    · rw [fr8 _ (by simp; omega), w7,
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega),
          fr4 _ (by simp; omega),
          fr3 _ (by simp; omega),
          fr2 _ (by simp; omega),
          fr1 _ (by simp; omega)]
    · rw [w8,
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega),
          fr4 _ (by simp; omega),
          fr3 _ (by simp; omega),
          fr2 _ (by simp; omega),
          fr1 _ (by simp; omega)]

private theorem cp8x_loop {im : Image} {pc : Word} (hc : CodeAt im pc dpCode) :
    ∀ (m : Nat) (s : MachineState) (src dst : Nat),
      1 ≤ m → s.pc = pc + 8#64 →
      s.getReg .x10 = W src → s.getReg .x11 = W dst → s.getReg .x6 = W m →
      src % 8 = 0 → dst % 8 = 0 →
      src + 64 * m ≤ MEMORY_BYTES → dst + 64 * m ≤ MEMORY_BYTES →
      (dst + 64 * m ≤ src ∨ src + 64 * m ≤ dst) →
      ∃ t, Steps im s (20 * m) (20 * m) t ∧ t.pc = pc + 88#64 ∧
        t.getReg .x10 = W (src + 64 * m) ∧ t.getReg .x11 = W (dst + 64 * m) ∧ t.getReg .x6 = 0#64 ∧
        RegsPreserved [.x6, .x10, .x11, .x28] s t ∧
        MemEqOutside [(dst, dst + 64 * m)] s t ∧
        (∀ i < 8 * m, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro m
  induction m with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro s src dst _ hpc h10 h11 h6 hs8 hd8 hsb hdb hdisj
    obtain ⟨u, hru, hupc, hu10, hu11, hu6, hupres, hufr, hucopy⟩ :=
      cp8x_step hc hpc h10 h11 h6 hs8 hd8 (by omega) (by omega) (by omega) (by omega)
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl] at hupc
      exact ⟨u, hru, hupc, hu10, hu11, hu6, hupres, hufr, hucopy⟩
    · rw [if_neg hk] at hupc
      obtain ⟨t, hrt, htpc, ht10, ht11, ht6, htpres, htfr, htcopy⟩ :=
        ih u (src + 64) (dst + 64) (by omega) hupc hu10 hu11 hu6
          (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨t, Steps.of_eq (hru.trans hrt) (by omega) (by omega), htpc,
        by rw [ht10]; congr 1; omega, by rw [ht11]; congr 1; omega, ht6,
        hupres.trans htpres (fun _ h => h) (fun _ h => h), ?_, ?_⟩
      · intro a ha
        have hout := ha (dst, dst + 64 * (k + 1)) (List.mem_cons_self ..)
        exact (htfr a (by simp; omega)).trans (hufr a (by simp; omega))
      · intro i hi
        by_cases hi8 : i < 8
        · have h1 : t.getMem (W (dst + 8 * i)) = u.getMem (W (dst + 8 * i)) := by
            apply htfr; simp; omega
          exact h1.trans (hucopy i hi8)
        · have h1 := htcopy (i - 8) (by omega)
          rw [show dst + 64 + 8 * (i - 8) = dst + 8 * i by omega,
              show src + 64 + 8 * (i - 8) = src + 8 * i by omega] at h1
          have h2 : u.getMem (W (src + 8 * i)) = s.getMem (W (src + 8 * i)) := by
            apply hufr; simp; omega
          exact h1.trans h2

private theorem cp1x_step {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {src dst k : Nat}
    (hpc : s.pc = pc + 96#64)
    (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W dst) (h12 : s.getReg .x12 = W (k + 1))
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0)
    (hsb : src + 8 ≤ MEMORY_BYTES) (hdb : dst + 8 ≤ MEMORY_BYTES) (hk : k + 1 < 2 ^ 64)
    (hdisj : dst + 8 ≤ src ∨ src + 8 ≤ dst) :
    ∃ t, Steps im s 6 6 t ∧
      t.pc = (if k = 0 then pc + 120#64 else pc + 96#64) ∧
      t.getReg .x10 = W (src + 8) ∧ t.getReg .x11 = W (dst + 8) ∧ t.getReg .x12 = W k ∧
      RegsPreserved [.x10, .x11, .x12, .x28] s t ∧
      MemEqOutside [(dst, dst + 8)] s t ∧
      t.getMem (W dst) = s.getMem (W src) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  have hsub : CodeAt im (pc + 96#64) cp1xCode := CodeAt.sub hc 24 6 (by decide)
  have hobl : cp1xBlock.res.obligs s := by
    simp only [Result.obligs, cp1xBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, h11, BitVec.add_zero]
    exact ⟨accessValid_8 dst hd8 hdb, accessValid_8 src hs8 hsb⟩
  let t := cp1xBlock.res.st.toState s (cp1xBlock.res.pc.eval s + ((pc + 96#64) - 0x1000#64))
  have hrun : Steps im s 6 6 t := symRun_reloc cp1xBlock (by decide) hsub s hpc hobl
  have hpres : RegsPreserved [.x10, .x11, .x12, .x28] s t := SymState.regsPreserved rfl s _
  have hx10 : t.getReg .x10 = W (src + 8) := by
    simp only [t, SymState.toState_getReg, cp1xBlock.res, RegFile.get, E.eval, BinOp.eval, h10]
    exact bv_ofNat_add src 8
  have hx11 : t.getReg .x11 = W (dst + 8) := by
    simp only [t, SymState.toState_getReg, cp1xBlock.res, RegFile.get, E.eval, BinOp.eval, h11]
    exact bv_ofNat_add dst 8
  have hx12 : t.getReg .x12 = W k := by
    simp only [t, SymState.toState_getReg, cp1xBlock.res, RegFile.get, E.eval, BinOp.eval, h12]
    exact bv_add_neg1 (by omega) hk
  have htpc : t.pc = if k = 0 then pc + 120#64 else pc + 96#64 := by
    simp only [t, SymState.toState_pc, cp1xBlock.res, E.eval, CmpOp.eval, BinOp.eval, h12]
    rw [bv_add_neg1 (by omega) hk, show k + 1 - 1 = k by omega, bv_bne_zero_iff (by omega)]
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]
      exact bv_reloc_off pc _ _ _ rfl
    · rw [if_neg hk0, if_pos (by simp [hk0])]
      exact bv_reloc_off pc _ _ _ rfl
  have hfr : MemEqOutside [(dst, dst + 8)] s t := by
    refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
    have hout := ha (dst, dst + 8) (List.mem_cons_self ..)
    simp only [cp1xBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    rintro rfl
    simp only [Addr.eval, E.eval, h11, BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega : dst < 2 ^ 64)] at hout; omega
  have hcopy : t.getMem (W dst) = s.getMem (W src) := by
    simp only [t, SymState.toState_getMem, cp1xBlock.res, memEval, Addr.eval, E.eval, h10, h11,
      BitVec.add_zero, ↓reduceIte]
  exact ⟨t, hrun, htpc, hx10, hx11, hx12, hpres, hfr, hcopy⟩

private theorem cp1x_loop {im : Image} {pc : Word} (hc : CodeAt im pc dpCode) :
    ∀ (m : Nat) (s : MachineState) (src dst : Nat),
      1 ≤ m → s.pc = pc + 96#64 →
      s.getReg .x10 = W src → s.getReg .x11 = W dst → s.getReg .x12 = W m →
      src % 8 = 0 → dst % 8 = 0 →
      src + 8 * m ≤ MEMORY_BYTES → dst + 8 * m ≤ MEMORY_BYTES →
      (dst + 8 * m ≤ src ∨ src + 8 * m ≤ dst) →
      ∃ t, Steps im s (6 * m) (6 * m) t ∧ t.pc = pc + 120#64 ∧
        t.getReg .x10 = W (src + 8 * m) ∧ t.getReg .x11 = W (dst + 8 * m) ∧ t.getReg .x12 = 0#64 ∧
        RegsPreserved [.x10, .x11, .x12, .x28] s t ∧
        MemEqOutside [(dst, dst + 8 * m)] s t ∧
        (∀ i < m, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro m
  induction m with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro s src dst _ hpc h10 h11 h12 hs8 hd8 hsb hdb hdisj
    obtain ⟨u, hru, hupc, hu10, hu11, hu12, hupres, hufr, hucopy⟩ :=
      cp1x_step hc hpc h10 h11 h12 hs8 hd8 (by omega) (by omega) (by omega) (by omega)
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl] at hupc
      refine ⟨u, hru, hupc, hu10, hu11, hu12, hupres, hufr, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      simpa using hucopy
    · rw [if_neg hk] at hupc
      obtain ⟨t, hrt, htpc, ht10, ht11, ht12, htpres, htfr, htcopy⟩ :=
        ih u (src + 8) (dst + 8) (by omega) hupc hu10 hu11 hu12
          (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨t, Steps.of_eq (hru.trans hrt) (by omega) (by omega), htpc,
        by rw [ht10]; congr 1; omega, by rw [ht11]; congr 1; omega, ht12,
        hupres.trans htpres (fun _ h => h) (fun _ h => h), ?_, ?_⟩
      · intro a ha
        have hout := ha (dst, dst + 8 * (k + 1)) (List.mem_cons_self ..)
        exact (htfr a (by simp; omega)).trans (hufr a (by simp; omega))
      · intro i hi
        cases i with
        | zero =>
          have h1 : t.getMem (W dst) = u.getMem (W dst) := by
            apply htfr; simp; omega
          simpa using h1.trans hucopy
        | succ j =>
          have h1 := htcopy j (by omega)
          rw [show dst + 8 + 8 * j = dst + 8 * (j + 1) by omega,
              show src + 8 + 8 * j = src + 8 * (j + 1) by omega] at h1
          have h2 : u.getMem (W (src + 8 * (j + 1))) = s.getMem (W (src + 8 * (j + 1))) := by
            apply hufr; simp; omega
          exact h1.trans h2

/-- Position-independent 8x-unrolled dword copy (`COPY_LOOP` at `pc + 0`). -/
theorem copyLoop_run {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {src dst n : Nat}
    (hpc : s.pc = pc)
    (h10 : s.getReg .x10 = W src) (h11 : s.getReg .x11 = W dst) (h12 : s.getReg .x12 = W n)
    (hs8 : src % 8 = 0) (hd8 : dst % 8 = 0)
    (hsb : src + 8 * n ≤ MEMORY_BYTES) (hdb : dst + 8 * n ≤ MEMORY_BYTES)
    (hdisj : dst + 8 * n ≤ src ∨ src + 8 * n ≤ dst) :
    ∃ t, Steps im s (copySteps n) (copySteps n) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = W (src + 8 * n) ∧ t.getReg .x11 = W (dst + 8 * n) ∧
      RegsPreserved [.x6, .x10, .x11, .x12, .x28] s t ∧
      MemEqOutside [(dst, dst + 8 * n)] s t ∧
      (∀ i < n, t.getMem (W (dst + 8 * i)) = s.getMem (W (src + 8 * i))) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  have hn : n < 2 ^ 64 := by omega
  -- 1. Head block (srli x6, x12, 3; beq x6, x0, +80)
  have hcH : CodeAt im (pc + 0#64) cpHeadCode := CodeAt.sub hc 0 2 (by decide)
  let u1 := cpHeadBlock.res.st.toState s (cpHeadBlock.res.pc.eval s + ((pc + 0#64) - 0x1000#64))
  have hrH : Steps im s 2 2 u1 := symRun_reloc cpHeadBlock (by decide) hcH s (by rw [hpc, BitVec.add_zero]) trivial
  have hu1_pres : RegsPreserved [.x6] s u1 := SymState.regsPreserved rfl s _
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_x6 : u1.getReg .x6 = W (n / 8) := by
    simp only [u1, SymState.toState_getReg, cpHeadBlock.res, RegFile.get, E.eval, BinOp.eval, h12]
    exact bv_srli3 hn
  have hu1_pc : u1.pc = if n / 8 = 0 then pc + 88#64 else pc + 8#64 := by
    simp only [u1, SymState.toState_pc, cpHeadBlock.res, E.eval, CmpOp.eval, BinOp.eval, h12]
    rw [bv_srli3 hn]
    by_cases hq : n / 8 = 0
    · rw [if_pos hq, hq, show (W 0 == 0#64) = true from rfl, if_pos rfl]
      exact bv_reloc_off pc _ _ _ rfl
    · have hne : (W (n / 8) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro e
        have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      rw [if_neg hq, hne, if_neg Bool.false_ne_true]
      exact bv_reloc_off pc _ _ _ rfl
  -- 2. Main 8x loop (if n / 8 > 0)
  have hmid : ∃ u2, Steps im u1 (if n / 8 = 0 then 0 else 20 * (n / 8))
      (if n / 8 = 0 then 0 else 20 * (n / 8)) u2 ∧
      u2.pc = pc + 88#64 ∧ u2.getReg .x10 = W (src + 64 * (n / 8)) ∧
      u2.getReg .x11 = W (dst + 64 * (n / 8)) ∧ u2.getReg .x12 = W n ∧
      RegsPreserved [.x6, .x10, .x11, .x28] u1 u2 ∧
      MemEqOutside [(dst, dst + 64 * (n / 8))] u1 u2 ∧
      (∀ i < 8 * (n / 8), u2.getMem (W (dst + 8 * i)) = u1.getMem (W (src + 8 * i))) := by
    by_cases hq : n / 8 = 0
    · rw [if_pos hq] at hu1_pc ⊢
      exact ⟨u1, Steps.refl _, hu1_pc, by simpa [hq] using (hu1_pres .x10 (by decide)).trans h10,
        by simpa [hq] using (hu1_pres .x11 (by decide)).trans h11,
        (hu1_pres .x12 (by decide)).trans h12, fun _ _ => rfl, fun _ _ => rfl, fun _ hi => by omega⟩
    · rw [if_neg hq] at hu1_pc ⊢
      obtain ⟨u2, hr2, hp2, h210, h211, _, h2pres, h2fr, h2cp⟩ :=
        cp8x_loop hc (n / 8) u1 src dst (by omega) hu1_pc
          ((hu1_pres .x10 (by decide)).trans h10) ((hu1_pres .x11 (by decide)).trans h11) hu1_x6
          hs8 hd8 (by omega) (by omega) (by omega)
      exact ⟨u2, hr2, hp2, h210, h211, (h2pres .x12 (by decide)).trans ((hu1_pres .x12 (by decide)).trans h12),
        h2pres, h2fr, h2cp⟩
  obtain ⟨u2, hr2, hu2_pc, hu2_x10, hu2_x11, hu2_x12, hu2_pres, hu2_fr, hu2_cp⟩ := hmid
  -- 3. Tail check (andi x12, x12, 7; beq x12, x0, +28)
  have hcT : CodeAt im (pc + 88#64) cpTailCode := CodeAt.sub hc 22 2 (by decide)
  let u3 := cpTailBlock.res.st.toState u2 (cpTailBlock.res.pc.eval u2 + ((pc + 88#64) - 0x1000#64))
  have hrT : Steps im u2 2 2 u3 := symRun_reloc cpTailBlock (by decide) hcT u2 hu2_pc trivial
  have hu3_pres : RegsPreserved [.x12] u2 u3 := SymState.regsPreserved rfl u2 _
  have hu3_mem : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have hu3_x12 : u3.getReg .x12 = W (n % 8) := by
    simp only [u3, SymState.toState_getReg, cpTailBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_x12]
    exact bv_andi7 hn
  have hu3_pc : u3.pc = if n % 8 = 0 then pc + 120#64 else pc + 96#64 := by
    simp only [u3, SymState.toState_pc, cpTailBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu2_x12]
    rw [bv_andi7 hn]
    by_cases hr : n % 8 = 0
    · rw [if_pos hr, hr, show (W 0 == 0#64) = true from rfl, if_pos rfl]
      exact bv_reloc_off pc _ _ _ rfl
    · have hne : (W (n % 8) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro e
        have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      rw [if_neg hr, hne, if_neg Bool.false_ne_true]
      exact bv_reloc_off pc _ _ _ rfl
  -- 4. 1x tail loop (if n % 8 > 0)
  have htail : ∃ u4, Steps im u3 (if n % 8 = 0 then 0 else 6 * (n % 8))
      (if n % 8 = 0 then 0 else 6 * (n % 8)) u4 ∧
      u4.pc = pc + 120#64 ∧ u4.getReg .x10 = W (src + 8 * n) ∧
      u4.getReg .x11 = W (dst + 8 * n) ∧
      RegsPreserved [.x10, .x11, .x12, .x28] u3 u4 ∧
      MemEqOutside [(dst + 64 * (n / 8), dst + 8 * n)] u3 u4 ∧
      (∀ i < n % 8, u4.getMem (W (dst + 64 * (n / 8) + 8 * i)) = u3.getMem (W (src + 64 * (n / 8) + 8 * i))) := by
    by_cases hr : n % 8 = 0
    · rw [if_pos hr] at hu3_pc ⊢
      exact ⟨u3, Steps.refl _, hu3_pc,
        by rw [(hu3_pres .x10 (by decide)).trans hu2_x10]; congr 1; omega,
        by rw [(hu3_pres .x11 (by decide)).trans hu2_x11]; congr 1; omega,
        fun _ _ => rfl, fun _ _ => rfl, fun _ hi => by omega⟩
    · rw [if_neg hr] at hu3_pc ⊢
      obtain ⟨u4, hr4, hp4, h410, h411, _, h4pres, h4fr, h4cp⟩ :=
        cp1x_loop hc (n % 8) u3 (src + 64 * (n / 8)) (dst + 64 * (n / 8)) (by omega) hu3_pc
          ((hu3_pres .x10 (by decide)).trans hu2_x10) ((hu3_pres .x11 (by decide)).trans hu2_x11) hu3_x12
          (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨u4, hr4, hp4, by rw [h410]; congr 1; omega, by rw [h411]; congr 1; omega, h4pres, ?_, h4cp⟩
      simpa [show dst + 64 * (n / 8) + 8 * (n % 8) = dst + 8 * n by omega] using h4fr
  obtain ⟨u4, hr4, hu4_pc, hu4_x10, hu4_x11, hu4_pres, hu4_fr, hu4_cp⟩ := htail
  -- 5. Return (jalr x0, x1, 0)
  have hrRet : Steps im u4 1 1 (u4.setPC (u4.getReg .x1 &&& ~~~1#64)) :=
    Steps.of_ret hc 30 rfl u4 hu4_pc
  have hpres_all : RegsPreserved [.x6, .x10, .x11, .x12, .x28] s (u4.setPC (u4.getReg .x1 &&& ~~~1#64)) := by
    intro r hr
    simp only [MachineState.getReg_setPC]
    exact (hu4_pres r (by simp at hr ⊢; tauto)).trans
      ((hu3_pres r (by simp at hr ⊢; tauto)).trans
        ((hu2_pres r (by simp at hr ⊢; tauto)).trans
          (hu1_pres r (by simp at hr ⊢; tauto))))
  refine ⟨u4.setPC (u4.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((((hrH.trans hr2).trans hrT).trans hr4).trans hrRet)
      (by unfold copySteps; omega) (by unfold copySteps; omega),
    by change u4.getReg .x1 &&& ~~~1#64 = _; rw [show u4.getReg .x1 = s.getReg .x1 from hpres_all .x1 (by decide)],
    hu4_x10, hu4_x11, hpres_all, ?_, ?_⟩
  · intro a ha
    have hout := ha (dst, dst + 8 * n) (List.mem_cons_self ..)
    simp only [MachineState.getMem_setPC]
    exact (hu4_fr a (by simp; omega)).trans ((hu3_mem a).trans ((hu2_fr a (by simp; omega)).trans (hu1_mem a)))
  · intro i hi
    simp only [MachineState.getMem_setPC]
    by_cases hlt : i < 8 * (n / 8)
    · have h1 : u4.getMem (W (dst + 8 * i)) = u3.getMem (W (dst + 8 * i)) := by
        apply hu4_fr; simp; omega
      exact h1.trans ((hu3_mem _).trans ((hu2_cp i hlt).trans (hu1_mem _)))
    · have h1 := hu4_cp (i - 8 * (n / 8)) (by omega)
      rw [show dst + 64 * (n / 8) + 8 * (i - 8 * (n / 8)) = dst + 8 * i by omega,
          show src + 64 * (n / 8) + 8 * (i - 8 * (n / 8)) = src + 8 * i by omega] at h1
      have h2 : u2.getMem (W (src + 8 * i)) = u1.getMem (W (src + 8 * i)) := by
        apply hu2_fr; simp; omega
      exact h1.trans ((hu3_mem _).trans (h2.trans (hu1_mem _)))

/-! ### 4. Subroutine 2: `DP_STEP` (words 31..108) -/

abbrev dpInitCode  : List (BitVec 32) := (dpCode.drop 31).take 2
abbrev dpPreL0Code : List (BitVec 32) := (dpCode.drop 33).take 3
abbrev dpPreL1Code : List (BitVec 32) := (dpCode.drop 36).take 3
abbrev dpPreL2Code : List (BitVec 32) := (dpCode.drop 39).take 3
abbrev dpPreL3Code : List (BitVec 32) := (dpCode.drop 42).take 3
abbrev dpPreL4Code : List (BitVec 32) := (dpCode.drop 45).take 3
abbrev dpPreL5Code : List (BitVec 32) := (dpCode.drop 48).take 3
abbrev dpPreL6Code : List (BitVec 32) := (dpCode.drop 51).take 3
abbrev dpPreL7Code : List (BitVec 32) := (dpCode.drop 54).take 3
abbrev dpPreTlCode : List (BitVec 32) := (dpCode.drop 57).take 4
abbrev dpMidCode   : List (BitVec 32) := (dpCode.drop 61).take 2
abbrev dp8xL0Code  : List (BitVec 32) := (dpCode.drop 63).take 5
abbrev dp8xL1Code  : List (BitVec 32) := (dpCode.drop 68).take 5
abbrev dp8xL2Code  : List (BitVec 32) := (dpCode.drop 73).take 5
abbrev dp8xL3Code  : List (BitVec 32) := (dpCode.drop 78).take 5
abbrev dp8xL4Code  : List (BitVec 32) := (dpCode.drop 83).take 5
abbrev dp8xL5Code  : List (BitVec 32) := (dpCode.drop 88).take 5
abbrev dp8xL6Code  : List (BitVec 32) := (dpCode.drop 93).take 5
abbrev dp8xL7Code  : List (BitVec 32) := (dpCode.drop 98).take 5
abbrev dp8xTlCode  : List (BitVec 32) := (dpCode.drop 103).take 5

shrincs_block dpInitBlock  := symRun {} dpInitCode  0x1000#64 2
shrincs_block dpPreL0Block := symRun {} dpPreL0Code 0x1000#64 3
shrincs_block dpPreL1Block := symRun {} dpPreL1Code 0x1000#64 3
shrincs_block dpPreL2Block := symRun {} dpPreL2Code 0x1000#64 3
shrincs_block dpPreL3Block := symRun {} dpPreL3Code 0x1000#64 3
shrincs_block dpPreL4Block := symRun {} dpPreL4Code 0x1000#64 3
shrincs_block dpPreL5Block := symRun {} dpPreL5Code 0x1000#64 3
shrincs_block dpPreL6Block := symRun {} dpPreL6Code 0x1000#64 3
shrincs_block dpPreL7Block := symRun {} dpPreL7Code 0x1000#64 3
shrincs_block dpPreTlBlock := symRun {} dpPreTlCode 0x1000#64 4
shrincs_block dpMidBlock   := symRun {} dpMidCode   0x1000#64 2
shrincs_block dp8xL0Block  := symRun {} dp8xL0Code  0x1000#64 5
shrincs_block dp8xL1Block  := symRun {} dp8xL1Code  0x1000#64 5
shrincs_block dp8xL2Block  := symRun {} dp8xL2Code  0x1000#64 5
shrincs_block dp8xL3Block  := symRun {} dp8xL3Code  0x1000#64 5
shrincs_block dp8xL4Block  := symRun {} dp8xL4Code  0x1000#64 5
shrincs_block dp8xL5Block  := symRun {} dp8xL5Code  0x1000#64 5
shrincs_block dp8xL6Block  := symRun {} dp8xL6Code  0x1000#64 5
shrincs_block dp8xL7Block  := symRun {} dp8xL7Code  0x1000#64 5
shrincs_block dp8xTlBlock  := symRun {} dp8xTlCode  0x1000#64 5

def dpStepCycles (b8 : Nat) : Nat := 145 + 45 * (b8 - 5)

private theorem count_add_bv {w p k s : Nat} :
    W (count w p (k + 1) (s + 1)) =
      W (count w p (k + 1) s) + W (count w p k (s + 1)) -
      W (if widthAt w p k ≤ s + 1 then count w p k (s + 1 - widthAt w p k) else 0) := by
  have h := count_step w p k s
  unfold dc at h
  have hbv : W (count w p (k + 1) (s + 1)) +
      W (if widthAt w p k ≤ s + 1 then count w p k (s + 1 - widthAt w p k) else 0) =
      W (count w p (k + 1) s) + W (count w p k (s + 1)) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, h]
  bv_omega

private theorem count_add_pre_bv {w p k s : Nat} (hlt : s + 1 < widthAt w p k) :
    W (count w p (k + 1) (s + 1)) = W (count w p (k + 1) s) + W (count w p k (s + 1)) := by
  have h := count_step w p k s
  unfold dc at h
  rw [if_neg (by omega), Nat.add_zero] at h
  rw [← BitVec.ofNat_add, h]

private theorem dpPre_lane {im : Image} {pc : Word} {code : List (BitVec 32)} {r : Result}
    (hb : symRun {} code 0x1000#64 3 = some r) (hindep : allPcIndep code = true)
    {s : MachineState} {pBase cBase off pOff : Nat}
    {acc pVal : Word}
    (hsub : CodeAt im (pc + W pOff) code) (hpc : s.pc = pc + W pOff)
    (h10 : s.getReg .x10 = W pBase) (h11 : s.getReg .x11 = W cBase) (h5 : s.getReg .x5 = acc)
    (hp8 : pBase % 8 = 0) (hc8 : cBase % 8 = 0) (ho8 : off % 8 = 0)
    (hpb : pBase + off + 8 ≤ MEMORY_BYTES) (hcb : cBase + off + 8 ≤ MEMORY_BYTES)
    (hmv : s.getMem (W (pBase + off)) = pVal)
    (hres : r = ⟨⟨(RegFile.init.set .x28 (.ld (.bin .add (.reg .x10) (.c (W off))))).set .x5
          (.bin .add (.reg .x5) (.ld (.bin .add (.reg .x10) (.c (W off))))),
        [(⟨some (.reg .x11), W off⟩, .bin .add (.reg .x5) (.ld (.bin .add (.reg .x10) (.c (W off)))))],
        [.valid ⟨some (.reg .x11), W off⟩ 8, .valid ⟨some (.reg .x10), W off⟩ 8]⟩,
        .c (0x1000#64 + 12#64), .fuel, 3, 3⟩ ∨
      (off = 0 ∧ r = ⟨⟨(RegFile.init.set .x28 (.ld (.reg .x10))).set .x5
          (.bin .add (.reg .x5) (.ld (.reg .x10))),
        [(⟨some (.reg .x11), 0#64⟩, .bin .add (.reg .x5) (.ld (.reg .x10)))],
        [.valid ⟨some (.reg .x11), 0#64⟩ 8, .valid ⟨some (.reg .x10), 0#64⟩ 8]⟩,
        .c (0x1000#64 + 12#64), .fuel, 3, 3⟩)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc + W (pOff + 12) ∧
      t.getReg .x5 = acc + pVal ∧
      RegsPreserved [.x5, .x28] s t ∧
      MemEqOutside [(cBase + off, cBase + off + 8)] s t ∧
      t.getMem (W (cBase + off)) = acc + pVal := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  rcases hres with rfl | ⟨rfl, rfl⟩
  · let st0 : SymState := ⟨(RegFile.init.set .x28 (.ld (.bin .add (.reg .x10) (.c (W off))))).set .x5
          (.bin .add (.reg .x5) (.ld (.bin .add (.reg .x10) (.c (W off))))),
        [(⟨some (.reg .x11), W off⟩, .bin .add (.reg .x5) (.ld (.bin .add (.reg .x10) (.c (W off)))))],
        [.valid ⟨some (.reg .x11), W off⟩ 8, .valid ⟨some (.reg .x10), W off⟩ 8]⟩
    let t := st0.toState s (E.eval s (.c (0x1000#64 + 12#64)) + ((pc + W pOff) - 0x1000#64))
    have hrun : Steps im s 3 3 t := symRun_reloc hb hindep hsub s hpc (by
      simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, h11, bv_ofNat_add]
      exact ⟨accessValid_8 _ (by omega) (by omega), accessValid_8 _ (by omega) (by omega)⟩)
    refine ⟨t, hrun, ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_⟩
    · simp only [t, SymState.toState_pc, E.eval]
      rw [show W (pOff + 12) = W pOff + 12#64 from (bv_ofNat_add pOff 12).symm]; bv_omega
    · simp only [t, st0, SymState.toState_getReg, RegFile.get, RegFile.set, E.eval, BinOp.eval,
        h5, h10, bv_ofNat_add, hmv]
    · refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
      have hout := ha (cBase + off, cBase + off + 8) (List.mem_cons_self ..)
      simp only [st0, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; rintro rfl
      simp only [Addr.eval, E.eval, h11, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega : cBase + off < 2 ^ 64)] at hout
      omega
    · simp only [t, st0, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
        h5, h10, h11, bv_ofNat_add, hmv, ↓reduceIte]
  · let st0 : SymState := ⟨(RegFile.init.set .x28 (.ld (.reg .x10))).set .x5
          (.bin .add (.reg .x5) (.ld (.reg .x10))),
        [(⟨some (.reg .x11), 0#64⟩, .bin .add (.reg .x5) (.ld (.reg .x10)))],
        [.valid ⟨some (.reg .x11), 0#64⟩ 8, .valid ⟨some (.reg .x10), 0#64⟩ 8]⟩
    let t := st0.toState s (E.eval s (.c (0x1000#64 + 12#64)) + ((pc + W pOff) - 0x1000#64))
    have hrun : Steps im s 3 3 t := symRun_reloc hb hindep hsub s hpc (by
      simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, h11, BitVec.add_zero]
      exact ⟨accessValid_8 _ (by omega) (by omega), accessValid_8 _ (by omega) (by omega)⟩)
    refine ⟨t, hrun, ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_⟩
    · simp only [t, SymState.toState_pc, E.eval]
      rw [show W (pOff + 12) = W pOff + 12#64 from (bv_ofNat_add pOff 12).symm]; bv_omega
    · simp only [t, st0, SymState.toState_getReg, RegFile.get, RegFile.set, E.eval, BinOp.eval,
        h5, h10, Nat.add_zero] at hmv ⊢; rw [hmv]
    · refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
      have hout := ha (cBase + 0, cBase + 0 + 8) (List.mem_cons_self ..)
      simp only [st0, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; rintro rfl
      simp only [Addr.eval, E.eval, h11, BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega : cBase < 2 ^ 64)] at hout
      omega
    · simp only [t, st0, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
        h5, h10, h11, BitVec.add_zero, Nat.add_zero, ↓reduceIte] at hmv ⊢; rw [hmv]

private theorem dpPre_step {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {prev cur w p k idx rem : Nat}
    (hw : 1 < w) (hw_ge : 40 ≤ widthAt w p k)
    (hpc : s.pc = pc + 132#64)
    (h10 : s.getReg .x10 = W (prev + 8 * idx))
    (h11 : s.getReg .x11 = W (cur + 8 * idx))
    (h6 : s.getReg .x6 = W (rem + 1))
    (h5 : s.getReg .x5 = if idx = 0 then 0#64 else W (count w p (k + 1) (idx - 1)))
    (hidx : idx + 8 ≤ 40) (hrem : rem + 1 < 2 ^ 64)
    (hp8 : prev % 8 = 0) (hc8 : cur % 8 = 0)
    (hpb : prev + 8 * (idx + 8) ≤ MEMORY_BYTES) (hcb : cur + 8 * (idx + 8) ≤ MEMORY_BYTES)
    (hdisj : cur + 8 * (idx + 8) ≤ prev + 8 * idx ∨ prev + 8 * (idx + 8) ≤ cur + 8 * idx)
    (hprev : ∀ j < 8, s.getMem (W (prev + 8 * (idx + j))) = W (count w p k (idx + j))) :
    ∃ t, Steps im s 28 28 t ∧
      t.pc = (if rem = 0 then pc + 244#64 else pc + 132#64) ∧
      t.getReg .x10 = W (prev + 8 * (idx + 8)) ∧
      t.getReg .x11 = W (cur + 8 * (idx + 8)) ∧
      t.getReg .x6 = W rem ∧
      t.getReg .x5 = W (count w p (k + 1) (idx + 7)) ∧
      RegsPreserved [.x5, .x6, .x10, .x11, .x28] s t ∧
      MemEqOutside [(cur + 8 * idx, cur + 8 * (idx + 8))] s t ∧
      (∀ j < 8, t.getMem (W (cur + 8 * (idx + j))) = W (count w p (k + 1) (idx + j))) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  set pB := prev + 8 * idx
  set cB := cur + 8 * idx
  have hpB8 : pB % 8 = 0 := by omega
  have hcB8 : cB % 8 = 0 := by omega
  have hpr : ∀ j < 8, s.getMem (W (pB + 8 * j)) = W (count w p k (idx + j)) := by
    intro j hj; rw [show pB + 8 * j = prev + 8 * (idx + j) by omega]; exact hprev j hj
  have hstep0 : (if idx = 0 then 0#64 else W (count w p (k + 1) (idx - 1))) + W (count w p k idx) =
      W (count w p (k + 1) idx) := by
    cases idx with
    | zero => simp [count_zero w p k hw]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact (count_add_pre_bv (by omega)).symm
  have hstep (j : Nat) (hj : j < 7) :
      W (count w p (k + 1) (idx + j)) + W (count w p k (idx + (j + 1))) =
      W (count w p (k + 1) (idx + (j + 1))) := (count_add_pre_bv (by omega)).symm
  obtain ⟨u1, r1, p1, x5_1, rp1, fr1, w1⟩ := dpPre_lane dpPreL0Block (by decide) (off := 0) (pOff := 132)
    (CodeAt.sub hc 33 3 (by decide)) hpc h10 h11 h5 hpB8 hcB8 (by decide) (by omega) (by omega)
    (by simpa using hpr 0 (by decide)) (Or.inr ⟨rfl, rfl⟩)
  rw [hstep0] at x5_1 w1
  obtain ⟨u2, r2, p2, x5_2, rp2, fr2, w2⟩ := dpPre_lane dpPreL1Block (by decide) (off := 8) (pOff := 144)
    (CodeAt.sub hc 36 3 (by decide)) p1 ((rp1 .x10 (by decide)).trans h10) ((rp1 .x11 (by decide)).trans h11) x5_1
    hpB8 hcB8 (by decide) (by omega) (by omega)
    ((fr1 _ (by simp; omega)).trans (hpr 1 (by decide))) (Or.inl rfl)
  have hstep01 : W (count w p (k + 1) idx) + W (count w p k (idx + 1)) = W (count w p (k + 1) (idx + 1)) := by
    simpa using hstep 0 (by decide)
  rw [hstep01] at x5_2 w2
  obtain ⟨u3, r3, p3, x5_3, rp3, fr3, w3⟩ := dpPre_lane dpPreL2Block (by decide) (off := 16) (pOff := 156)
    (CodeAt.sub hc 39 3 (by decide)) p2
    ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10))
    ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11)) x5_2
    hpB8 hcB8 (by decide) (by omega) (by omega)
    ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hpr 2 (by decide)))) (Or.inl rfl)
  rw [hstep 1 (by decide)] at x5_3 w3
  obtain ⟨u4, r4, p4, x5_4, rp4, fr4, w4⟩ := dpPre_lane dpPreL3Block (by decide) (off := 24) (pOff := 168)
    (CodeAt.sub hc 42 3 (by decide)) p3
    ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10)))
    ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11))) x5_3
    hpB8 hcB8 (by decide) (by omega) (by omega)
    ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hpr 3 (by decide))))) (Or.inl rfl)
  rw [hstep 2 (by decide)] at x5_4 w4
  obtain ⟨u5, r5, p5, x5_5, rp5, fr5, w5⟩ := dpPre_lane dpPreL4Block (by decide) (off := 32) (pOff := 180)
    (CodeAt.sub hc 45 3 (by decide)) p4
    ((rp4 .x10 (by decide)).trans ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10))))
    ((rp4 .x11 (by decide)).trans ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11)))) x5_4
    hpB8 hcB8 (by decide) (by omega) (by omega)
    ((fr4 _ (by simp; omega)).trans
      ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hpr 4 (by decide)))))) (Or.inl rfl)
  rw [hstep 3 (by decide)] at x5_5 w5
  obtain ⟨u6, r6, p6, x5_6, rp6, fr6, w6⟩ := dpPre_lane dpPreL5Block (by decide) (off := 40) (pOff := 192)
    (CodeAt.sub hc 48 3 (by decide)) p5
    ((rp5 .x10 (by decide)).trans ((rp4 .x10 (by decide)).trans ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10)))))
    ((rp5 .x11 (by decide)).trans ((rp4 .x11 (by decide)).trans ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11))))) x5_5
    hpB8 hcB8 (by decide) (by omega) (by omega)
    ((fr5 _ (by simp; omega)).trans
      ((fr4 _ (by simp; omega)).trans
      ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hpr 5 (by decide))))))) (Or.inl rfl)
  rw [hstep 4 (by decide)] at x5_6 w6
  obtain ⟨u7, r7, p7, x5_7, rp7, fr7, w7⟩ := dpPre_lane dpPreL6Block (by decide) (off := 48) (pOff := 204)
    (CodeAt.sub hc 51 3 (by decide)) p6
    ((rp6 .x10 (by decide)).trans ((rp5 .x10 (by decide)).trans ((rp4 .x10 (by decide)).trans ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10))))))
    ((rp6 .x11 (by decide)).trans ((rp5 .x11 (by decide)).trans ((rp4 .x11 (by decide)).trans ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11)))))) x5_6
    hpB8 hcB8 (by decide) (by omega) (by omega)
    ((fr6 _ (by simp; omega)).trans
      ((fr5 _ (by simp; omega)).trans
      ((fr4 _ (by simp; omega)).trans
      ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hpr 6 (by decide)))))))) (Or.inl rfl)
  rw [hstep 5 (by decide)] at x5_7 w7
  obtain ⟨u8, r8, p8, x5_8, rp8, fr8, w8⟩ := dpPre_lane dpPreL7Block (by decide) (off := 56) (pOff := 216)
    (CodeAt.sub hc 54 3 (by decide)) p7
    ((rp7 .x10 (by decide)).trans ((rp6 .x10 (by decide)).trans ((rp5 .x10 (by decide)).trans ((rp4 .x10 (by decide)).trans ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10)))))))
    ((rp7 .x11 (by decide)).trans ((rp6 .x11 (by decide)).trans ((rp5 .x11 (by decide)).trans ((rp4 .x11 (by decide)).trans ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11))))))) x5_7
    hpB8 hcB8 (by decide) (by omega) (by omega)
    ((fr7 _ (by simp; omega)).trans
      ((fr6 _ (by simp; omega)).trans
      ((fr5 _ (by simp; omega)).trans
      ((fr4 _ (by simp; omega)).trans
      ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hpr 7 (by decide))))))))) (Or.inl rfl)
  rw [hstep 6 (by decide)] at x5_8 w8
  have hrp8 : RegsPreserved [.x5, .x28] s u8 := fun r hr =>
    (rp8 r hr).trans ((rp7 r hr).trans ((rp6 r hr).trans ((rp5 r hr).trans
      ((rp4 r hr).trans ((rp3 r hr).trans ((rp2 r hr).trans (rp1 r hr)))))))
  have hsubT : CodeAt im (pc + 228#64) dpPreTlCode := CodeAt.sub hc 57 4 (by decide)
  let t := dpPreTlBlock.res.st.toState u8 (dpPreTlBlock.res.pc.eval u8 + ((pc + 228#64) - 0x1000#64))
  have rT : Steps im u8 4 4 t := symRun_reloc dpPreTlBlock (by decide) hsubT u8 p8 trivial
  have rpT : RegsPreserved [.x6, .x10, .x11] u8 t := SymState.regsPreserved rfl u8 _
  have hmT : ∀ a, t.getMem a = u8.getMem a := SymState.memEq_of_nil rfl u8 _
  have hu8_10 : u8.getReg .x10 = W pB := (hrp8 .x10 (by decide)).trans h10
  have hu8_11 : u8.getReg .x11 = W cB := (hrp8 .x11 (by decide)).trans h11
  have hu8_6  : u8.getReg .x6  = W (rem + 1) := (hrp8 .x6 (by decide)).trans h6
  have htpc : t.pc = if rem = 0 then pc + 244#64 else pc + 132#64 := by
    simp only [t, SymState.toState_pc, dpPreTlBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu8_6]
    rw [bv_add_neg1 (by omega) hrem, show rem + 1 - 1 = rem by omega, bv_bne_zero_iff (by omega)]
    by_cases hr0 : rem = 0
    · subst hr0; simp only [↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]
      exact bv_reloc_off pc _ _ _ rfl
    · rw [if_neg hr0, if_pos (by simp [hr0])]
      exact bv_reloc_off pc _ _ _ rfl
  refine ⟨t, Steps.of_eq ((((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans rT) rfl rfl,
    htpc,
    by simp only [t, SymState.toState_getReg, dpPreTlBlock.res, RegFile.get, E.eval, BinOp.eval, hu8_10]; rw [bv_ofNat_add]; congr 1,
    by simp only [t, SymState.toState_getReg, dpPreTlBlock.res, RegFile.get, E.eval, BinOp.eval, hu8_11]; rw [bv_ofNat_add]; congr 1,
    by simp only [t, SymState.toState_getReg, dpPreTlBlock.res, RegFile.get, E.eval, BinOp.eval, hu8_6]; exact bv_add_neg1 (by omega) hrem,
    (rpT .x5 (by decide)).trans x5_8,
    fun r hr => (rpT r (by simp at hr ⊢; tauto)).trans (hrp8 r (by simp at hr ⊢; tauto)),
    ?_, ?_⟩
  · intro a ha
    have hout := ha (cB, cur + 8 * (idx + 8)) (List.mem_cons_self ..)
    exact (hmT a).trans ((fr8 a (by simp; omega)).trans ((fr7 a (by simp; omega)).trans
      ((fr6 a (by simp; omega)).trans ((fr5 a (by simp; omega)).trans
      ((fr4 a (by simp; omega)).trans ((fr3 a (by simp; omega)).trans
      ((fr2 a (by simp; omega)).trans (fr1 a (by simp; omega)))))))))
  · intro j hj
    rw [hmT, show cur + 8 * (idx + j) = cB + 8 * j by omega]
    interval_cases j
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega),
          fr4 _ (by simp; omega),
          fr3 _ (by simp; omega),
          fr2 _ (by simp; omega)]; exact w1
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega),
          fr4 _ (by simp; omega),
          fr3 _ (by simp; omega)]; exact w2
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega),
          fr4 _ (by simp; omega)]; exact w3
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega)]; exact w4
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega)]; exact w5
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega)]; exact w6
    · rw [fr8 _ (by simp; omega)]; exact w7
    · exact w8

private theorem dp8x_lane {im : Image} {pc : Word} {code : List (BitVec 32)} {r : Result}
    (hb : symRun {} code 0x1000#64 5 = some r) (hindep : allPcIndep code = true)
    {s : MachineState} {pBase lBase cBase off pOff : Nat}
    {acc pVal lVal : Word}
    (hsub : CodeAt im (pc + W pOff) code) (hpc : s.pc = pc + W pOff)
    (h10 : s.getReg .x10 = W pBase) (h7 : s.getReg .x7 = W lBase)
    (h11 : s.getReg .x11 = W cBase) (h5 : s.getReg .x5 = acc)
    (hp8 : pBase % 8 = 0) (hl8 : lBase % 8 = 0) (hc8 : cBase % 8 = 0) (ho8 : off % 8 = 0)
    (hpb : pBase + off + 8 ≤ MEMORY_BYTES) (hlb : lBase + off + 8 ≤ MEMORY_BYTES)
    (hcb : cBase + off + 8 ≤ MEMORY_BYTES)
    (hmp : s.getMem (W (pBase + off)) = pVal) (hml : s.getMem (W (lBase + off)) = lVal)
    (hres : r = ⟨⟨(((RegFile.init.set .x28 (.ld (.bin .add (.reg .x10) (.c (W off))))).set .x5
            (.bin .add (.reg .x5) (.ld (.bin .add (.reg .x10) (.c (W off)))))).set .x28
            (.ld (.bin .add (.reg .x7) (.c (W off))))).set .x5
            (.bin .sub (.bin .add (.reg .x5) (.ld (.bin .add (.reg .x10) (.c (W off)))))
              (.ld (.bin .add (.reg .x7) (.c (W off))))),
        [(⟨some (.reg .x11), W off⟩,
          .bin .sub (.bin .add (.reg .x5) (.ld (.bin .add (.reg .x10) (.c (W off)))))
            (.ld (.bin .add (.reg .x7) (.c (W off)))))],
        [.valid ⟨some (.reg .x11), W off⟩ 8, .valid ⟨some (.reg .x7), W off⟩ 8,
         .valid ⟨some (.reg .x10), W off⟩ 8]⟩,
        .c (0x1000#64 + 20#64), .fuel, 5, 5⟩ ∨
      (off = 0 ∧ r = ⟨⟨(((RegFile.init.set .x28 (.ld (.reg .x10))).set .x5
            (.bin .add (.reg .x5) (.ld (.reg .x10)))).set .x28
            (.ld (.reg .x7))).set .x5
            (.bin .sub (.bin .add (.reg .x5) (.ld (.reg .x10))) (.ld (.reg .x7))),
        [(⟨some (.reg .x11), 0#64⟩,
          .bin .sub (.bin .add (.reg .x5) (.ld (.reg .x10))) (.ld (.reg .x7)))],
        [.valid ⟨some (.reg .x11), 0#64⟩ 8, .valid ⟨some (.reg .x7), 0#64⟩ 8,
         .valid ⟨some (.reg .x10), 0#64⟩ 8]⟩,
        .c (0x1000#64 + 20#64), .fuel, 5, 5⟩)) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc + W (pOff + 20) ∧
      t.getReg .x5 = acc + pVal - lVal ∧
      RegsPreserved [.x5, .x28] s t ∧
      MemEqOutside [(cBase + off, cBase + off + 8)] s t ∧
      t.getMem (W (cBase + off)) = acc + pVal - lVal := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  rcases hres with rfl | ⟨rfl, rfl⟩
  · let st0 : SymState := ⟨(((RegFile.init.set .x28 (.ld (.bin .add (.reg .x10) (.c (W off))))).set .x5
            (.bin .add (.reg .x5) (.ld (.bin .add (.reg .x10) (.c (W off)))))).set .x28
            (.ld (.bin .add (.reg .x7) (.c (W off))))).set .x5
            (.bin .sub (.bin .add (.reg .x5) (.ld (.bin .add (.reg .x10) (.c (W off)))))
              (.ld (.bin .add (.reg .x7) (.c (W off))))),
        [(⟨some (.reg .x11), W off⟩,
          .bin .sub (.bin .add (.reg .x5) (.ld (.bin .add (.reg .x10) (.c (W off)))))
            (.ld (.bin .add (.reg .x7) (.c (W off)))))],
        [.valid ⟨some (.reg .x11), W off⟩ 8, .valid ⟨some (.reg .x7), W off⟩ 8,
         .valid ⟨some (.reg .x10), W off⟩ 8]⟩
    let t := st0.toState s (E.eval s (.c (0x1000#64 + 20#64)) + ((pc + W pOff) - 0x1000#64))
    have hrun : Steps im s 5 5 t := symRun_reloc hb hindep hsub s hpc (by
      simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, h7, h11, bv_ofNat_add]
      exact ⟨accessValid_8 _ (by omega) (by omega), accessValid_8 _ (by omega) (by omega),
        accessValid_8 _ (by omega) (by omega)⟩)
    refine ⟨t, hrun, ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_⟩
    · simp only [t, SymState.toState_pc, E.eval]
      rw [show W (pOff + 20) = W pOff + 20#64 from (bv_ofNat_add pOff 20).symm]; bv_omega
    · simp only [t, st0, SymState.toState_getReg, RegFile.get, RegFile.set, E.eval, BinOp.eval,
        h5, h10, h7, bv_ofNat_add, hmp, hml]
    · refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
      have hout := ha (cBase + off, cBase + off + 8) (List.mem_cons_self ..)
      simp only [st0, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; rintro rfl
      simp only [Addr.eval, E.eval, h11, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega : cBase + off < 2 ^ 64)] at hout
      omega
    · simp only [t, st0, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
        h5, h10, h7, h11, bv_ofNat_add, hmp, hml, ↓reduceIte]
  · let st0 : SymState := ⟨(((RegFile.init.set .x28 (.ld (.reg .x10))).set .x5
            (.bin .add (.reg .x5) (.ld (.reg .x10)))).set .x28
            (.ld (.reg .x7))).set .x5
            (.bin .sub (.bin .add (.reg .x5) (.ld (.reg .x10))) (.ld (.reg .x7))),
        [(⟨some (.reg .x11), 0#64⟩,
          .bin .sub (.bin .add (.reg .x5) (.ld (.reg .x10))) (.ld (.reg .x7)))],
        [.valid ⟨some (.reg .x11), 0#64⟩ 8, .valid ⟨some (.reg .x7), 0#64⟩ 8,
         .valid ⟨some (.reg .x10), 0#64⟩ 8]⟩
    let t := st0.toState s (E.eval s (.c (0x1000#64 + 20#64)) + ((pc + W pOff) - 0x1000#64))
    have hrun : Steps im s 5 5 t := symRun_reloc hb hindep hsub s hpc (by
      simp only [Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, h7, h11, BitVec.add_zero]
      exact ⟨accessValid_8 _ (by omega) (by omega), accessValid_8 _ (by omega) (by omega),
        accessValid_8 _ (by omega) (by omega)⟩)
    refine ⟨t, hrun, ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_⟩
    · simp only [t, SymState.toState_pc, E.eval]
      rw [show W (pOff + 20) = W pOff + 20#64 from (bv_ofNat_add pOff 20).symm]; bv_omega
    · simp only [t, st0, SymState.toState_getReg, RegFile.get, RegFile.set, E.eval, BinOp.eval,
        h5, h10, h7, Nat.add_zero] at hmp hml ⊢; rw [hmp, hml]
    · refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
      have hout := ha (cBase + 0, cBase + 0 + 8) (List.mem_cons_self ..)
      simp only [st0, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; rintro rfl
      simp only [Addr.eval, E.eval, h11, BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega : cBase < 2 ^ 64)] at hout
      omega
    · simp only [t, st0, SymState.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
        h5, h10, h7, h11, BitVec.add_zero, Nat.add_zero, ↓reduceIte] at hmp hml ⊢; rw [hmp, hml]

private theorem dp8x_step {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {prev cur w p k idx rem : Nat}
    (_hw : 1 < w) (hw_ge : 40 ≤ widthAt w p k) (hw_le : widthAt w p k ≤ 64)
    (hpc : s.pc = pc + 252#64)
    (h10 : s.getReg .x10 = W (prev + 8 * idx))
    (h7  : s.getReg .x7  = W (prev + 8 * idx - 8 * widthAt w p k))
    (h11 : s.getReg .x11 = W (cur + 8 * idx))
    (h13 : s.getReg .x13 = W (rem + 1))
    (h5  : s.getReg .x5  = W (count w p (k + 1) (idx - 1)))
    (hidx : 40 ≤ idx) (hrem : rem + 1 < 2 ^ 64)
    (hp_lo : 512 ≤ prev) (hp8 : prev % 8 = 0) (hc8 : cur % 8 = 0)
    (hpb : prev + 8 * (idx + 8) ≤ MEMORY_BYTES) (hcb : cur + 8 * (idx + 8) ≤ MEMORY_BYTES)
    (hdisj : cur + 8 * (idx + 8) ≤ prev - 512 ∨ prev + 8 * (idx + 8) ≤ cur + 8 * idx)
    (hprev : ∀ j < 8, s.getMem (W (prev + 8 * (idx + j))) = W (count w p k (idx + j)))
    (hlag  : ∀ j < 8, s.getMem (W (prev + 8 * idx - 8 * widthAt w p k + 8 * j)) =
      W (if widthAt w p k ≤ idx + j then count w p k (idx + j - widthAt w p k) else 0)) :
    ∃ t, Steps im s 45 45 t ∧
      t.pc = (if rem = 0 then pc + 432#64 else pc + 252#64) ∧
      t.getReg .x10 = W (prev + 8 * (idx + 8)) ∧
      t.getReg .x7  = W (prev + 8 * (idx + 8) - 8 * widthAt w p k) ∧
      t.getReg .x11 = W (cur + 8 * (idx + 8)) ∧
      t.getReg .x13 = W rem ∧
      t.getReg .x5  = W (count w p (k + 1) (idx + 7)) ∧
      RegsPreserved [.x5, .x7, .x10, .x11, .x13, .x28] s t ∧
      MemEqOutside [(cur + 8 * idx, cur + 8 * (idx + 8))] s t ∧
      (∀ j < 8, t.getMem (W (cur + 8 * (idx + j))) = W (count w p (k + 1) (idx + j))) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  set pB := prev + 8 * idx
  set lB := prev + 8 * idx - 8 * widthAt w p k
  set cB := cur + 8 * idx
  have hpB8 : pB % 8 = 0 := by omega
  have hlB8 : lB % 8 = 0 := by omega
  have hcB8 : cB % 8 = 0 := by omega
  have hpr : ∀ j < 8, s.getMem (W (pB + 8 * j)) = W (count w p k (idx + j)) := by
    intro j hj; rw [show pB + 8 * j = prev + 8 * (idx + j) by omega]; exact hprev j hj
  have hstep0 : W (count w p (k + 1) (idx - 1)) + W (count w p k idx) -
      W (if widthAt w p k ≤ idx then count w p k (idx - widthAt w p k) else 0) =
      W (count w p (k + 1) idx) := by
    have := count_add_bv (w := w) (p := p) (k := k) (s := idx - 1)
    rw [show idx - 1 + 1 = idx by omega] at this; exact this.symm
  have hstep (j : Nat) (hj : j < 7) :
      W (count w p (k + 1) (idx + j)) + W (count w p k (idx + (j + 1))) -
      W (if widthAt w p k ≤ idx + (j + 1) then count w p k (idx + (j + 1) - widthAt w p k) else 0) =
      W (count w p (k + 1) (idx + (j + 1))) :=
    (count_add_bv (w := w) (p := p) (k := k) (s := idx + j)).symm
  obtain ⟨u1, r1, p1, x5_1, rp1, fr1, w1⟩ := dp8x_lane dp8xL0Block (by decide) (off := 0) (pOff := 252)
    (CodeAt.sub hc 63 5 (by decide)) hpc h10 h7 h11 h5 hpB8 hlB8 hcB8 (by decide)
    (by omega) (by omega) (by omega) (by simpa using hpr 0 (by decide)) (by simpa using hlag 0 (by decide))
    (Or.inr ⟨rfl, rfl⟩)
  rw [hstep0] at x5_1 w1
  obtain ⟨u2, r2, p2, x5_2, rp2, fr2, w2⟩ := dp8x_lane dp8xL1Block (by decide) (off := 8) (pOff := 272)
    (CodeAt.sub hc 68 5 (by decide)) p1 ((rp1 .x10 (by decide)).trans h10) ((rp1 .x7 (by decide)).trans h7)
    ((rp1 .x11 (by decide)).trans h11) x5_1 hpB8 hlB8 hcB8 (by decide) (by omega) (by omega) (by omega)
    ((fr1 _ (by simp; omega)).trans (hpr 1 (by decide)))
    ((fr1 _ (by simp; omega)).trans (hlag 1 (by decide))) (Or.inl rfl)
  have hstep01 : W (count w p (k + 1) idx) + W (count w p k (idx + 1)) -
      W (if widthAt w p k ≤ idx + 1 then count w p k (idx + 1 - widthAt w p k) else 0) =
      W (count w p (k + 1) (idx + 1)) := by
    simpa using hstep 0 (by decide)
  rw [hstep01] at x5_2 w2
  obtain ⟨u3, r3, p3, x5_3, rp3, fr3, w3⟩ := dp8x_lane dp8xL2Block (by decide) (off := 16) (pOff := 292)
    (CodeAt.sub hc 73 5 (by decide)) p2
    ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10))
    ((rp2 .x7 (by decide)).trans ((rp1 .x7 (by decide)).trans h7))
    ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11)) x5_2
    hpB8 hlB8 hcB8 (by decide) (by omega) (by omega) (by omega)
    ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hpr 2 (by decide))))
    ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hlag 2 (by decide)))) (Or.inl rfl)
  rw [hstep 1 (by decide)] at x5_3 w3
  obtain ⟨u4, r4, p4, x5_4, rp4, fr4, w4⟩ := dp8x_lane dp8xL3Block (by decide) (off := 24) (pOff := 312)
    (CodeAt.sub hc 78 5 (by decide)) p3
    ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10)))
    ((rp3 .x7 (by decide)).trans ((rp2 .x7 (by decide)).trans ((rp1 .x7 (by decide)).trans h7)))
    ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11))) x5_3
    hpB8 hlB8 hcB8 (by decide) (by omega) (by omega) (by omega)
    ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hpr 3 (by decide)))))
    ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hlag 3 (by decide))))) (Or.inl rfl)
  rw [hstep 2 (by decide)] at x5_4 w4
  obtain ⟨u5, r5, p5, x5_5, rp5, fr5, w5⟩ := dp8x_lane dp8xL4Block (by decide) (off := 32) (pOff := 332)
    (CodeAt.sub hc 83 5 (by decide)) p4
    ((rp4 .x10 (by decide)).trans ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10))))
    ((rp4 .x7 (by decide)).trans ((rp3 .x7 (by decide)).trans ((rp2 .x7 (by decide)).trans ((rp1 .x7 (by decide)).trans h7))))
    ((rp4 .x11 (by decide)).trans ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11)))) x5_4
    hpB8 hlB8 hcB8 (by decide) (by omega) (by omega) (by omega)
    ((fr4 _ (by simp; omega)).trans
      ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hpr 4 (by decide))))))
    ((fr4 _ (by simp; omega)).trans
      ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hlag 4 (by decide)))))) (Or.inl rfl)
  rw [hstep 3 (by decide)] at x5_5 w5
  obtain ⟨u6, r6, p6, x5_6, rp6, fr6, w6⟩ := dp8x_lane dp8xL5Block (by decide) (off := 40) (pOff := 352)
    (CodeAt.sub hc 88 5 (by decide)) p5
    ((rp5 .x10 (by decide)).trans ((rp4 .x10 (by decide)).trans ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10)))))
    ((rp5 .x7 (by decide)).trans ((rp4 .x7 (by decide)).trans ((rp3 .x7 (by decide)).trans ((rp2 .x7 (by decide)).trans ((rp1 .x7 (by decide)).trans h7)))))
    ((rp5 .x11 (by decide)).trans ((rp4 .x11 (by decide)).trans ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11))))) x5_5
    hpB8 hlB8 hcB8 (by decide) (by omega) (by omega) (by omega)
    ((fr5 _ (by simp; omega)).trans
      ((fr4 _ (by simp; omega)).trans
      ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hpr 5 (by decide)))))))
    ((fr5 _ (by simp; omega)).trans
      ((fr4 _ (by simp; omega)).trans
      ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hlag 5 (by decide))))))) (Or.inl rfl)
  rw [hstep 4 (by decide)] at x5_6 w6
  obtain ⟨u7, r7, p7, x5_7, rp7, fr7, w7⟩ := dp8x_lane dp8xL6Block (by decide) (off := 48) (pOff := 372)
    (CodeAt.sub hc 93 5 (by decide)) p6
    ((rp6 .x10 (by decide)).trans ((rp5 .x10 (by decide)).trans ((rp4 .x10 (by decide)).trans ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10))))))
    ((rp6 .x7 (by decide)).trans ((rp5 .x7 (by decide)).trans ((rp4 .x7 (by decide)).trans ((rp3 .x7 (by decide)).trans ((rp2 .x7 (by decide)).trans ((rp1 .x7 (by decide)).trans h7))))))
    ((rp6 .x11 (by decide)).trans ((rp5 .x11 (by decide)).trans ((rp4 .x11 (by decide)).trans ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11)))))) x5_6
    hpB8 hlB8 hcB8 (by decide) (by omega) (by omega) (by omega)
    ((fr6 _ (by simp; omega)).trans
      ((fr5 _ (by simp; omega)).trans
      ((fr4 _ (by simp; omega)).trans
      ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hpr 6 (by decide))))))))
    ((fr6 _ (by simp; omega)).trans
      ((fr5 _ (by simp; omega)).trans
      ((fr4 _ (by simp; omega)).trans
      ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hlag 6 (by decide)))))))) (Or.inl rfl)
  rw [hstep 5 (by decide)] at x5_7 w7
  obtain ⟨u8, r8, p8, x5_8, rp8, fr8, w8⟩ := dp8x_lane dp8xL7Block (by decide) (off := 56) (pOff := 392)
    (CodeAt.sub hc 98 5 (by decide)) p7
    ((rp7 .x10 (by decide)).trans ((rp6 .x10 (by decide)).trans ((rp5 .x10 (by decide)).trans ((rp4 .x10 (by decide)).trans ((rp3 .x10 (by decide)).trans ((rp2 .x10 (by decide)).trans ((rp1 .x10 (by decide)).trans h10)))))))
    ((rp7 .x7 (by decide)).trans ((rp6 .x7 (by decide)).trans ((rp5 .x7 (by decide)).trans ((rp4 .x7 (by decide)).trans ((rp3 .x7 (by decide)).trans ((rp2 .x7 (by decide)).trans ((rp1 .x7 (by decide)).trans h7)))))))
    ((rp7 .x11 (by decide)).trans ((rp6 .x11 (by decide)).trans ((rp5 .x11 (by decide)).trans ((rp4 .x11 (by decide)).trans ((rp3 .x11 (by decide)).trans ((rp2 .x11 (by decide)).trans ((rp1 .x11 (by decide)).trans h11))))))) x5_7
    hpB8 hlB8 hcB8 (by decide) (by omega) (by omega) (by omega)
    ((fr7 _ (by simp; omega)).trans
      ((fr6 _ (by simp; omega)).trans
      ((fr5 _ (by simp; omega)).trans
      ((fr4 _ (by simp; omega)).trans
      ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hpr 7 (by decide)))))))))
    ((fr7 _ (by simp; omega)).trans
      ((fr6 _ (by simp; omega)).trans
      ((fr5 _ (by simp; omega)).trans
      ((fr4 _ (by simp; omega)).trans
      ((fr3 _ (by simp; omega)).trans
      ((fr2 _ (by simp; omega)).trans
      ((fr1 _ (by simp; omega)).trans (hlag 7 (by decide))))))))) (Or.inl rfl)
  rw [hstep 6 (by decide)] at x5_8 w8
  have hrp8 : RegsPreserved [.x5, .x28] s u8 := fun r hr =>
    (rp8 r hr).trans ((rp7 r hr).trans ((rp6 r hr).trans ((rp5 r hr).trans
      ((rp4 r hr).trans ((rp3 r hr).trans ((rp2 r hr).trans (rp1 r hr)))))))
  have hsubT : CodeAt im (pc + 412#64) dp8xTlCode := CodeAt.sub hc 103 5 (by decide)
  let t := dp8xTlBlock.res.st.toState u8 (dp8xTlBlock.res.pc.eval u8 + ((pc + 412#64) - 0x1000#64))
  have rT : Steps im u8 5 5 t := symRun_reloc dp8xTlBlock (by decide) hsubT u8 p8 trivial
  have rpT : RegsPreserved [.x7, .x10, .x11, .x13] u8 t := SymState.regsPreserved rfl u8 _
  have hmT : ∀ a, t.getMem a = u8.getMem a := SymState.memEq_of_nil rfl u8 _
  have hu8_10 : u8.getReg .x10 = W pB := (hrp8 .x10 (by decide)).trans h10
  have hu8_7  : u8.getReg .x7  = W lB := (hrp8 .x7 (by decide)).trans h7
  have hu8_11 : u8.getReg .x11 = W cB := (hrp8 .x11 (by decide)).trans h11
  have hu8_13 : u8.getReg .x13 = W (rem + 1) := (hrp8 .x13 (by decide)).trans h13
  have htpc : t.pc = if rem = 0 then pc + 432#64 else pc + 252#64 := by
    simp only [t, SymState.toState_pc, dp8xTlBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu8_13]
    rw [bv_add_neg1 (by omega) hrem, show rem + 1 - 1 = rem by omega, bv_bne_zero_iff (by omega)]
    by_cases hr0 : rem = 0
    · subst hr0; simp only [↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]
      exact bv_reloc_off pc _ _ _ rfl
    · rw [if_neg hr0, if_pos (by simp [hr0])]
      exact bv_reloc_off pc _ _ _ rfl
  refine ⟨t, Steps.of_eq ((((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans rT) rfl rfl,
    htpc,
    by simp only [t, SymState.toState_getReg, dp8xTlBlock.res, RegFile.get, E.eval, BinOp.eval, hu8_10]; rw [bv_ofNat_add]; congr 1,
    by simp only [t, SymState.toState_getReg, dp8xTlBlock.res, RegFile.get, E.eval, BinOp.eval, hu8_7]; rw [bv_ofNat_add]; congr 1; omega,
    by simp only [t, SymState.toState_getReg, dp8xTlBlock.res, RegFile.get, E.eval, BinOp.eval, hu8_11]; rw [bv_ofNat_add]; congr 1,
    by simp only [t, SymState.toState_getReg, dp8xTlBlock.res, RegFile.get, E.eval, BinOp.eval, hu8_13]; exact bv_add_neg1 (by omega) hrem,
    (rpT .x5 (by decide)).trans x5_8,
    fun r hr => (rpT r (by simp at hr ⊢; tauto)).trans (hrp8 r (by simp at hr ⊢; tauto)),
    ?_, ?_⟩
  · intro a ha
    have hout := ha (cB, cur + 8 * (idx + 8)) (List.mem_cons_self ..)
    exact (hmT a).trans ((fr8 a (by simp; omega)).trans ((fr7 a (by simp; omega)).trans
      ((fr6 a (by simp; omega)).trans ((fr5 a (by simp; omega)).trans
      ((fr4 a (by simp; omega)).trans ((fr3 a (by simp; omega)).trans
      ((fr2 a (by simp; omega)).trans (fr1 a (by simp; omega)))))))))
  · intro j hj
    rw [hmT, show cur + 8 * (idx + j) = cB + 8 * j by omega]
    interval_cases j
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega),
          fr4 _ (by simp; omega),
          fr3 _ (by simp; omega),
          fr2 _ (by simp; omega)]; exact w1
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega),
          fr4 _ (by simp; omega),
          fr3 _ (by simp; omega)]; exact w2
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega),
          fr4 _ (by simp; omega)]; exact w3
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega),
          fr5 _ (by simp; omega)]; exact w4
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega),
          fr6 _ (by simp; omega)]; exact w5
    · rw [fr8 _ (by simp; omega),
          fr7 _ (by simp; omega)]; exact w6
    · rw [fr8 _ (by simp; omega)]; exact w7
    · exact w8

private theorem dpPre_loop {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {prev cur w p k : Nat} (hw : 1 < w) (hw_ge : 40 ≤ widthAt w p k)
    (hp8 : prev % 8 = 0) (hc8 : cur % 8 = 0)
    (hpb : prev + 320 ≤ MEMORY_BYTES) (hcb : cur + 320 ≤ MEMORY_BYTES)
    (hdisj : cur + 320 ≤ prev ∨ prev + 320 ≤ cur) :
    ∀ (m idx : Nat) (s : MachineState),
      1 ≤ m → idx + 8 * m = 40 →
      s.pc = pc + 132#64 →
      s.getReg .x10 = W (prev + 8 * idx) → s.getReg .x11 = W (cur + 8 * idx) →
      s.getReg .x6 = W m →
      s.getReg .x5 = (if idx = 0 then 0#64 else W (count w p (k + 1) (idx - 1))) →
      (∀ j < 8 * m, s.getMem (W (prev + 8 * (idx + j))) = W (count w p k (idx + j))) →
      ∃ t, Steps im s (28 * m) (28 * m) t ∧ t.pc = pc + 244#64 ∧
        t.getReg .x10 = W (prev + 320) ∧ t.getReg .x11 = W (cur + 320) ∧
        t.getReg .x5 = W (count w p (k + 1) 39) ∧
        RegsPreserved [.x5, .x6, .x10, .x11, .x28] s t ∧
        MemEqOutside [(cur + 8 * idx, cur + 320)] s t ∧
        (∀ j < 8 * m, t.getMem (W (cur + 8 * (idx + j))) = W (count w p (k + 1) (idx + j))) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro idx s _ hsum hpc h10 h11 h6 h5 hprev
    obtain ⟨u, hru, hupc, hu10, hu11, hu6, hu5, hupres, hufr, huwr⟩ :=
      dpPre_step hc hw hw_ge hpc h10 h11 h6 h5 (by omega) (by omega) hp8 hc8
        (by omega) (by omega) (by omega) (fun j hj => hprev j (by omega))
    by_cases hr : r = 0
    · subst hr
      rw [if_pos rfl] at hupc
      have hidx32 : idx = 32 := by omega
      refine ⟨u, hru, hupc, by rw [hu10]; congr 1; omega, by rw [hu11]; congr 1; omega,
        by rw [hu5, hidx32], hupres,
        by simpa [show cur + 8 * (idx + 8) = cur + 320 by omega] using hufr, huwr⟩
    · rw [if_neg hr] at hupc
      have hprev' : ∀ j < 8 * r, u.getMem (W (prev + 8 * (idx + 8 + j))) = W (count w p k (idx + 8 + j)) := by
        intro j hj
        have hf : u.getMem (W (prev + 8 * (idx + 8 + j))) = s.getMem (W (prev + 8 * (idx + 8 + j))) := by
          apply hufr; simp; omega
        rw [hf, show idx + 8 + j = idx + (8 + j) by omega]
        exact hprev (8 + j) (by omega)
      obtain ⟨t, hrt, htpc, ht10, ht11, ht5, htpres, htfr, htwr⟩ :=
        ih (idx + 8) u (by omega) (by omega) hupc hu10 hu11 hu6
          (by rw [if_neg (by omega), show idx + 8 - 1 = idx + 7 by omega]; exact hu5) hprev'
      refine ⟨t, Steps.of_eq (hru.trans hrt) (by omega) (by omega), htpc, ht10, ht11, ht5,
        hupres.trans htpres (fun _ h => h) (fun _ h => h), ?_, ?_⟩
      · intro a ha
        have hout := ha (cur + 8 * idx, cur + 320) (List.mem_cons_self ..)
        exact (htfr a (by simp; omega)).trans (hufr a (by simp; omega))
      · intro j hj
        by_cases hj8 : j < 8
        · have hf : t.getMem (W (cur + 8 * (idx + j))) = u.getMem (W (cur + 8 * (idx + j))) := by
            apply htfr; simp; omega
          exact hf.trans (huwr j hj8)
        · have h1 := htwr (j - 8) (by omega)
          rwa [show idx + 8 + (j - 8) = idx + j by omega] at h1

private theorem dp8x_loop {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {prev cur w p k b8 : Nat} (hw : 1 < w) (hw_ge : 40 ≤ widthAt w p k) (hw_le : widthAt w p k ≤ 64)
    (hp_lo : 512 ≤ prev) (hp8 : prev % 8 = 0) (hc8 : cur % 8 = 0)
    (hpb : prev + 64 * b8 ≤ MEMORY_BYTES) (hcb : cur + 64 * b8 ≤ MEMORY_BYTES)
    (hdisj : cur + 64 * b8 ≤ prev - 512 ∨ prev + 64 * b8 ≤ cur) :
    ∀ (m idx : Nat) (s : MachineState),
      1 ≤ m → 40 ≤ idx → idx + 8 * m = 8 * b8 →
      s.pc = pc + 252#64 →
      s.getReg .x10 = W (prev + 8 * idx) →
      s.getReg .x7  = W (prev + 8 * idx - 8 * widthAt w p k) →
      s.getReg .x11 = W (cur + 8 * idx) →
      s.getReg .x13 = W m →
      s.getReg .x5  = W (count w p (k + 1) (idx - 1)) →
      (∀ i < 64, s.getMem (W (prev - 8 * (i + 1))) = 0#64) →
      (∀ i < 8 * b8, s.getMem (W (prev + 8 * i)) = W (count w p k i)) →
      ∃ t, Steps im s (45 * m) (45 * m) t ∧ t.pc = pc + 432#64 ∧
        RegsPreserved [.x5, .x7, .x10, .x11, .x13, .x28] s t ∧
        MemEqOutside [(cur + 8 * idx, cur + 64 * b8)] s t ∧
        (∀ j < 8 * m, t.getMem (W (cur + 8 * (idx + j))) = W (count w p (k + 1) (idx + j))) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro idx s _ h40 hsum hpc h10 h7 h11 h13 h5 hguard hprev
    have hlag : ∀ j < 8, s.getMem (W (prev + 8 * idx - 8 * widthAt w p k + 8 * j)) =
        W (if widthAt w p k ≤ idx + j then count w p k (idx + j - widthAt w p k) else 0) := by
      intro j hj
      by_cases hle : widthAt w p k ≤ idx + j
      · rw [if_pos hle, show prev + 8 * idx - 8 * widthAt w p k + 8 * j =
            prev + 8 * (idx + j - widthAt w p k) by omega]
        exact hprev _ (by omega)
      · rw [if_neg hle, show prev + 8 * idx - 8 * widthAt w p k + 8 * j =
            prev - 8 * (widthAt w p k - (idx + j) - 1 + 1) by omega]
        exact hguard _ (by omega)
    obtain ⟨u, hru, hupc, hu10, hu7, hu11, hu13, hu5, hupres, hufr, huwr⟩ :=
      dp8x_step hc hw hw_ge hw_le hpc h10 h7 h11 h13 h5 h40 (by omega) hp_lo hp8 hc8
        (by omega) (by omega) (by omega) (fun j hj => hprev (idx + j) (by omega)) hlag
    by_cases hr : r = 0
    · subst hr
      rw [if_pos rfl] at hupc
      exact ⟨u, hru, hupc, hupres,
        by simpa [show cur + 8 * (idx + 8) = cur + 64 * b8 by omega] using hufr, huwr⟩
    · rw [if_neg hr] at hupc
      have hguard' : ∀ i < 64, u.getMem (W (prev - 8 * (i + 1))) = 0#64 := by
        intro i hi
        have hf : u.getMem (W (prev - 8 * (i + 1))) = s.getMem (W (prev - 8 * (i + 1))) := by
          apply hufr; simp; omega
        exact hf.trans (hguard i hi)
      have hprev' : ∀ i < 8 * b8, u.getMem (W (prev + 8 * i)) = W (count w p k i) := by
        intro i hi
        have hf : u.getMem (W (prev + 8 * i)) = s.getMem (W (prev + 8 * i)) := by
          apply hufr; simp; omega
        exact hf.trans (hprev i hi)
      obtain ⟨t, hrt, htpc, htpres, htfr, htwr⟩ :=
        ih (idx + 8) u (by omega) (by omega) (by omega) hupc hu10 hu7 hu11 hu13
          (by rw [show idx + 8 - 1 = idx + 7 by omega]; exact hu5) hguard' hprev'
      refine ⟨t, Steps.of_eq (hru.trans hrt) (by omega) (by omega), htpc,
        hupres.trans htpres (fun _ h => h) (fun _ h => h), ?_, ?_⟩
      · intro a ha
        have hout := ha (cur + 8 * idx, cur + 64 * b8) (List.mem_cons_self ..)
        exact (htfr a (by simp; omega)).trans (hufr a (by simp; omega))
      · intro j hj
        by_cases hj8 : j < 8
        · have hf : t.getMem (W (cur + 8 * (idx + j))) = u.getMem (W (cur + 8 * (idx + j))) := by
            apply htfr; simp; omega
          exact hf.trans (huwr j hj8)
        · have h1 := htwr (j - 8) (by omega)
          rwa [show idx + 8 + (j - 8) = idx + j by omega] at h1

/-- Position-independent 8x-unrolled sliding-window DP step (`DP_STEP` at `pc + 124`). -/
theorem dpStep_run {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {prev cur w p k b8 : Nat}
    (hw : 1 < w) (hw_ge : 40 ≤ widthAt w p k) (hw_le : widthAt w p k ≤ 64)
    (hb8 : 6 ≤ b8)
    (hpc : s.pc = pc + 124#64)
    (h10 : s.getReg .x10 = W prev) (h11 : s.getReg .x11 = W cur)
    (h12 : s.getReg .x12 = W (8 * widthAt w p k)) (h13 : s.getReg .x13 = W b8)
    (hp_lo : 512 ≤ prev) (hp8 : prev % 8 = 0) (hc8 : cur % 8 = 0)
    (hpb : prev + 64 * b8 ≤ MEMORY_BYTES) (hcb : cur + 64 * b8 ≤ MEMORY_BYTES)
    (hdisj : cur + 64 * b8 ≤ prev - 512 ∨ prev + 64 * b8 ≤ cur)
    (hguard : ∀ i < 64, s.getMem (W (prev - 8 * (i + 1))) = 0#64)
    (hprev : ∀ i < 8 * b8, s.getMem (W (prev + 8 * i)) = W (count w p k i)) :
    ∃ t, Steps im s (dpStepCycles b8) (dpStepCycles b8) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x13, .x28] s t ∧
      MemEqOutside [(cur, cur + 64 * b8)] s t ∧
      (∀ i < 8 * b8, t.getMem (W (cur + 8 * i)) = W (count w p (k + 1) i)) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  -- 1. Init (addi x5, 0, 0; addi x6, 0, 5)
  have hcI : CodeAt im (pc + 124#64) dpInitCode := CodeAt.sub hc 31 2 (by decide)
  let u1 := dpInitBlock.res.st.toState s (dpInitBlock.res.pc.eval s + ((pc + 124#64) - 0x1000#64))
  have hrI : Steps im s 2 2 u1 := symRun_reloc dpInitBlock (by decide) hcI s hpc trivial
  have hu1_pres : RegsPreserved [.x5, .x6] s u1 := SymState.regsPreserved rfl s _
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_pc : u1.pc = pc + 132#64 := by
    simp only [u1, SymState.toState_pc, dpInitBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu1_x5 : u1.getReg .x5 = 0#64 := by
    simp only [u1, SymState.toState_getReg, dpInitBlock.res, RegFile.get, E.eval]
  have hu1_x6 : u1.getReg .x6 = W 5 := by
    simp only [u1, SymState.toState_getReg, dpInitBlock.res, RegFile.get, E.eval]
  -- 2. Prefix loop (5 blocks = 40 dwords)
  obtain ⟨u2, hrP, hu2_pc, hu2_x10, hu2_x11, hu2_x5, hu2_pres, hu2_fr, hu2_wr⟩ :=
    dpPre_loop hc hw hw_ge hp8 hc8 (by omega) (by omega) (by omega) 5 0 u1 (by decide) rfl
      hu1_pc (by simpa using (hu1_pres .x10 (by decide)).trans h10)
      (by simpa using (hu1_pres .x11 (by decide)).trans h11) hu1_x6 hu1_x5
      (fun j hj => (hu1_mem _).trans (by simpa using hprev j (by omega)))
  -- 3. Mid (sub x7, x10, x12; addi x13, x13, -5)
  have hcM : CodeAt im (pc + 244#64) dpMidCode := CodeAt.sub hc 61 2 (by decide)
  let u3 := dpMidBlock.res.st.toState u2 (dpMidBlock.res.pc.eval u2 + ((pc + 244#64) - 0x1000#64))
  have hrM : Steps im u2 2 2 u3 := symRun_reloc dpMidBlock (by decide) hcM u2 hu2_pc trivial
  have hu3_pres : RegsPreserved [.x7, .x13] u2 u3 := SymState.regsPreserved rfl u2 _
  have hu3_mem : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have hu3_pc : u3.pc = pc + 252#64 := by
    simp only [u3, SymState.toState_pc, dpMidBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu2_x12 : u2.getReg .x12 = W (8 * widthAt w p k) :=
    (hu2_pres .x12 (by decide)).trans ((hu1_pres .x12 (by decide)).trans h12)
  have hu2_x13 : u2.getReg .x13 = W b8 :=
    (hu2_pres .x13 (by decide)).trans ((hu1_pres .x13 (by decide)).trans h13)
  have hu3_x7 : u3.getReg .x7 = W (prev + 320 - 8 * widthAt w p k) := by
    simp only [u3, SymState.toState_getReg, dpMidBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_x10, hu2_x12]
    apply BitVec.eq_of_toNat_eq
    have hle : 8 * widthAt w p k ≤ prev + 320 := by omega
    rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    rw [show 2 ^ 64 - 8 * widthAt w p k + (prev + 320) = (prev + 320 - 8 * widthAt w p k) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hu3_x13 : u3.getReg .x13 = W (b8 - 5) := by
    simp only [u3, SymState.toState_getReg, dpMidBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_x13]
    exact bv_add_neg (by omega) (by omega) 0xfffffffffffffffb#64 (by decide)
  -- 4. Main 8x loop (b8 - 5 blocks)
  have hguard3 : ∀ i < 64, u3.getMem (W (prev - 8 * (i + 1))) = 0#64 := by
    intro i hi
    rw [hu3_mem]
    have hf : u2.getMem (W (prev - 8 * (i + 1))) = u1.getMem (W (prev - 8 * (i + 1))) := by
      apply hu2_fr; simp; omega
    exact hf.trans ((hu1_mem _).trans (hguard i hi))
  have hprev3 : ∀ i < 8 * b8, u3.getMem (W (prev + 8 * i)) = W (count w p k i) := by
    intro i hi
    rw [hu3_mem]
    have hf : u2.getMem (W (prev + 8 * i)) = u1.getMem (W (prev + 8 * i)) := by
      apply hu2_fr; simp; omega
    exact hf.trans ((hu1_mem _).trans (hprev i hi))
  obtain ⟨u4, hr8, hu4_pc, hu4_pres, hu4_fr, hu4_wr⟩ :=
    dp8x_loop hc hw hw_ge hw_le hp_lo hp8 hc8 hpb hcb hdisj (b8 - 5) 40 u3 (by omega) le_rfl (by omega)
      hu3_pc ((hu3_pres .x10 (by decide)).trans hu2_x10) hu3_x7
      ((hu3_pres .x11 (by decide)).trans hu2_x11) hu3_x13 ((hu3_pres .x5 (by decide)).trans hu2_x5)
      hguard3 hprev3
  -- 5. Return (jalr x0, x1, 0)
  have hrRet : Steps im u4 1 1 (u4.setPC (u4.getReg .x1 &&& ~~~1#64)) :=
    Steps.of_ret hc 108 rfl u4 hu4_pc
  have hpres_all : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x13, .x28] s
      (u4.setPC (u4.getReg .x1 &&& ~~~1#64)) := by
    intro r hr
    simp only [MachineState.getReg_setPC]
    exact (hu4_pres r (by simp at hr ⊢; tauto)).trans
      ((hu3_pres r (by simp at hr ⊢; tauto)).trans
        ((hu2_pres r (by simp at hr ⊢; tauto)).trans
          (hu1_pres r (by simp at hr ⊢; tauto))))
  refine ⟨u4.setPC (u4.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((((hrI.trans hrP).trans hrM).trans hr8).trans hrRet)
      (by unfold dpStepCycles; omega) (by unfold dpStepCycles; omega),
    by change u4.getReg .x1 &&& ~~~1#64 = _; rw [show u4.getReg .x1 = s.getReg .x1 from hpres_all .x1 (by decide)],
    hpres_all, ?_, ?_⟩
  · intro a ha
    have hout := ha (cur, cur + 64 * b8) (List.mem_cons_self ..)
    simp only [MachineState.getMem_setPC]
    exact (hu4_fr a (by simp; omega)).trans ((hu3_mem a).trans ((hu2_fr a (by simp; omega)).trans (hu1_mem a)))
  · intro i hi
    simp only [MachineState.getMem_setPC]
    by_cases h40 : i < 40
    · have hf : u4.getMem (W (cur + 8 * i)) = u3.getMem (W (cur + 8 * i)) := by
        apply hu4_fr; simp; omega
      rw [hf, hu3_mem]
      simpa using hu2_wr i h40
    · have h1 := hu4_wr (i - 40) (by omega)
      rwa [show 40 + (i - 40) = i by omega] at h1

/-! ### 5. Byte/Word helpers and row-byte identities -/

abbrev bufAddr (b : Nat) : Nat := 0xfe0800 + 4096 * b
abbrev dpFrame : List (Nat × Nat) := [(0xfe0600, 0xfe9600), (0xfea4e0, 0xff2568), (0xff4a40, 0xffcf90)]

theorem dataAt_of_words {s : MachineState} {base : Nat} {ns : List Nat}
    (h : ∀ i < ns.length, s.getMem (W (base + 8 * i)) = W (ns.getD i 0)) :
    DataAt (wordsLE ns) base s := by
  intro i hi
  rw [wordsLE_length] at hi
  have hi' : i < ns.length := by omega
  have htake : ∀ (xs : List Nat) (i : Nat), i < xs.length →
      ((wordsLE xs).drop (8 * i)).take 8 = bytesLE (xs.getD i 0) 8 := by
    intro xs; induction xs with
    | nil => intro _ hi'; simp at hi'
    | cons x xs ih =>
      intro i hi'
      cases i with
      | zero => simp [wordsLE, bytesLE]
      | succ j =>
        simp only [List.length_cons] at hi'
        have hl : (bytesLE x 8).length = 8 := by simp [bytesLE]
        have he : wordsLE (x :: xs) = bytesLE x 8 ++ wordsLE xs := by simp [wordsLE]
        rw [he, show 8 * (j + 1) = (bytesLE x 8).length + 8 * j by rw [hl]; omega,
          ← List.drop_drop, List.drop_left, List.getD_cons_succ]
        exact ih j (by omega)
  rw [htake ns i hi', WDp.read_word]
  exact h i hi'

def rowWords (w p k n : Nat) : List Nat := (List.range n).map (count w p k)
def rowBytes (w p k n : Nat) : List Byte := wordsLE (rowWords w p k n)

theorem rowBytes_length (w p k n : Nat) : (rowBytes w p k n).length = 8 * n := by
  rw [rowBytes, wordsLE_length, rowWords, List.length_map, List.length_range, Nat.mul_comm]

theorem rowBytes_eq_take {w p k n : Nat} (hw : 1 < w) (hn : n ≤ 444) :
    rowBytes w p k n = wordsLE (((dpRows (WDp.widths w p k)).getLastD []).take n) := by
  unfold rowBytes rowWords
  congr 1
  have hrow := WDp.last_row hw p k
  have hlen : ((dpRows (WDp.widths w p k)).getLastD []).length = 444 := hrow.1
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_take, hlen, Nat.min_eq_left hn]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    have hi : i < n := by simpa using h1
    exact (hrow.2 i (by omega)).symm

theorem widths_eq_paired (p k : Nat) : PairedDisk.widths 54 p k = WDp.widths 54 p k := rfl

theorem chunk_eq_rowBytes {p k n : Nat} (hn : n ≤ 444) :
    PairedDisk.chunk (p, k, n) = rowBytes 54 p k n := by
  unfold PairedDisk.chunk PairedDisk.cells rowBytes rowWords
  congr 1
  have hrow := WDp.last_row (w := 54) (by decide) p k
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, widths_eq_paired]
    have hi : i < n := by simpa using h1
    rw [if_pos (by omega : i < 444), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hrow.1]; omega), Option.getD_some]
    exact hrow.2 i (by rw [hrow.1]; omega)

theorem chunk_449_eq {p k : Nat} (hdeg : 448 ≤ dpDegree 54 p k) (hdeg2 : dpDegree 54 p k - 444 < 444) :
    PairedDisk.chunk (p, k, 449) =
      rowBytes 54 p k 444 ++
      wordsLE ((List.range 5).map fun j => count 54 p k (dpDegree 54 p k - 444 - j)) := by
  unfold PairedDisk.chunk PairedDisk.cells rowBytes rowWords
  rw [wordsLE_append]
  congr 1
  have hrow := WDp.last_row (w := 54) (by decide) p k
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, widths_eq_paired]
    have hi : i < 449 := by simpa using h1
    by_cases hlt : i < 444
    · rw [if_pos hlt, List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_range,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hrow.1]; omega), Option.getD_some]
      exact hrow.2 i (by rw [hrow.1]; omega)
    · rw [if_neg hlt, List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range,
        List.length_map, List.length_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hrow.1]; omega), Option.getD_some]
      rw [hrow.2 _ (by rw [hrow.1]; omega)]
      congr 1; omega
where
  wordsLE_append (xs ys : List Nat) : wordsLE xs ++ wordsLE ys = wordsLE (xs ++ ys) := by
    simp [wordsLE]

theorem dataAt_getByte {bs : List Byte} {base i : Nat} {s : MachineState}
    (hd : DataAt bs base s) (h8 : base % 8 = 0) (hb : base + bs.length ≤ MEMORY_BYTES)
    (hi : i < bs.length) :
    (s.getByte (W (base + i))).zeroExtend 64 = W (bs.getD i 0).toNat := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  have h1 := getByte_aligned_eq s (W base) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)
    (i / 8) (i % 8) (Nat.mod_lt _ (by decide)) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  rw [bv_ofNat_toNat_of_lt (by omega : base < 2 ^ 64), show base + (8 * (i / 8) + i % 8) = base + i by omega] at h1
  rw [show W base + BitVec.ofNat 64 (8 * (i / 8)) = W (base + 8 * (i / 8)) from bv_ofNat_add ..] at h1
  rw [h1, hd (i / 8) (by omega), extractByte_bytesToWordLE _ (i % 8) (Nat.mod_lt _ (by decide))]
  have heq : (((bs.drop (8 * (i / 8))).take 8)[i % 8]?).getD 0 = bs.getD i 0 := by
    rw [List.getElem?_take_of_lt (Nat.mod_lt _ (by decide)), List.getElem?_drop,
      show 8 * (i / 8) + i % 8 = i by omega, List.getD_eq_getElem?_getD]
  rw [heq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by have := (bs.getD i 0).isLt; omega)]
  exact Nat.mod_eq_of_lt (by have := (bs.getD i 0).isLt; omega)

private theorem step_jalr_x21 {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    (s : MachineState) (hpc : s.pc = pc + 776#64) :
    Steps im s 1 1 (s.setPC (s.getReg .x21 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x21 0#12)) := by
    rw [CodeAt.fetch_at hc 194 0x000a8067#32 rfl s hpc]; rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x21 0#12)) =
      some (s.setPC (s.getReg .x21 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private theorem step_lbu_at {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    (idx : Nat) (w : BitVec 32) (hw : dpCode[idx]? = some w)
    (rd rs1 : Reg) (off : BitVec 12) (hdec : decodeInstruction w = some (.base (.LBU rd rs1 off)))
    {s : MachineState} {addr : Nat}
    (hpc : s.pc = pc + W (4 * idx))
    (haddr : s.getReg rs1 + signExtend12 off = W addr)
    (hb : addr + 1 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setReg rd ((s.getByte (W addr)).zeroExtend 64)).setPC (pc + W (4 * idx + 4))) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  have hf : fetch im s = some (.base (.LBU rd rs1 off)) := by
    rw [CodeAt.fetch_at hc idx w hw s hpc, hdec]
  have hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact hb
    · omega
  have h := Steps.of_lbu hf hv
  rw [haddr, hpc, BitVec.add_assoc, bv_ofNat_add] at h
  exact h

/-! ### 6. Dispatcher basic blocks (words 109..194) -/

abbrev genInitCode    : List (BitVec 32) := (dpCode.drop 109).take 6
abbrev dispStopCode   : List (BitVec 32) := (dpCode.drop 116).take 1
abbrev dispDpCode     : List (BitVec 32) := (dpCode.drop 120).take 3
abbrev dispCpCode     : List (BitVec 32) := (dpCode.drop 123).take 2
abbrev dispOneCode    : List (BitVec 32) := (dpCode.drop 125).take 2
abbrev dispMirCode    : List (BitVec 32) := (dpCode.drop 127).take 2
abbrev dispAdvCode    : List (BitVec 32) := (dpCode.drop 129).take 5
abbrev oneHeadCode    : List (BitVec 32) := (dpCode.drop 134).take 6
abbrev onePdCode      : List (BitVec 32) := (dpCode.drop 140).take 2
abbrev oneRoChkCode   : List (BitVec 32) := (dpCode.drop 142).take 2
abbrev oneRoCode      : List (BitVec 32) := (dpCode.drop 144).take 3
abbrev dpPrepHeadCode : List (BitVec 32) := (dpCode.drop 147).take 6
abbrev dpPrep2Code    : List (BitVec 32) := (dpCode.drop 153).take 2
abbrev dpPrepBufCode  : List (BitVec 32) := (dpCode.drop 155).take 3
abbrev dpPrepPdCode   : List (BitVec 32) := (dpCode.drop 158).take 2
abbrev dpPrepRoCode   : List (BitVec 32) := (dpCode.drop 160).take 1
abbrev dpGoCode       : List (BitVec 32) := (dpCode.drop 161).take 2
abbrev dpBackCode     : List (BitVec 32) := (dpCode.drop 164).take 1
abbrev cpDispCode     : List (BitVec 32) := (dpCode.drop 165).take 7
abbrev cpPdSetCode    : List (BitVec 32) := (dpCode.drop 172).take 1
abbrev cpPdEndCode    : List (BitVec 32) := (dpCode.drop 174).take 2
abbrev cpRoSetCode    : List (BitVec 32) := (dpCode.drop 176).take 1
abbrev cpRoEndCode    : List (BitVec 32) := (dpCode.drop 178).take 2
abbrev mirInitCode    : List (BitVec 32) := (dpCode.drop 180).take 6
abbrev mirLpCode      : List (BitVec 32) := (dpCode.drop 186).take 6
abbrev mirEndCode     : List (BitVec 32) := (dpCode.drop 192).take 2

shrincs_block genInitBlock    := symRun {} genInitCode    0x1000#64 6
shrincs_block dispStopBlock   := symRun {} dispStopCode   0x1000#64 1
shrincs_block dispDpBlock     := symRun {} dispDpCode     0x1000#64 3
shrincs_block dispCpBlock     := symRun {} dispCpCode     0x1000#64 2
shrincs_block dispOneBlock    := symRun {} dispOneCode    0x1000#64 2
shrincs_block dispMirBlock    := symRun {} dispMirCode    0x1000#64 2
shrincs_block dispAdvBlock    := symRun {} dispAdvCode    0x1000#64 5
shrincs_block oneHeadBlock    := symRun {} oneHeadCode    0x1000#64 6
shrincs_block onePdBlock      := symRun {} onePdCode      0x1000#64 2
shrincs_block oneRoChkBlock   := symRun {} oneRoChkCode   0x1000#64 2
shrincs_block oneRoBlock      := symRun {} oneRoCode      0x1000#64 3
shrincs_block dpPrepHeadBlock := symRun {} dpPrepHeadCode 0x1000#64 6
shrincs_block dpPrep2Block    := symRun {} dpPrep2Code    0x1000#64 2
shrincs_block dpPrepBufBlock  := symRun {} dpPrepBufCode  0x1000#64 3
shrincs_block dpPrepPdBlock   := symRun {} dpPrepPdCode   0x1000#64 2
shrincs_block dpPrepRoBlock   := symRun {} dpPrepRoCode   0x1000#64 1
shrincs_block dpGoBlock       := symRun {} dpGoCode       0x1000#64 2
shrincs_block dpBackBlock     := symRun {} dpBackCode     0x1000#64 1
shrincs_block cpDispBlock     := symRun {} cpDispCode     0x1000#64 7
shrincs_block cpPdSetBlock    := symRun {} cpPdSetCode    0x1000#64 1
shrincs_block cpPdEndBlock    := symRun {} cpPdEndCode    0x1000#64 2
shrincs_block cpRoSetBlock    := symRun {} cpRoSetCode    0x1000#64 1
shrincs_block cpRoEndBlock    := symRun {} cpRoEndCode    0x1000#64 2
shrincs_block mirInitBlock    := symRun {} mirInitCode    0x1000#64 6
shrincs_block mirLpBlock      := symRun {} mirLpCode      0x1000#64 6
shrincs_block mirEndBlock     := symRun {} mirEndCode     0x1000#64 2

/-! ### 7. Op reader and per-op execution specs -/

private theorem read_op_nz {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {descAddr off b0 b1 b2 b3 : Nat}
    (hpc : s.pc = pc + 460#64) (h20 : s.getReg .x20 = W (descAddr + off))
    (hb0 : b0 ≠ 0) (hb0' : b0 < 256) (hb1' : b1 < 256) (hb2' : b2 < 256) (hb3' : b3 < 256)
    (hlim : descAddr + off + 4 ≤ MEMORY_BYTES)
    (hr0 : (s.getByte (W (descAddr + off))).zeroExtend 64 = W b0)
    (hr1 : (s.getByte (W (descAddr + off + 1))).zeroExtend 64 = W b1)
    (hr2 : (s.getByte (W (descAddr + off + 2))).zeroExtend 64 = W b2)
    (hr3 : (s.getByte (W (descAddr + off + 3))).zeroExtend 64 = W b3) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc + 480#64 ∧
      t.getReg .x5 = W b0 ∧ t.getReg .x6 = W b1 ∧ t.getReg .x7 = W b2 ∧ t.getReg .x14 = W b3 ∧
      RegsPreserved [.x5, .x6, .x7, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  have h1 := step_lbu_at hc 115 0x000a4283#32 rfl .x5 .x20 0#12 rfl hpc
    (by rw [h20]; exact BitVec.add_zero _) (by omega)
  set u1 := (s.setReg .x5 ((s.getByte (W (descAddr + off))).zeroExtend 64)).setPC (pc + W 464)
  have hu1_x5 : u1.getReg .x5 = W b0 := by
    simp only [u1, MachineState.getReg_setPC, hr0]; exact MachineState.getReg_setReg_eq (by decide)
  have hu1_reg : ∀ r, r ≠ .x5 → u1.getReg r = s.getReg r := fun r hr => by
    simp only [u1, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
  have hcS : CodeAt im (pc + 464#64) dispStopCode := CodeAt.sub hc 116 1 (by decide)
  let u2 := dispStopBlock.res.st.toState u1 (dispStopBlock.res.pc.eval u1 + ((pc + 464#64) - 0x1000#64))
  have h2 : Steps im u1 1 1 u2 := symRun_reloc dispStopBlock (by decide) hcS u1 rfl trivial
  have hu2_pc : u2.pc = pc + 468#64 := by
    simp only [u2, SymState.toState_pc, dispStopBlock.res, E.eval, CmpOp.eval, hu1_x5]
    have hne : (W b0 == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]; intro e
      have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
    rw [hne, if_neg Bool.false_ne_true]
    exact bv_reloc_off pc _ _ _ rfl
  have hu2_pres0 : RegsPreserved [] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_reg : ∀ r, u2.getReg r = u1.getReg r := fun r => hu2_pres0 r (by simp)
  have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => SymState.memEq_of_nil rfl u1 _ a
  have h3 := step_lbu_at hc 117 0x001a4303#32 rfl .x6 .x20 1#12 rfl hu2_pc
    (by rw [hu2_reg, hu1_reg .x20 (by decide), h20]; exact bv_ofNat_add _ 1) (by omega)
  set u3 := (u2.setReg .x6 ((u2.getByte (W (descAddr + off + 1))).zeroExtend 64)).setPC (pc + W 472)
  have hu3_mem : ∀ a, u3.getMem a = s.getMem a := fun a => hu2_mem a
  have hu3_x20 : u3.getReg .x20 = W (descAddr + off) := by
    simp only [u3, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2_reg, hu1_reg .x20 (by decide), h20]
  have h4 := step_lbu_at hc 118 0x002a4383#32 rfl .x7 .x20 2#12 rfl (by rfl : u3.pc = pc + W 472)
    (by rw [hu3_x20]; exact bv_ofNat_add _ 2) (by omega)
  set u4 := (u3.setReg .x7 ((u3.getByte (W (descAddr + off + 2))).zeroExtend 64)).setPC (pc + W 476)
  have hu4_mem : ∀ a, u4.getMem a = s.getMem a := fun a => hu3_mem a
  have hu4_x20 : u4.getReg .x20 = W (descAddr + off) := by
    simp only [u4, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_x20]
  have h5 := step_lbu_at hc 119 0x003a4703#32 rfl .x14 .x20 3#12 rfl (by rfl : u4.pc = pc + W 476)
    (by rw [hu4_x20]; exact bv_ofNat_add _ 3) (by omega)
  set u5 := (u4.setReg .x14 ((u4.getByte (W (descAddr + off + 3))).zeroExtend 64)).setPC (pc + W 480)
  have hu5_mem : ∀ a, u5.getMem a = s.getMem a := fun a => hu4_mem a
  have gb_eq (v : MachineState) (hm : ∀ a, v.getMem a = s.getMem a) (q : Word) :
      v.getByte q = s.getByte q := by simp only [MachineState.getByte, hm]
  have hu3_reg (r : Reg) (hr : r ≠ .x6) : u3.getReg r = u2.getReg r := by
    simp only [u3, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
  have hu4_reg (r : Reg) (hr : r ≠ .x7) : u4.getReg r = u3.getReg r := by
    simp only [u4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
  have hu5_reg (r : Reg) (hr : r ≠ .x14) : u5.getReg r = u4.getReg r := by
    simp only [u5, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
  refine ⟨u5, (((h1.trans h2).trans h3).trans h4).trans h5, rfl, ?_, ?_, ?_, ?_, ?_, hu5_mem⟩
  · rw [hu5_reg .x5 (by decide), hu4_reg .x5 (by decide), hu3_reg .x5 (by decide), hu2_reg, hu1_x5]
  · rw [hu5_reg .x6 (by decide), hu4_reg .x6 (by decide)]
    simp only [u3, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide), gb_eq u2 hu2_mem, hr1]
  · rw [hu5_reg .x7 (by decide)]
    simp only [u4, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide), gb_eq u3 hu3_mem, hr2]
  · simp only [u5, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide), gb_eq u4 hu4_mem, hr3]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h5', h6', h7', h14'⟩ := hr
    rw [hu5_reg r h14', hu4_reg r h7', hu3_reg r h6', hu2_reg, hu1_reg r h5']

private theorem read_op_stop {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {descAddr off : Nat}
    (hpc : s.pc = pc + 460#64) (h20 : s.getReg .x20 = W (descAddr + off))
    (hlim : descAddr + off + 1 ≤ MEMORY_BYTES)
    (hr0 : (s.getByte (W (descAddr + off))).zeroExtend 64 = 0#64) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = s.getReg .x21 &&& ~~~1#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  have h1 := step_lbu_at hc 115 0x000a4283#32 rfl .x5 .x20 0#12 rfl hpc
    (by rw [h20]; exact BitVec.add_zero _) hlim
  set u1 := (s.setReg .x5 ((s.getByte (W (descAddr + off))).zeroExtend 64)).setPC (pc + W 464)
  have hu1_x5 : u1.getReg .x5 = 0#64 := by
    simp only [u1, MachineState.getReg_setPC, hr0]; exact MachineState.getReg_setReg_eq (by decide)
  have hcS : CodeAt im (pc + 464#64) dispStopCode := CodeAt.sub hc 116 1 (by decide)
  let u2 := dispStopBlock.res.st.toState u1 (dispStopBlock.res.pc.eval u1 + ((pc + 464#64) - 0x1000#64))
  have h2 : Steps im u1 1 1 u2 := symRun_reloc dispStopBlock (by decide) hcS u1 rfl trivial
  have hu2_pc : u2.pc = pc + 776#64 := by
    simp only [u2, SymState.toState_pc, dispStopBlock.res, E.eval, CmpOp.eval, hu1_x5]
    exact bv_reloc_off pc _ _ _ rfl
  have h3 := step_jalr_x21 hc u2 hu2_pc
  have hu2_pres0 : RegsPreserved [] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_21 : u2.getReg .x21 = s.getReg .x21 := by
    rw [hu2_pres0 .x21 (by decide)]; simp only [u1, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne _ _ _ _ (by decide)
  refine ⟨_, (h1.trans h2).trans h3, by change u2.getReg .x21 &&& ~~~1#64 = _; rw [hu2_21],
    fun a => SymState.memEq_of_nil rfl u1 _ a⟩

/-! ### 8. High-level schedule and `dpGen_run` -/

/-- Each high-level step of `dpDesc`, pairing direct-write DP steps with their trailing mirror/advance. -/
inductive DpAction where
  | one   (buf flags w p : Nat)
  | dpBuf (src dst w p k b8 : Nat)
  | cpPd  (buf w p k n : Nat)
  | cpRo  (buf w p k n : Nat)
  | dpMir (src w p k b8 startIdx : Nat)
  | dpRoA (src w p k b8 advN : Nat)
  | dpRoL (src w p k b8 outN : Nat)
  deriving Repr

def DpAction.toBytes : DpAction → List Byte
  | .one buf flags _ _ => [1#8, BitVec.ofNat 8 buf, BitVec.ofNat 8 flags, 0#8]
  | .dpBuf src dst w p k b8 =>
      [2#8, BitVec.ofNat 8 (src * 16 + dst), BitVec.ofNat 8 (widthAt w p k), BitVec.ofNat 8 b8]
  | .cpPd buf _ _ _ n =>
      [3#8, BitVec.ofNat 8 buf, BitVec.ofNat 8 (n % 256), BitVec.ofNat 8 (n / 256)]
  | .cpRo buf _ _ _ n =>
      [3#8, BitVec.ofNat 8 (16 + buf), BitVec.ofNat 8 (n % 256), BitVec.ofNat 8 (n / 256)]
  | .dpMir src w p k b8 startIdx =>
      [2#8, BitVec.ofNat 8 (src * 16 + 14), BitVec.ofNat 8 (widthAt w p k), BitVec.ofNat 8 b8,
       4#8, BitVec.ofNat 8 startIdx, 0#8, 0#8]
  | .dpRoA src w p k b8 advN =>
      [2#8, BitVec.ofNat 8 (src * 16 + 15), BitVec.ofNat 8 (widthAt w p k), BitVec.ofNat 8 b8,
       5#8, BitVec.ofNat 8 (advN % 256), BitVec.ofNat 8 (advN / 256), 0#8]
  | .dpRoL src w p k b8 _ =>
      [2#8, BitVec.ofNat 8 (src * 16 + 15), BitVec.ofNat 8 (widthAt w p k), BitVec.ofNat 8 b8]

def DpAction.steps : DpAction → Nat
  | .one _ flags _ _ => 20 + (if flags % 2 = 1 then 2 else 0) + (if (flags / 2) % 2 = 1 then 3 else 0)
  | .dpBuf _ _ _ _ _ b8 => 23 + dpStepCycles b8
  | .cpPd _ _ _ _ n => 21 + copySteps n
  | .cpRo _ _ _ _ n => 21 + copySteps n
  | .dpMir _ _ _ _ b8 _ => (20 + dpStepCycles b8) + 52
  | .dpRoA _ _ _ _ b8 _ => (21 + dpStepCycles b8) + 19
  | .dpRoL _ _ _ _ b8 _ => 21 + dpStepCycles b8

def dpSchedule : List DpAction := [
  -- Chain 3 (RO_DP_43, w=43, p=11) + Chain 4 (RO_DP_43_TAIL, w=43, p=9)
  .one 7 2 43 11,
  .dpBuf 7 8 43 11 0 6,  .cpRo 8 43 11 1 22,
  .dpBuf 8 7 43 11 1 11, .cpRo 7 43 11 2 43,
  .dpBuf 7 8 43 11 2 16, .cpRo 8 43 11 3 64,
  .dpBuf 8 7 43 11 3 22, .cpRo 7 43 11 4 85,
  .dpBuf 7 8 43 11 4 27, .cpRo 8 43 11 5 106,
  .dpBuf 8 7 43 11 5 32, .cpRo 7 43 11 6 127,
  .dpBuf 7 8 43 11 6 37, .cpRo 8 43 11 7 148,
  .dpBuf 8 7 43 11 7 43, .cpRo 7 43 11 8 169,
  .dpBuf 7 8 43 11 8 48, .cpRo 8 43 11 9 190,
  .dpBuf 8 4 43 11 9 50, .cpRo 4 43 11 10 211,
  .dpRoA 4 43 11 10 50 399,
  .dpBuf 8 5 43 9 9 50,  .cpRo 5 43 9 10 210,
  .dpRoA 5 43 9 10 50 399,
  -- Chain 1 (PairedDisk p=0, w=54, p=0)
  .one 0 1 54 0,
  .dpBuf 0 1 54 0 0 7,   .cpPd 1 54 0 1 27,
  .dpBuf 1 0 54 0 1 14,  .cpPd 0 54 0 2 53,
  .dpBuf 0 1 54 0 2 20,  .cpPd 1 54 0 3 79,
  .dpBuf 1 0 54 0 3 27,  .cpPd 0 54 0 4 105,
  .dpBuf 0 1 54 0 4 33,  .cpPd 1 54 0 5 131,
  .dpBuf 1 0 54 0 5 40,  .cpPd 0 54 0 6 157,
  .dpBuf 0 1 54 0 6 46,  .cpPd 1 54 0 7 183,
  .dpBuf 1 0 54 0 7 53,  .cpPd 0 54 0 8 209,
  .dpBuf 0 1 54 0 8 56,  .cpPd 1 54 0 9 235,
  .dpBuf 1 0 54 0 9 56,  .cpPd 0 54 0 10 439,
  .dpMir 0 54 0 10 56 128,
  -- Chain 2 (PairedDisk p=8, w=54, p=8) + Chain 5 (RO_DP_54_CUT1, w=54, p=10)
  .one 2 3 54 8,
  .dpBuf 2 3 54 8 0 7,   .cpPd 3 54 8 1 27,  .cpRo 3 54 10 1 27,
  .dpBuf 3 2 54 8 1 14,  .cpPd 2 54 8 2 54,  .cpRo 2 54 10 2 54,
  .dpBuf 2 3 54 8 2 20,  .cpPd 3 54 8 3 80,  .cpRo 3 54 10 3 80,
  .dpBuf 3 2 54 8 3 27,  .cpPd 2 54 8 4 107, .cpRo 2 54 10 4 107,
  .dpBuf 2 3 54 8 4 34,  .cpPd 3 54 8 5 133, .cpRo 3 54 10 5 133,
  .dpBuf 3 2 54 8 5 40,  .cpPd 2 54 8 6 160, .cpRo 2 54 10 6 160,
  .dpBuf 2 3 54 8 6 47,  .cpPd 3 54 8 7 186, .cpRo 3 54 10 7 186,
  .dpBuf 3 2 54 8 7 54,  .cpPd 2 54 8 8 213, .cpRo 2 54 10 8 213,
  .dpBuf 2 4 54 8 8 56,  .cpPd 4 54 8 9 396, .cpPd 4 54 8 9 239,
  .dpMir 4 54 8 9 56 84,
  .dpBuf 2 5 54 10 8 56, .cpRo 5 54 10 9 239,
  .dpBuf 5 6 54 10 9 56, .cpRo 6 54 10 10 444,
  .dpRoL 6 54 10 10 56 444
]

theorem dpSchedule_bytes : dpSchedule.flatMap DpAction.toBytes ++ [0#8, 0#8, 0#8, 0#8] = dpDesc := by
  decide +kernel

theorem dpSchedule_steps : 6 + (dpSchedule.map DpAction.steps).sum + 3 = 77057 := by
  decide +kernel

/-! ### 9. Action execution lemmas -/

private theorem count_plain_eq {w p₁ p₂ k : Nat} (h1 : k ≤ p₁) (h2 : k ≤ p₂) :
    count w p₁ k = count w p₂ k := by
  unfold count
  rw [Nat.sub_eq_zero_of_le h1, Nat.sub_eq_zero_of_le h2]

private theorem count_zero_row (w p i : Nat) :
    count w p 0 i = if i = 0 then 1 else 0 := by
  simp only [count, Nat.zero_sub, cntCut, S2795.cntW]

private theorem step_jal_dp {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    (idx : Nat) (w : BitVec 32) (hw : dpCode[idx]? = some w)
    (off : BitVec 21) (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    {s : MachineState} {tgt : Word}
    (hpc : s.pc = pc + W (4 * idx)) (htgt : pc + W (4 * idx) + signExtend21 off = tgt) :
    Steps im s 1 1 ((s.setReg .x1 (pc + W (4 * idx + 4))).setPC tgt) := by
  have hf : fetch im s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hc idx w hw s hpc, hdec]
  have h := Steps.of_jal_ra hf
  rw [hpc, BitVec.add_assoc, bv_ofNat_add, htgt] at h
  exact h

private theorem mem_frame_sub {ws₁ ws₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ws₁ s t)
    (hsub : ∀ r₁ ∈ ws₁, ∃ r₂ ∈ ws₂, r₂.1 ≤ r₁.1 ∧ r₁.2 ≤ r₂.2) :
    MemEqOutside ws₂ s t := by
  intro a ha
  apply h
  intro r₁ hr₁
  obtain ⟨r₂, hr₂, h1, h2⟩ := hsub r₁ hr₁
  have := ha r₂ hr₂
  omega

private theorem mem_frame_trans {ws : List (Nat × Nat)} {s u t : MachineState}
    (h1 : MemEqOutside ws s u) (h2 : MemEqOutside ws u t) : MemEqOutside ws s t :=
  fun a ha => (h2 a ha).trans (h1 a ha)

private theorem buf_in_frame {b : Nat} (hb : b < 9) {n : Nat} (hn : n ≤ 448) :
    0xfe0600 ≤ bufAddr b ∧ bufAddr b + 8 * n ≤ 0xfe9600 := by
  unfold bufAddr; omega

private theorem read_desc4 {s : MachineState} {descAddr off : Nat}
    (hd : DataAt dpDesc descAddr s) (h8 : descAddr % 8 = 0)
    (hlim : descAddr + 344 ≤ MEMORY_BYTES) (hoff : off + 4 ≤ 344) :
    (s.getByte (W (descAddr + off))).zeroExtend 64 = W (dpDesc.getD off 0).toNat ∧
    (s.getByte (W (descAddr + off + 1))).zeroExtend 64 = W (dpDesc.getD (off + 1) 0).toNat ∧
    (s.getByte (W (descAddr + off + 2))).zeroExtend 64 = W (dpDesc.getD (off + 2) 0).toNat ∧
    (s.getByte (W (descAddr + off + 3))).zeroExtend 64 = W (dpDesc.getD (off + 3) 0).toNat := by
  have hl : dpDesc.length = 344 := dpDesc_length
  refine ⟨dataAt_getByte hd h8 (by rw [hl]; exact hlim) (by rw [hl]; omega), ?_, ?_, ?_⟩
  · rw [show descAddr + off + 1 = descAddr + (off + 1) by omega]
    exact dataAt_getByte hd h8 (by rw [hl]; exact hlim) (by rw [hl]; omega)
  · rw [show descAddr + off + 2 = descAddr + (off + 2) by omega]
    exact dataAt_getByte hd h8 (by rw [hl]; exact hlim) (by rw [hl]; omega)
  · rw [show descAddr + off + 3 = descAddr + (off + 3) by omega]
    exact dataAt_getByte hd h8 (by rw [hl]; exact hlim) (by rw [hl]; omega)

private theorem bv_shl_nat {n sh : Nat} (hsh : sh < 64) (hb : n * 2 ^ sh < 2 ^ 64) :
    W n <<< ((W sh).toNat % 64) = W (n * 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega : sh < 2 ^ 64),
    Nat.mod_eq_of_lt hsh, bv_ofNat_toNat_of_lt (by have : 1 ≤ 2 ^ sh := Nat.one_le_two_pow; nlinarith),
    Nat.shiftLeft_eq, bv_ofNat_toNat_of_lt hb, Nat.mod_eq_of_lt hb]

private theorem bv_shr_nat {n sh : Nat} (hsh : sh < 64) (hb : n < 2 ^ 64) :
    W n >>> ((W sh).toNat % 64) = W (n / 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega : sh < 2 ^ 64),
    Nat.mod_eq_of_lt hsh, bv_ofNat_toNat_of_lt hb, Nat.shiftRight_eq_div_pow,
    bv_ofNat_toNat_of_lt (by have := Nat.div_le_self n (2 ^ sh); omega)]

private theorem bv_and_mask {n m : Nat} (hm : m < 64) (hb : n < 2 ^ 64) :
    (W n &&& W (2 ^ m - 1)) = W (n % 2 ^ m) := by
  apply BitVec.eq_of_toNat_eq
  have hpow : 2 ^ m ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hm.le
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hb, bv_ofNat_toNat_of_lt (by omega),
    Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (by have := Nat.mod_le n (2 ^ m); omega)]

private theorem bv_and_1 {n : Nat} (hb : n < 2 ^ 64) : (W n &&& 1#64) = W (n % 2) :=
  bv_and_mask (m := 1) (by decide) hb

private theorem bv_and_2 {n : Nat} (hfl : n < 4) :
    (W n &&& 2#64) = W (if (n / 2) % 2 = 1 then 2 else 0) := by
  interval_cases n <;> rfl

private theorem bv_and_15 {n : Nat} (hb : n < 2 ^ 64) : (W n &&& 15#64) = W (n % 16) :=
  bv_and_mask (m := 4) (by decide) hb

private theorem disp_step_dp {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {op : Nat} (hpc : s.pc = pc + 480#64) (h5 : s.getReg .x5 = W op)
    (hop : op ≠ 2) (hlt : op < 256) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc + 492#64 ∧
      t.getReg .x20 = s.getReg .x20 + 4#64 ∧
      RegsPreserved [.x15, .x20] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hcD : CodeAt im (pc + 480#64) dispDpCode := CodeAt.sub hc 120 3 (by decide)
  let t := dispDpBlock.res.st.toState s (dispDpBlock.res.pc.eval s + ((pc + 480#64) - 0x1000#64))
  have hrun : Steps im s 3 3 t := symRun_reloc dispDpBlock (by decide) hcD s hpc trivial
  have hne : (W op == 2#64) = false := by
    simp only [beq_eq_false_iff_ne]; intro e
    have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
  refine ⟨t, hrun, ?_,
    by simp only [t, SymState.toState_getReg, dispDpBlock.res, RegFile.get, E.eval, BinOp.eval],
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [t, SymState.toState_pc, dispDpBlock.res, E.eval, CmpOp.eval, h5, hne, if_neg Bool.false_ne_true]
  exact bv_reloc_off pc _ _ _ rfl

private theorem disp_step_cp {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {op : Nat} (hpc : s.pc = pc + 492#64) (h5 : s.getReg .x5 = W op)
    (hlt : op < 256) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if op = 3 then pc + 660#64 else pc + 500#64) ∧
      RegsPreserved [.x15] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hcC : CodeAt im (pc + 492#64) dispCpCode := CodeAt.sub hc 123 2 (by decide)
  let t := dispCpBlock.res.st.toState s (dispCpBlock.res.pc.eval s + ((pc + 492#64) - 0x1000#64))
  have hrun : Steps im s 2 2 t := symRun_reloc dispCpBlock (by decide) hcC s hpc trivial
  refine ⟨t, hrun, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [t, SymState.toState_pc, dispCpBlock.res, E.eval, CmpOp.eval, h5]
  by_cases h3 : op = 3
  · subst h3; rw [if_pos rfl, show (W 3 == 3#64) = true from rfl, if_pos rfl]; exact bv_reloc_off pc _ _ _ rfl
  · have hne : (W op == 3#64) = false := by
      simp only [beq_eq_false_iff_ne]; intro e
      have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
    rw [if_neg h3, hne, if_neg Bool.false_ne_true]; exact bv_reloc_off pc _ _ _ rfl

private theorem disp_step_one {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {op : Nat} (hpc : s.pc = pc + 500#64) (h5 : s.getReg .x5 = W op)
    (hlt : op < 256) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if op = 1 then pc + 536#64 else pc + 508#64) ∧
      RegsPreserved [.x15] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hcO : CodeAt im (pc + 500#64) dispOneCode := CodeAt.sub hc 125 2 (by decide)
  let t := dispOneBlock.res.st.toState s (dispOneBlock.res.pc.eval s + ((pc + 500#64) - 0x1000#64))
  have hrun : Steps im s 2 2 t := symRun_reloc dispOneBlock (by decide) hcO s hpc trivial
  refine ⟨t, hrun, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [t, SymState.toState_pc, dispOneBlock.res, E.eval, CmpOp.eval, h5]
  by_cases h1 : op = 1
  · subst h1; rw [if_pos rfl, show (W 1 == 1#64) = true from rfl, if_pos rfl]; exact bv_reloc_off pc _ _ _ rfl
  · have hne : (W op == 1#64) = false := by
      simp only [beq_eq_false_iff_ne]; intro e
      have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
    rw [if_neg h1, hne, if_neg Bool.false_ne_true]; exact bv_reloc_off pc _ _ _ rfl

private theorem disp_step_mir {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {op : Nat} (hpc : s.pc = pc + 508#64) (h5 : s.getReg .x5 = W op)
    (hlt : op < 256) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if op = 4 then pc + 720#64 else pc + 516#64) ∧
      RegsPreserved [.x15] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hcM : CodeAt im (pc + 508#64) dispMirCode := CodeAt.sub hc 127 2 (by decide)
  let t := dispMirBlock.res.st.toState s (dispMirBlock.res.pc.eval s + ((pc + 508#64) - 0x1000#64))
  have hrun : Steps im s 2 2 t := symRun_reloc dispMirBlock (by decide) hcM s hpc trivial
  refine ⟨t, hrun, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [t, SymState.toState_pc, dispMirBlock.res, E.eval, CmpOp.eval, h5]
  by_cases h4 : op = 4
  · subst h4; rw [if_pos rfl, show (W 4 == 4#64) = true from rfl, if_pos rfl]; exact bv_reloc_off pc _ _ _ rfl
  · have hne : (W op == 4#64) = false := by
      simp only [beq_eq_false_iff_ne]; intro e
      have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
    rw [if_neg h4, hne, if_neg Bool.false_ne_true]; exact bv_reloc_off pc _ _ _ rfl

/-- Dispatch one `OP_ONE` (`b0 = 1, b1 = buf, b2 = flags, b3 = 0`). -/
private theorem exec_one_raw {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {descAddr off pdPtr roPtr buf flags : Nat}
    (hpc : s.pc = pc + 460#64)
    (h18 : s.getReg .x18 = W pdPtr) (h19 : s.getReg .x19 = W roPtr)
    (h20 : s.getReg .x20 = W (descAddr + off)) (h22 : s.getReg .x22 = W 0xfe0800)
    (hbuf : buf < 9) (hfl : flags < 4)
    (hpd8 : pdPtr % 8 = 0) (hpd_lo : 0xfea4e0 ≤ pdPtr) (hpd_hi : flags % 2 = 1 → pdPtr + 8 ≤ 0xff2568)
    (hro8 : roPtr % 8 = 0) (hro_lo : 0xff4a40 ≤ roPtr) (hro_hi : (flags / 2) % 2 = 1 → roPtr + 8 ≤ 0xffcf90)
    (hlim : descAddr + off + 4 ≤ MEMORY_BYTES)
    (hr0 : (s.getByte (W (descAddr + off))).zeroExtend 64 = 1#64)
    (hr1 : (s.getByte (W (descAddr + off + 1))).zeroExtend 64 = W buf)
    (hr2 : (s.getByte (W (descAddr + off + 2))).zeroExtend 64 = W flags)
    (hr3 : (s.getByte (W (descAddr + off + 3))).zeroExtend 64 = 0#64) :
    let dPd := if flags % 2 = 1 then 8 else 0
    let dRo := if (flags / 2) % 2 = 1 then 8 else 0
    let st := 20 + (if flags % 2 = 1 then 2 else 0) + (if (flags / 2) % 2 = 1 then 3 else 0)
    ∃ t, Steps im s st st t ∧ t.pc = pc + 460#64 ∧
      t.getReg .x18 = W (pdPtr + dPd) ∧ t.getReg .x19 = W (roPtr + dRo) ∧
      t.getReg .x20 = W (descAddr + off + 4) ∧ t.getReg .x21 = s.getReg .x21 ∧
      t.getReg .x22 = W 0xfe0800 ∧
      t.getMem (W (bufAddr buf)) = 1#64 ∧
      (flags % 2 = 1 → t.getMem (W pdPtr) = 1#64) ∧
      ((flags / 2) % 2 = 1 → t.getMem (W roPtr) = 1#64) ∧
      MemEqOutside [(bufAddr buf, bufAddr buf + 8), (pdPtr, pdPtr + dPd), (roPtr, roPtr + dRo)] s t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  -- 1. Read 4 bytes (5 steps)
  obtain ⟨u1, h1, hu1_pc, hu1_5, hu1_6, hu1_7, _, hu1_pres, hu1_mem⟩ :=
    read_op_nz hc hpc h20 (by decide) (by decide) (by omega) (by omega) (by decide) hlim hr0 hr1 hr2 hr3
  -- 2. Dispatch to DO_ONE (7 steps: words 120..126)
  obtain ⟨d1, hd1, hd1_pc, hd1_20, hd1_pres, hd1_mem⟩ := disp_step_dp hc hu1_pc hu1_5 (by decide) (by decide)
  obtain ⟨d2, hd2, hd2_pc, hd2_pres, hd2_mem⟩ := disp_step_cp hc hd1_pc ((hd1_pres .x5 (by decide)).trans hu1_5) (by decide)
  rw [if_neg (by decide)] at hd2_pc
  obtain ⟨u2, hd3, hu2_pc, hd3_pres, hd3_mem⟩ := disp_step_one hc hd2_pc ((hd2_pres .x5 (by decide)).trans ((hd1_pres .x5 (by decide)).trans hu1_5)) (by decide)
  rw [if_pos rfl] at hu2_pc
  have h2 : Steps im u1 7 7 u2 := (hd1.trans hd2).trans hd3
  have hu2_pres : RegsPreserved [.x15, .x20] u1 u2 := fun r hr =>
    (hd3_pres r (by simp at hr ⊢; tauto)).trans ((hd2_pres r (by simp at hr ⊢; tauto)).trans (hd1_pres r hr))
  have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => (hd3_mem a).trans ((hd2_mem a).trans ((hd1_mem a).trans (hu1_mem a)))
  have hu2_x20 : u2.getReg .x20 = W (descAddr + off + 4) := by
    rw [hd3_pres .x20 (by decide), hd2_pres .x20 (by decide), hd1_20, hu1_pres .x20 (by decide), h20]
    exact bv_ofNat_add _ 4
  have hu2_x6 : u2.getReg .x6 = W buf := (hu2_pres .x6 (by decide)).trans hu1_6
  have hu2_x7 : u2.getReg .x7 = W flags := (hu2_pres .x7 (by decide)).trans hu1_7
  have hu2_x18 : u2.getReg .x18 = W pdPtr := (hu2_pres .x18 (by decide)).trans ((hu1_pres .x18 (by decide)).trans h18)
  have hu2_x19 : u2.getReg .x19 = W roPtr := (hu2_pres .x19 (by decide)).trans ((hu1_pres .x19 (by decide)).trans h19)
  have hu2_x21 : u2.getReg .x21 = s.getReg .x21 := (hu2_pres .x21 (by decide)).trans (hu1_pres .x21 (by decide))
  have hu2_x22 : u2.getReg .x22 = W 0xfe0800 := (hu2_pres .x22 (by decide)).trans ((hu1_pres .x22 (by decide)).trans h22)
  -- 3. oneHeadBlock (6 steps: words 134..139) -> writes BUF[buf][0] = 1
  have hcH : CodeAt im (pc + 536#64) oneHeadCode := CodeAt.sub hc 134 6 (by decide)
  have hbuf_addr : W 0xfe0800 + (W buf <<< ((12#64 : Word).toNat % 64)) = W (bufAddr buf) := by
    rw [bv_shl_nat (sh := 12) (by decide) (by omega), bv_ofNat_add]
    unfold bufAddr; congr 1; omega
  have hoblH : oneHeadBlock.res.obligs u2 := by
    simp only [Result.obligs, oneHeadBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hu2_x6, hu2_x22, hbuf_addr, BitVec.add_zero]
    exact accessValid_8 (bufAddr buf) (by unfold bufAddr; omega) (by unfold bufAddr; omega)
  let u3 := oneHeadBlock.res.st.toState u2 (oneHeadBlock.res.pc.eval u2 + ((pc + 536#64) - 0x1000#64))
  have h3 : Steps im u2 6 6 u3 := symRun_reloc oneHeadBlock (by decide) hcH u2 hu2_pc hoblH
  have hu3_pres : RegsPreserved [.x6, .x14, .x15] u2 u3 := SymState.regsPreserved rfl u2 _
  have hu3_fr : MemEqOutside [(bufAddr buf, bufAddr buf + 8)] u2 u3 := by
    refine SymState.memEqOutside u2 _ fun kv hkv a ha => ?_
    have hout := ha (bufAddr buf, bufAddr buf + 8) (List.mem_cons_self ..)
    simp only [oneHeadBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; rintro rfl
    simp only [Addr.eval, E.eval, BinOp.eval, hu2_x6, hu2_x22, hbuf_addr, BitVec.add_zero,
      bv_ofNat_toNat_of_lt (by unfold bufAddr; omega : bufAddr buf < 2 ^ 64)] at hout
    omega
  have hu3_buf : u3.getMem (W (bufAddr buf)) = 1#64 := by
    simp only [u3, SymState.toState_getMem, oneHeadBlock.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu2_x6, hu2_x22, hbuf_addr, BitVec.add_zero, ↓reduceIte]
  have hu3_15 : u3.getReg .x15 = 1#64 := by
    simp only [u3, SymState.toState_getReg, oneHeadBlock.res, RegFile.get, E.eval]
  have hu3_pc : u3.pc = if flags % 2 = 1 then pc + 560#64 else pc + 568#64 := by
    simp only [u3, SymState.toState_pc, oneHeadBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu2_x7]
    rw [bv_and_1 (by omega)]
    rcases (by omega : flags % 2 = 0 ∨ flags % 2 = 1) with h0 | h1'
    · simp only [h0, show (0 = 1) ↔ False by decide, ↓reduceIte, beq_self_eq_true]
      exact bv_reloc_off pc _ _ _ rfl
    · simp only [h1', ↓reduceIte, show (W 1 == 0#64) = false from rfl, Bool.false_eq_true]
      exact bv_reloc_off pc _ _ _ rfl
  -- 4. Optional PD write (words 140..141, 2 steps if flags % 2 = 1)
  have hstepPd : ∃ u4, Steps im u3 (if flags % 2 = 1 then 2 else 0) (if flags % 2 = 1 then 2 else 0) u4 ∧
      u4.pc = pc + 568#64 ∧ u4.getReg .x18 = W (pdPtr + if flags % 2 = 1 then 8 else 0) ∧
      RegsPreserved [.x18] u3 u4 ∧
      MemEqOutside [(pdPtr, pdPtr + if flags % 2 = 1 then 8 else 0)] u3 u4 ∧
      (flags % 2 = 1 → u4.getMem (W pdPtr) = 1#64) := by
    by_cases hf1 : flags % 2 = 1
    · simp only [hf1, ↓reduceIte] at hu3_pc ⊢
      have hcP : CodeAt im (pc + 560#64) onePdCode := CodeAt.sub hc 140 2 (by decide)
      have hu3_18 : u3.getReg .x18 = W pdPtr := (hu3_pres .x18 (by decide)).trans hu2_x18
      have hoblP : onePdBlock.res.obligs u3 := by
        have hpd_hi' := hpd_hi hf1
        simp only [Result.obligs, onePdBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3_18, BitVec.add_zero]
        exact accessValid_8 pdPtr hpd8 (by omega)
      let u4 := onePdBlock.res.st.toState u3 (onePdBlock.res.pc.eval u3 + ((pc + 560#64) - 0x1000#64))
      have h4 : Steps im u3 2 2 u4 := symRun_reloc onePdBlock (by decide) hcP u3 hu3_pc hoblP
      refine ⟨u4, h4, ?_, ?_, SymState.regsPreserved rfl u3 _, ?_, fun _ => ?_⟩
      · simp only [u4, SymState.toState_pc, onePdBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
      · simp only [u4, SymState.toState_getReg, onePdBlock.res, RegFile.get, E.eval, BinOp.eval, hu3_18]
        exact bv_ofNat_add _ 8
      · refine SymState.memEqOutside u3 _ fun kv hkv a ha => ?_
        have hpd_hi' := hpd_hi hf1
        have hout := ha (pdPtr, pdPtr + 8) (List.mem_cons_self ..)
        simp only [onePdBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl; rintro rfl
        simp only [Addr.eval, E.eval, hu3_18, BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega : pdPtr < 2 ^ 64)] at hout
        omega
      · simp only [u4, SymState.toState_getMem, onePdBlock.res, memEval, Addr.eval, E.eval,
          hu3_18, hu3_15, BitVec.add_zero, ↓reduceIte]
    · simp only [hf1, ↓reduceIte, Nat.add_zero] at hu3_pc ⊢
      exact ⟨u3, Steps.refl _, hu3_pc, (hu3_pres .x18 (by decide)).trans hu2_x18,
        fun _ _ => rfl, fun _ _ => rfl, False.elim⟩
  obtain ⟨u4, h4, hu4_pc, hu4_18, hu4_pres, hu4_fr, hu4_pd⟩ := hstepPd
  -- 5. RO check (words 142..143, 2 steps) + optional RO write (words 144..146, 3 steps)
  have hcRC : CodeAt im (pc + 568#64) oneRoChkCode := CodeAt.sub hc 142 2 (by decide)
  have hu4_7 : u4.getReg .x7 = W flags := (hu4_pres .x7 (by decide)).trans ((hu3_pres .x7 (by decide)).trans hu2_x7)
  let u5 := oneRoChkBlock.res.st.toState u4 (oneRoChkBlock.res.pc.eval u4 + ((pc + 568#64) - 0x1000#64))
  have h5 : Steps im u4 2 2 u5 := symRun_reloc oneRoChkBlock (by decide) hcRC u4 hu4_pc trivial
  have hu5_pres : RegsPreserved [.x14] u4 u5 := SymState.regsPreserved rfl u4 _
  have hu5_mem : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
  have hu5_pc : u5.pc = if (flags / 2) % 2 = 1 then pc + 576#64 else pc + 460#64 := by
    simp only [u5, SymState.toState_pc, oneRoChkBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu4_7]
    rw [bv_and_2 (by omega)]
    by_cases hf2 : (flags / 2) % 2 = 1
    · simp only [hf2, ↓reduceIte, show (W 2 == 0#64) = false from rfl, Bool.false_eq_true]
      exact bv_reloc_off pc _ _ _ rfl
    · simp only [hf2, ↓reduceIte, beq_self_eq_true]
      exact bv_reloc_off pc _ _ _ rfl
  have hstepRo : ∃ u6, Steps im u5 (if (flags / 2) % 2 = 1 then 3 else 0)
      (if (flags / 2) % 2 = 1 then 3 else 0) u6 ∧
      u6.pc = pc + 460#64 ∧ u6.getReg .x19 = W (roPtr + if (flags / 2) % 2 = 1 then 8 else 0) ∧
      RegsPreserved [.x19] u5 u6 ∧
      MemEqOutside [(roPtr, roPtr + if (flags / 2) % 2 = 1 then 8 else 0)] u5 u6 ∧
      ((flags / 2) % 2 = 1 → u6.getMem (W roPtr) = 1#64) := by
    have hu5_19 : u5.getReg .x19 = W roPtr :=
      (hu5_pres .x19 (by decide)).trans ((hu4_pres .x19 (by decide)).trans ((hu3_pres .x19 (by decide)).trans hu2_x19))
    by_cases hf2 : (flags / 2) % 2 = 1
    · simp only [hf2, ↓reduceIte] at hu5_pc ⊢
      have hcR : CodeAt im (pc + 576#64) oneRoCode := CodeAt.sub hc 144 3 (by decide)
      have hu5_15 : u5.getReg .x15 = 1#64 := (hu5_pres .x15 (by decide)).trans ((hu4_pres .x15 (by decide)).trans hu3_15)
      have hoblR : oneRoBlock.res.obligs u5 := by
        have hro_hi' := hro_hi hf2
        simp only [Result.obligs, oneRoBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu5_19, BitVec.add_zero]
        exact accessValid_8 roPtr hro8 (by omega)
      let u6 := oneRoBlock.res.st.toState u5 (oneRoBlock.res.pc.eval u5 + ((pc + 576#64) - 0x1000#64))
      have h6 : Steps im u5 3 3 u6 := symRun_reloc oneRoBlock (by decide) hcR u5 hu5_pc hoblR
      refine ⟨u6, h6, ?_, ?_, SymState.regsPreserved rfl u5 _, ?_, fun _ => ?_⟩
      · simp only [u6, SymState.toState_pc, oneRoBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
      · simp only [u6, SymState.toState_getReg, oneRoBlock.res, RegFile.get, E.eval, BinOp.eval, hu5_19]
        exact bv_ofNat_add _ 8
      · refine SymState.memEqOutside u5 _ fun kv hkv a ha => ?_
        have hro_hi' := hro_hi hf2
        have hout := ha (roPtr, roPtr + 8) (List.mem_cons_self ..)
        simp only [oneRoBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl; rintro rfl
        simp only [Addr.eval, E.eval, hu5_19, BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega : roPtr < 2 ^ 64)] at hout
        omega
      · simp only [u6, SymState.toState_getMem, oneRoBlock.res, memEval, Addr.eval, E.eval,
          hu5_19, hu5_15, BitVec.add_zero, ↓reduceIte]
    · simp only [hf2, ↓reduceIte, Nat.add_zero] at hu5_pc ⊢
      exact ⟨u5, Steps.refl _, hu5_pc, hu5_19, fun _ _ => rfl, fun _ _ => rfl, False.elim⟩
  obtain ⟨u6, h6, hu6_pc, hu6_19, hu6_pres, hu6_fr, hu6_ro⟩ := hstepRo
  refine ⟨u6, Steps.of_eq (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6)
      (by omega) (by omega), hu6_pc,
    (hu6_pres .x18 (by decide)).trans ((hu5_pres .x18 (by decide)).trans hu4_18),
    hu6_19,
    (hu6_pres .x20 (by decide)).trans ((hu5_pres .x20 (by decide)).trans ((hu4_pres .x20 (by decide)).trans ((hu3_pres .x20 (by decide)).trans hu2_x20))),
    (hu6_pres .x21 (by decide)).trans ((hu5_pres .x21 (by decide)).trans ((hu4_pres .x21 (by decide)).trans ((hu3_pres .x21 (by decide)).trans hu2_x21))),
    (hu6_pres .x22 (by decide)).trans ((hu5_pres .x22 (by decide)).trans ((hu4_pres .x22 (by decide)).trans ((hu3_pres .x22 (by decide)).trans hu2_x22))),
    ?_, ?_, hu6_ro, ?_⟩
  · have hb1 : u6.getMem (W (bufAddr buf)) = u5.getMem (W (bufAddr buf)) := by
      apply hu6_fr; simp [bufAddr]; omega
    have hb2 : u4.getMem (W (bufAddr buf)) = u3.getMem (W (bufAddr buf)) := by
      apply hu4_fr; simp [bufAddr]; omega
    rw [hb1, hu5_mem, hb2, hu3_buf]
  · intro hf1
    have hpd_hi' := hpd_hi hf1
    have hp1 : u6.getMem (W pdPtr) = u5.getMem (W pdPtr) := by
      apply hu6_fr; simp; omega
    rw [hp1, hu5_mem, hu4_pd hf1]
  · intro a ha
    have h1' := ha (bufAddr buf, bufAddr buf + 8) (by simp)
    have h2' := ha (pdPtr, pdPtr + if flags % 2 = 1 then 8 else 0) (by simp)
    have h3' := ha (roPtr, roPtr + if (flags / 2) % 2 = 1 then 8 else 0) (by simp)
    exact (hu6_fr a (by simp; exact h3')).trans ((hu5_mem a).trans
      ((hu4_fr a (by simp; exact h2')).trans ((hu3_fr a (by simp; exact h1')).trans (hu2_mem a))))

/-- Dispatch one `OP_DP` (`b0 = 2, b1 = src*16+dst, b2 = widthAt w p k, b3 = b8`).
    Supports `dst < 9` (to `bufAddr dst`), `dst = 14` (to `pdPtr`), `dst = 15` (to `roPtr`). -/
private theorem exec_dp_raw {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {descAddr off pdPtr roPtr src dst w p k b8 : Nat}
    (hpc : s.pc = pc + 460#64)
    (h18 : s.getReg .x18 = W pdPtr) (h19 : s.getReg .x19 = W roPtr)
    (h20 : s.getReg .x20 = W (descAddr + off)) (h22 : s.getReg .x22 = W 0xfe0800)
    (hsrc : src < 9) (hdst : dst < 9 ∨ dst = 14 ∨ dst = 15)
    (hw : 1 < w) (hw_ge : 40 ≤ widthAt w p k) (hw_le : widthAt w p k ≤ 64)
    (hb8_lo : 6 ≤ b8) (hb8_hi : b8 ≤ 56)
    (hpd8 : pdPtr % 8 = 0) (hro8 : roPtr % 8 = 0)
    (hlim : descAddr + off + 4 ≤ MEMORY_BYTES)
    (hr0 : (s.getByte (W (descAddr + off))).zeroExtend 64 = 2#64)
    (hr1 : (s.getByte (W (descAddr + off + 1))).zeroExtend 64 = W (src * 16 + dst))
    (hr2 : (s.getByte (W (descAddr + off + 2))).zeroExtend 64 = W (widthAt w p k))
    (hr3 : (s.getByte (W (descAddr + off + 3))).zeroExtend 64 = W b8)
    (hguard : ∀ i < 64, s.getMem (W (bufAddr src - 8 * (i + 1))) = 0#64)
    (hprev : ∀ i < 8 * b8, s.getMem (W (bufAddr src + 8 * i)) = W (count w p k i))
    (hcur_ok : let cur := if dst = 14 then pdPtr else if dst = 15 then roPtr else bufAddr dst
               cur % 8 = 0 ∧ cur + 64 * b8 ≤ MEMORY_BYTES ∧
               (cur + 64 * b8 ≤ bufAddr src - 512 ∨ bufAddr src + 64 * b8 ≤ cur)) :
    let cur := if dst = 14 then pdPtr else if dst = 15 then roPtr else bufAddr dst
    let st := (if dst = 14 then 20 else if dst = 15 then 21 else 23) + dpStepCycles b8
    ∃ t, Steps im s st st t ∧ t.pc = pc + 460#64 ∧
      t.getReg .x18 = W pdPtr ∧ t.getReg .x19 = W roPtr ∧
      t.getReg .x20 = W (descAddr + off + 4) ∧ t.getReg .x21 = s.getReg .x21 ∧
      t.getReg .x22 = W 0xfe0800 ∧
      MemEqOutside [(cur, cur + 64 * b8)] s t ∧
      (∀ i < 8 * b8, t.getMem (W (cur + 8 * i)) = W (count w p (k + 1) i)) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  have hcur_mem := hcur_ok
  dsimp only at hcur_mem
  set cur := if dst = 14 then pdPtr else if dst = 15 then roPtr else bufAddr dst
  have hb1_lt : src * 16 + dst < 256 := by omega
  -- 1. Read 4 bytes (5 steps)
  obtain ⟨u1, h1, hu1_pc, hu1_5, hu1_6, hu1_7, hu1_14, hu1_pres, hu1_mem⟩ :=
    read_op_nz hc hpc h20 (by decide) (by decide) hb1_lt (by omega) (by omega) hlim hr0 hr1 hr2 hr3
  -- 2. Dispatch to DO_DP (3 steps: words 120..122)
  have hcD : CodeAt im (pc + 480#64) dispDpCode := CodeAt.sub hc 120 3 (by decide)
  let u2 := dispDpBlock.res.st.toState u1 (dispDpBlock.res.pc.eval u1 + ((pc + 480#64) - 0x1000#64))
  have h2 : Steps im u1 3 3 u2 := symRun_reloc dispDpBlock (by decide) hcD u1 hu1_pc trivial
  have hu2_pres : RegsPreserved [.x15, .x20] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u1 _ a).trans (hu1_mem a)
  have hu2_pc : u2.pc = pc + 588#64 := by
    simp only [u2, SymState.toState_pc, dispDpBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu1_5]
    exact bv_reloc_off pc _ _ _ rfl
  have hu2_20 : u2.getReg .x20 = W (descAddr + off + 4) := by
    simp only [u2, SymState.toState_getReg, dispDpBlock.res, RegFile.get, E.eval, BinOp.eval,
      (hu1_pres .x20 (by decide)).trans h20]
    exact bv_ofNat_add _ 4
  have hu2_6 : u2.getReg .x6 = W (src * 16 + dst) := (hu2_pres .x6 (by decide)).trans hu1_6
  have hu2_7 : u2.getReg .x7 = W (widthAt w p k) := (hu2_pres .x7 (by decide)).trans hu1_7
  have hu2_14 : u2.getReg .x14 = W b8 := (hu2_pres .x14 (by decide)).trans hu1_14
  have hu2_18 : u2.getReg .x18 = W pdPtr := (hu2_pres .x18 (by decide)).trans ((hu1_pres .x18 (by decide)).trans h18)
  have hu2_19 : u2.getReg .x19 = W roPtr := (hu2_pres .x19 (by decide)).trans ((hu1_pres .x19 (by decide)).trans h19)
  have hu2_21 : u2.getReg .x21 = s.getReg .x21 := (hu2_pres .x21 (by decide)).trans (hu1_pres .x21 (by decide))
  have hu2_22 : u2.getReg .x22 = W 0xfe0800 := (hu2_pres .x22 (by decide)).trans ((hu1_pres .x22 (by decide)).trans h22)
  -- 3. dpPrepHead (6 steps: words 147..152) -> computes x10 = bufAddr src, x11 = dst, branches on dst == 14
  have hcPH : CodeAt im (pc + 588#64) dpPrepHeadCode := CodeAt.sub hc 147 6 (by decide)
  let u3 := dpPrepHeadBlock.res.st.toState u2 (dpPrepHeadBlock.res.pc.eval u2 + ((pc + 588#64) - 0x1000#64))
  have h3 : Steps im u2 6 6 u3 := symRun_reloc dpPrepHeadBlock (by decide) hcPH u2 hu2_pc trivial
  have hu3_pres : RegsPreserved [.x10, .x11, .x15] u2 u3 := SymState.regsPreserved rfl u2 _
  have hu3_mem : ∀ a, u3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (hu2_mem a)
  have hsrc_calc : W 0xfe0800 + ((W (src * 16 + dst) >>> ((4#64 : Word).toNat % 64)) <<< ((12#64 : Word).toNat % 64)) =
      W (bufAddr src) := by
    rw [bv_shr_nat (sh := 4) (by decide) (by omega), show (src * 16 + dst) / 2 ^ 4 = src by omega,
      bv_shl_nat (sh := 12) (by decide) (by omega), bv_ofNat_add]
    unfold bufAddr; congr 1; omega
  have hdst_calc : (W (src * 16 + dst) &&& 15#64) = W dst := by
    rw [bv_and_15 (by omega), show (src * 16 + dst) % 16 = dst by omega]
  have hu3_10 : u3.getReg .x10 = W (bufAddr src) := by
    simp only [u3, SymState.toState_getReg, dpPrepHeadBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_6, hu2_22]
    exact hsrc_calc
  have hu3_11 : u3.getReg .x11 = W dst := by
    simp only [u3, SymState.toState_getReg, dpPrepHeadBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_6]
    exact hdst_calc
  have hu3_pc : u3.pc = if dst = 14 then pc + 632#64 else pc + 612#64 := by
    simp only [u3, SymState.toState_pc, dpPrepHeadBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu2_6, hdst_calc]
    by_cases h14 : dst = 14
    · subst h14; rw [if_pos rfl, show (W 14 == 14#64) = true from rfl, if_pos rfl]
      exact bv_reloc_off pc _ _ _ rfl
    · have hne : (W dst == 14#64) = false := by
        simp only [beq_eq_false_iff_ne]; intro e
        have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      rw [if_neg h14, hne, if_neg Bool.false_ne_true]
      exact bv_reloc_off pc _ _ _ rfl
  -- 4. Select destination into x11 and arrive at pc + 644 (DP_GO)
  have hsel : ∃ u4, Steps im u3 (if dst = 14 then 2 else if dst = 15 then 3 else 5)
      (if dst = 14 then 2 else if dst = 15 then 3 else 5) u4 ∧
      u4.pc = pc + 644#64 ∧ u4.getReg .x11 = W cur ∧
      RegsPreserved [.x11, .x15] u3 u4 ∧ ∀ a, u4.getMem a = s.getMem a := by
    rcases hdst with hlt9 | rfl | rfl
    · rw [if_neg (by omega), if_neg (by omega)]
      rw [if_neg (by omega)] at hu3_pc
      have hcur_eq : cur = bufAddr dst := by simp [cur, show dst ≠ 14 by omega, show dst ≠ 15 by omega]
      have hcP2 : CodeAt im (pc + 612#64) dpPrep2Code := CodeAt.sub hc 153 2 (by decide)
      let v1 := dpPrep2Block.res.st.toState u3 (dpPrep2Block.res.pc.eval u3 + ((pc + 612#64) - 0x1000#64))
      have hv1 : Steps im u3 2 2 v1 := symRun_reloc dpPrep2Block (by decide) hcP2 u3 hu3_pc trivial
      have hv1_pc : v1.pc = pc + 620#64 := by
        simp only [v1, SymState.toState_pc, dpPrep2Block.res, E.eval, CmpOp.eval, BinOp.eval, hu3_11]
        have hne : (W dst == 15#64) = false := by
          simp only [beq_eq_false_iff_ne]; intro e
          have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
        rw [hne, if_neg Bool.false_ne_true]; exact bv_reloc_off pc _ _ _ rfl
      have hv1_pres : RegsPreserved [.x15] u3 v1 := SymState.regsPreserved rfl u3 _
      have hv1_mem : ∀ a, v1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (hu3_mem a)
      have hcPB : CodeAt im (pc + 620#64) dpPrepBufCode := CodeAt.sub hc 155 3 (by decide)
      let v2 := dpPrepBufBlock.res.st.toState v1 (dpPrepBufBlock.res.pc.eval v1 + ((pc + 620#64) - 0x1000#64))
      have hv2 : Steps im v1 3 3 v2 := symRun_reloc dpPrepBufBlock (by decide) hcPB v1 hv1_pc trivial
      refine ⟨v2, hv1.trans hv2, ?_, ?_, ?_, fun a => (SymState.memEq_of_nil rfl v1 _ a).trans (hv1_mem a)⟩
      · simp only [v2, SymState.toState_pc, dpPrepBufBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
      · simp only [v2, SymState.toState_getReg, dpPrepBufBlock.res, RegFile.get, E.eval, BinOp.eval,
          (hv1_pres .x11 (by decide)).trans hu3_11,
          (hv1_pres .x22 (by decide)).trans ((hu3_pres .x22 (by decide)).trans hu2_22)]
        rw [bv_shl_nat (sh := 12) (by decide) (by omega), bv_ofNat_add, hcur_eq]
        unfold bufAddr; congr 1; omega
      · have hv2_pres : RegsPreserved [.x11] v1 v2 := SymState.regsPreserved rfl v1 _
        exact fun r hr => (hv2_pres r (by simp at hr ⊢; exact hr.1)).trans (hv1_pres r (by simp at hr ⊢; exact hr.2))
    · rw [if_pos rfl] at hu3_pc ⊢
      have hcur_eq : cur = pdPtr := by simp [cur]
      have hcPd : CodeAt im (pc + 632#64) dpPrepPdCode := CodeAt.sub hc 158 2 (by decide)
      let v1 := dpPrepPdBlock.res.st.toState u3 (dpPrepPdBlock.res.pc.eval u3 + ((pc + 632#64) - 0x1000#64))
      have hv1 : Steps im u3 2 2 v1 := symRun_reloc dpPrepPdBlock (by decide) hcPd u3 hu3_pc trivial
      refine ⟨v1, hv1, ?_, ?_, ?_, fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (hu3_mem a)⟩
      · simp only [v1, SymState.toState_pc, dpPrepPdBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
      · simp only [v1, SymState.toState_getReg, dpPrepPdBlock.res, RegFile.get, E.eval, BinOp.eval,
          (hu3_pres .x18 (by decide)).trans hu2_18, BitVec.add_zero, hcur_eq]
      · exact fun r hr => SymState.regsPreserved rfl u3 _ r (by simp at hr ⊢; tauto)
    · rw [if_neg (by decide), if_pos rfl]
      rw [if_neg (by decide)] at hu3_pc
      have hcur_eq : cur = roPtr := by simp [cur]
      have hcP2 : CodeAt im (pc + 612#64) dpPrep2Code := CodeAt.sub hc 153 2 (by decide)
      let v1 := dpPrep2Block.res.st.toState u3 (dpPrep2Block.res.pc.eval u3 + ((pc + 612#64) - 0x1000#64))
      have hv1 : Steps im u3 2 2 v1 := symRun_reloc dpPrep2Block (by decide) hcP2 u3 hu3_pc trivial
      have hv1_pc : v1.pc = pc + 640#64 := by
        simp only [v1, SymState.toState_pc, dpPrep2Block.res, E.eval, CmpOp.eval, BinOp.eval, hu3_11]
        exact bv_reloc_off pc _ _ _ rfl
      have hv1_pres : RegsPreserved [.x15] u3 v1 := SymState.regsPreserved rfl u3 _
      have hv1_mem : ∀ a, v1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (hu3_mem a)
      have hcPR : CodeAt im (pc + 640#64) dpPrepRoCode := CodeAt.sub hc 160 1 (by decide)
      let v2 := dpPrepRoBlock.res.st.toState v1 (dpPrepRoBlock.res.pc.eval v1 + ((pc + 640#64) - 0x1000#64))
      have hv2 : Steps im v1 1 1 v2 := symRun_reloc dpPrepRoBlock (by decide) hcPR v1 hv1_pc trivial
      refine ⟨v2, hv1.trans hv2, ?_, ?_, ?_, fun a => (SymState.memEq_of_nil rfl v1 _ a).trans (hv1_mem a)⟩
      · simp only [v2, SymState.toState_pc, dpPrepRoBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
      · simp only [v2, SymState.toState_getReg, dpPrepRoBlock.res, RegFile.get, E.eval, BinOp.eval,
          (hv1_pres .x19 (by decide)).trans ((hu3_pres .x19 (by decide)).trans hu2_19), BitVec.add_zero, hcur_eq]
      · have hv2_pres : RegsPreserved [.x11] v1 v2 := SymState.regsPreserved rfl v1 _
        exact fun r hr => (hv2_pres r (by simp at hr ⊢; exact hr.1)).trans (hv1_pres r (by simp at hr ⊢; exact hr.2))
  obtain ⟨u4, h4, hu4_pc, hu4_11, hu4_pres, hu4_mem⟩ := hsel
  -- 5. DP_GO (2 steps: words 161..162) + jal x1, DP_STEP (1 step: word 163) + dpStep_run + j DISP_LP (1 step: word 164)
  have hcG : CodeAt im (pc + 644#64) dpGoCode := CodeAt.sub hc 161 2 (by decide)
  let u5 := dpGoBlock.res.st.toState u4 (dpGoBlock.res.pc.eval u4 + ((pc + 644#64) - 0x1000#64))
  have h5 : Steps im u4 2 2 u5 := symRun_reloc dpGoBlock (by decide) hcG u4 hu4_pc trivial
  have hu5_pres : RegsPreserved [.x12, .x13] u4 u5 := SymState.regsPreserved rfl u4 _
  have hu5_mem : ∀ a, u5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u4 _ a).trans (hu4_mem a)
  have hu5_pc : u5.pc = pc + 652#64 := by
    simp only [u5, SymState.toState_pc, dpGoBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu5_12 : u5.getReg .x12 = W (8 * widthAt w p k) := by
    simp only [u5, SymState.toState_getReg, dpGoBlock.res, RegFile.get, E.eval, BinOp.eval,
      (hu4_pres .x7 (by decide)).trans ((hu3_pres .x7 (by decide)).trans hu2_7)]
    rw [bv_shl_nat (sh := 3) (by decide) (by omega)]; congr 1; omega
  have hu5_13 : u5.getReg .x13 = W b8 := by
    simp only [u5, SymState.toState_getReg, dpGoBlock.res, RegFile.get, E.eval, BinOp.eval,
      (hu4_pres .x14 (by decide)).trans ((hu3_pres .x14 (by decide)).trans hu2_14), BitVec.add_zero]
  have h6 := step_jal_dp hc 163 0xdf1ff0ef#32 rfl (BitVec.ofNat 21 (2 ^ 21 - 528)) rfl hu5_pc
    (show pc + W (4 * 163) + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 528)) = pc + 124#64 by
      rw [BitVec.add_assoc]; congr 1)
  set u6 := (u5.setReg .x1 (pc + W 656)).setPC (pc + 124#64)
  have hu6_reg : ∀ r, r ≠ .x1 → u6.getReg r = u5.getReg r := fun r hr => by
    simp only [u6, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
  have hpc_al : (pc + W 656) &&& ~~~1#64 = pc + 656#64 := by
    have h4pc : pc.toNat % 4 = 0 := hc.2.1
    exact bv_even_and_not1 (pc + W 656) (by rw [BitVec.toNat_add, show (W 656).toNat = 656 from rfl]; omega)
  obtain ⟨u7, h7, hu7_pc, hu7_pres, hu7_fr, hu7_wr⟩ :=
    dpStep_run hc hw hw_ge hw_le hb8_lo (rfl : u6.pc = pc + 124#64)
      ((hu6_reg .x10 (by decide)).trans ((hu5_pres .x10 (by decide)).trans ((hu4_pres .x10 (by decide)).trans hu3_10)))
      ((hu6_reg .x11 (by decide)).trans ((hu5_pres .x11 (by decide)).trans hu4_11))
      ((hu6_reg .x12 (by decide)).trans hu5_12)
      ((hu6_reg .x13 (by decide)).trans hu5_13)
      (by unfold bufAddr; omega) (by unfold bufAddr; omega) hcur_mem.1
      (by unfold bufAddr; omega) hcur_mem.2.1 hcur_mem.2.2
      (fun i hi => (hu5_mem _).trans (hguard i hi)) (fun i hi => (hu5_mem _).trans (hprev i hi))
  have hu7_pc' : u7.pc = pc + 656#64 := by
    rw [hu7_pc, show u6.getReg .x1 = pc + W 656 by simp only [u6, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide), hpc_al]
  have hcB : CodeAt im (pc + 656#64) dpBackCode := CodeAt.sub hc 164 1 (by decide)
  let u8 := dpBackBlock.res.st.toState u7 (dpBackBlock.res.pc.eval u7 + ((pc + 656#64) - 0x1000#64))
  have h8 : Steps im u7 1 1 u8 := symRun_reloc dpBackBlock (by decide) hcB u7 hu7_pc' trivial
  have hu8_pres0 : RegsPreserved [] u7 u8 := SymState.regsPreserved rfl u7 _
  have hu8_pres : ∀ r, u8.getReg r = u7.getReg r := fun r => hu8_pres0 r (by simp)
  have hu8_mem : ∀ a, u8.getMem a = u7.getMem a := SymState.memEq_of_nil rfl u7 _
  have hu7_keep : ∀ r, r ∈ [.x18, .x19, .x20, .x21, .x22] → u7.getReg r = u2.getReg r := by
    intro r hr
    have h1' : r ∉ ([.x5, .x6, .x7, .x10, .x11, .x13, .x28] : List Reg) := by
      simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    have h2' : r ≠ .x1 := by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    have h3' : r ∉ ([.x12, .x13] : List Reg) := by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    have h4' : r ∉ ([.x11, .x15] : List Reg) := by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    have h5' : r ∉ ([.x10, .x11, .x15] : List Reg) := by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hu7_pres r h1').trans ((hu6_reg r h2').trans ((hu5_pres r h3').trans ((hu4_pres r h4').trans (hu3_pres r h5'))))
  refine ⟨u8, Steps.of_eq (((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8)
      (by split_ifs <;> omega) (by split_ifs <;> omega),
    by simp only [u8, SymState.toState_pc, dpBackBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl,
    (hu8_pres .x18).trans ((hu7_keep .x18 (by simp)).trans hu2_18),
    (hu8_pres .x19).trans ((hu7_keep .x19 (by simp)).trans hu2_19),
    (hu8_pres .x20).trans ((hu7_keep .x20 (by simp)).trans hu2_20),
    (hu8_pres .x21).trans ((hu7_keep .x21 (by simp)).trans hu2_21),
    (hu8_pres .x22).trans ((hu7_keep .x22 (by simp)).trans hu2_22),
    fun a ha => (hu8_mem a).trans ((hu7_fr a ha).trans (hu5_mem a)),
    fun i hi => (hu8_mem _).trans (hu7_wr i hi)⟩

/-- Dispatch one `OP_CP` (`b0 = 3, b1 = sel*16+buf, b2 = n%256, b3 = n/256`). -/
private theorem exec_cp_raw {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {descAddr off pdPtr roPtr sel buf n : Nat}
    (hpc : s.pc = pc + 460#64)
    (h18 : s.getReg .x18 = W pdPtr) (h19 : s.getReg .x19 = W roPtr)
    (h20 : s.getReg .x20 = W (descAddr + off)) (h22 : s.getReg .x22 = W 0xfe0800)
    (hsel : sel < 2) (hbuf : buf < 9) (hn : n ≤ 448)
    (hpd8 : pdPtr % 8 = 0) (hpd_lo : 0xfea4e0 ≤ pdPtr) (hpd_hi : sel = 0 → pdPtr + 8 * n ≤ 0xff2568)
    (hro8 : roPtr % 8 = 0) (hro_lo : 0xff4a40 ≤ roPtr) (hro_hi : sel = 1 → roPtr + 8 * n ≤ 0xffcf90)
    (hlim : descAddr + off + 4 ≤ MEMORY_BYTES)
    (hr0 : (s.getByte (W (descAddr + off))).zeroExtend 64 = 3#64)
    (hr1 : (s.getByte (W (descAddr + off + 1))).zeroExtend 64 = W (sel * 16 + buf))
    (hr2 : (s.getByte (W (descAddr + off + 2))).zeroExtend 64 = W (n % 256))
    (hr3 : (s.getByte (W (descAddr + off + 3))).zeroExtend 64 = W (n / 256)) :
    let dst := if sel = 0 then pdPtr else roPtr
    ∃ t, Steps im s (21 + copySteps n) (21 + copySteps n) t ∧ t.pc = pc + 460#64 ∧
      t.getReg .x18 = W (pdPtr + if sel = 0 then 8 * n else 0) ∧
      t.getReg .x19 = W (roPtr + if sel = 0 then 0 else 8 * n) ∧
      t.getReg .x20 = W (descAddr + off + 4) ∧ t.getReg .x21 = s.getReg .x21 ∧
      t.getReg .x22 = W 0xfe0800 ∧
      MemEqOutside [(dst, dst + 8 * n)] s t ∧
      (∀ i < n, t.getMem (W (dst + 8 * i)) = s.getMem (W (bufAddr buf + 8 * i))) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨u1, h1, hu1_pc, hu1_5, hu1_6, hu1_7, hu1_14, hu1_pres, hu1_mem⟩ :=
    read_op_nz hc hpc h20 (by decide) (by decide) (by omega) (by omega) (by omega) hlim hr0 hr1 hr2 hr3
  obtain ⟨d1, hd1, hd1_pc, hd1_20, hd1_pres, hd1_mem⟩ := disp_step_dp hc hu1_pc hu1_5 (by decide) (by decide)
  obtain ⟨u2, hd2, hu2_pc, hd2_pres, hd2_mem⟩ := disp_step_cp hc hd1_pc ((hd1_pres .x5 (by decide)).trans hu1_5) (by decide)
  rw [if_pos rfl] at hu2_pc
  have h2 : Steps im u1 5 5 u2 := hd1.trans hd2
  have hu2_pres : RegsPreserved [.x15, .x20] u1 u2 := fun r hr =>
    (hd2_pres r (by simp at hr ⊢; tauto)).trans (hd1_pres r hr)
  have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => (hd2_mem a).trans ((hd1_mem a).trans (hu1_mem a))
  have hu2_20 : u2.getReg .x20 = W (descAddr + off + 4) := by
    rw [hd2_pres .x20 (by decide), hd1_20, hu1_pres .x20 (by decide), h20]; exact bv_ofNat_add _ 4
  have hu2_6 : u2.getReg .x6 = W (sel * 16 + buf) := (hu2_pres .x6 (by decide)).trans hu1_6
  have hu2_7 : u2.getReg .x7 = W (n % 256) := (hu2_pres .x7 (by decide)).trans hu1_7
  have hu2_14 : u2.getReg .x14 = W (n / 256) := (hu2_pres .x14 (by decide)).trans hu1_14
  have hu2_18 : u2.getReg .x18 = W pdPtr := (hu2_pres .x18 (by decide)).trans ((hu1_pres .x18 (by decide)).trans h18)
  have hu2_19 : u2.getReg .x19 = W roPtr := (hu2_pres .x19 (by decide)).trans ((hu1_pres .x19 (by decide)).trans h19)
  have hu2_21 : u2.getReg .x21 = s.getReg .x21 := (hu2_pres .x21 (by decide)).trans (hu1_pres .x21 (by decide))
  have hu2_22 : u2.getReg .x22 = W 0xfe0800 := (hu2_pres .x22 (by decide)).trans ((hu1_pres .x22 (by decide)).trans h22)
  have hcC : CodeAt im (pc + 660#64) cpDispCode := CodeAt.sub hc 165 7 (by decide)
  let u3 := cpDispBlock.res.st.toState u2 (cpDispBlock.res.pc.eval u2 + ((pc + 660#64) - 0x1000#64))
  have h3 : Steps im u2 7 7 u3 := symRun_reloc cpDispBlock (by decide) hcC u2 hu2_pc trivial
  have hu3_pres : RegsPreserved [.x6, .x10, .x12, .x14] u2 u3 := SymState.regsPreserved rfl u2 _
  have hu3_mem : ∀ a, u3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (hu2_mem a)
  have hu3_10 : u3.getReg .x10 = W (bufAddr buf) := by
    simp only [u3, SymState.toState_getReg, cpDispBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_6, hu2_22]
    rw [bv_and_15 (by omega), show (sel * 16 + buf) % 16 = buf by omega,
      bv_shl_nat (sh := 12) (by decide) (by omega), bv_ofNat_add]
    unfold bufAddr; congr 1; omega
  have hu3_12 : u3.getReg .x12 = W n := by
    simp only [u3, SymState.toState_getReg, cpDispBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_7, hu2_14]
    rw [bv_shl_nat (sh := 8) (by decide) (by omega), bv_ofNat_add]; congr 1; omega
  have hsel_shr : W (sel * 16 + buf) >>> ((4#64 : Word).toNat % 64) = W sel := by
    rw [bv_shr_nat (sh := 4) (by decide) (by omega)]; congr 1; omega
  have hpc_al (k : Nat) (hk : k % 4 = 0) (hk2 : k < 2 ^ 64) : (pc + W k) &&& ~~~1#64 = pc + W k := by
    have h4pc : pc.toNat % 4 = 0 := hc.2.1
    exact bv_even_and_not1 (pc + W k) (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hk2]; omega)
  rcases (by omega : sel = 0 ∨ sel = 1) with rfl | rfl
  · -- sel = 0 -> PD
    have hu3_pc : u3.pc = pc + 688#64 := by
      simp only [u3, SymState.toState_pc, cpDispBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu2_6, hsel_shr]
      exact bv_reloc_off pc _ _ _ rfl
    have hcS : CodeAt im (pc + 688#64) cpPdSetCode := CodeAt.sub hc 172 1 (by decide)
    let u4 := cpPdSetBlock.res.st.toState u3 (cpPdSetBlock.res.pc.eval u3 + ((pc + 688#64) - 0x1000#64))
    have h4 : Steps im u3 1 1 u4 := symRun_reloc cpPdSetBlock (by decide) hcS u3 hu3_pc trivial
    have hu4_pres : RegsPreserved [.x11] u3 u4 := SymState.regsPreserved rfl u3 _
    have hu4_mem : ∀ a, u4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (hu3_mem a)
    have hu4_pc : u4.pc = pc + 692#64 := by
      simp only [u4, SymState.toState_pc, cpPdSetBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
    have hu4_11 : u4.getReg .x11 = W pdPtr := by
      simp only [u4, SymState.toState_getReg, cpPdSetBlock.res, RegFile.get, E.eval, BinOp.eval,
        (hu3_pres .x18 (by decide)).trans hu2_18, BitVec.add_zero]
    have h5 := step_jal_dp hc 173 0xd4dff0ef#32 rfl (BitVec.ofNat 21 (2 ^ 21 - 692)) rfl hu4_pc
      (show pc + W (4 * 173) + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 692)) = pc by
        rw [BitVec.add_assoc, show W (4 * 173) + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 692)) = 0#64 by decide,
          BitVec.add_zero])
    set u5 := (u4.setReg .x1 (pc + W 696)).setPC pc
    have hu5_reg : ∀ r, r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hr => by
      simp only [u5, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
    obtain ⟨u6, h6, hu6_pc, _, hu6_11, hu6_pres, hu6_fr, hu6_cp⟩ :=
      copyLoop_run hc (rfl : u5.pc = pc)
        ((hu5_reg .x10 (by decide)).trans ((hu4_pres .x10 (by decide)).trans hu3_10))
        ((hu5_reg .x11 (by decide)).trans hu4_11)
        ((hu5_reg .x12 (by decide)).trans ((hu4_pres .x12 (by decide)).trans hu3_12))
        (by unfold bufAddr; omega) hpd8 (by unfold bufAddr; omega) (by have := hpd_hi rfl; omega) (Or.inr (by unfold bufAddr; omega))
    have hu6_pc' : u6.pc = pc + 696#64 := by
      rw [hu6_pc, show u5.getReg .x1 = pc + W 696 by simp only [u5, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide), hpc_al 696 (by decide) (by decide)]
    have hcE : CodeAt im (pc + 696#64) cpPdEndCode := CodeAt.sub hc 174 2 (by decide)
    let u7 := cpPdEndBlock.res.st.toState u6 (cpPdEndBlock.res.pc.eval u6 + ((pc + 696#64) - 0x1000#64))
    have h7 : Steps im u6 2 2 u7 := symRun_reloc cpPdEndBlock (by decide) hcE u6 hu6_pc' trivial
    have hu7_pres : RegsPreserved [.x18] u6 u7 := SymState.regsPreserved rfl u6 _
    have hu7_mem : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil rfl u6 _
    have hu6_keep : ∀ r, r ∈ [.x19, .x20, .x21, .x22] → u6.getReg r = u2.getReg r := by
      intro r hr
      have h1' : r ∉ ([.x6, .x10, .x11, .x12, .x28] : List Reg) := by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> decide
      have h2' : r ≠ .x1 := by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide
      have h3' : r ∉ ([.x11] : List Reg) := by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> decide
      have h4' : r ∉ ([.x6, .x10, .x12, .x14] : List Reg) := by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> decide
      exact (hu6_pres r h1').trans ((hu5_reg r h2').trans ((hu4_pres r h3').trans (hu3_pres r h4')))
    refine ⟨u7, Steps.of_eq ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7)
        (by omega) (by omega),
      by simp only [u7, SymState.toState_pc, cpPdEndBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl,
      by simp only [u7, SymState.toState_getReg, cpPdEndBlock.res, RegFile.get, E.eval, BinOp.eval, hu6_11, BitVec.add_zero, ↓reduceIte],
      by simpa using (hu7_pres .x19 (by decide)).trans ((hu6_keep .x19 (by simp)).trans hu2_19),
      (hu7_pres .x20 (by decide)).trans ((hu6_keep .x20 (by simp)).trans hu2_20),
      (hu7_pres .x21 (by decide)).trans ((hu6_keep .x21 (by simp)).trans hu2_21),
      (hu7_pres .x22 (by decide)).trans ((hu6_keep .x22 (by simp)).trans hu2_22),
      fun a ha => (hu7_mem a).trans ((hu6_fr a ha).trans (hu4_mem a)),
      fun i hi => (hu7_mem _).trans ((hu6_cp i hi).trans (hu4_mem _))⟩
  · -- sel = 1 -> RO
    have hu3_pc : u3.pc = pc + 704#64 := by
      simp only [u3, SymState.toState_pc, cpDispBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu2_6, hsel_shr]
      exact bv_reloc_off pc _ _ _ rfl
    have hcS : CodeAt im (pc + 704#64) cpRoSetCode := CodeAt.sub hc 176 1 (by decide)
    let u4 := cpRoSetBlock.res.st.toState u3 (cpRoSetBlock.res.pc.eval u3 + ((pc + 704#64) - 0x1000#64))
    have h4 : Steps im u3 1 1 u4 := symRun_reloc cpRoSetBlock (by decide) hcS u3 hu3_pc trivial
    have hu4_pres : RegsPreserved [.x11] u3 u4 := SymState.regsPreserved rfl u3 _
    have hu4_mem : ∀ a, u4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u3 _ a).trans (hu3_mem a)
    have hu4_pc : u4.pc = pc + 708#64 := by
      simp only [u4, SymState.toState_pc, cpRoSetBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
    have hu4_11 : u4.getReg .x11 = W roPtr := by
      simp only [u4, SymState.toState_getReg, cpRoSetBlock.res, RegFile.get, E.eval, BinOp.eval,
        (hu3_pres .x19 (by decide)).trans hu2_19, BitVec.add_zero]
    have h5 := step_jal_dp hc 177 0xd3dff0ef#32 rfl (BitVec.ofNat 21 (2 ^ 21 - 708)) rfl hu4_pc
      (show pc + W (4 * 177) + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 708)) = pc by
        rw [BitVec.add_assoc, show W (4 * 177) + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 708)) = 0#64 by decide,
          BitVec.add_zero])
    set u5 := (u4.setReg .x1 (pc + W 712)).setPC pc
    have hu5_reg : ∀ r, r ≠ .x1 → u5.getReg r = u4.getReg r := fun r hr => by
      simp only [u5, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ hr.symm
    obtain ⟨u6, h6, hu6_pc, _, hu6_11, hu6_pres, hu6_fr, hu6_cp⟩ :=
      copyLoop_run hc (rfl : u5.pc = pc)
        ((hu5_reg .x10 (by decide)).trans ((hu4_pres .x10 (by decide)).trans hu3_10))
        ((hu5_reg .x11 (by decide)).trans hu4_11)
        ((hu5_reg .x12 (by decide)).trans ((hu4_pres .x12 (by decide)).trans hu3_12))
        (by unfold bufAddr; omega) hro8 (by unfold bufAddr; omega) (by have := hro_hi rfl; omega) (Or.inr (by unfold bufAddr; omega))
    have hu6_pc' : u6.pc = pc + 712#64 := by
      rw [hu6_pc, show u5.getReg .x1 = pc + W 712 by simp only [u5, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide), hpc_al 712 (by decide) (by decide)]
    have hcE : CodeAt im (pc + 712#64) cpRoEndCode := CodeAt.sub hc 178 2 (by decide)
    let u7 := cpRoEndBlock.res.st.toState u6 (cpRoEndBlock.res.pc.eval u6 + ((pc + 712#64) - 0x1000#64))
    have h7 : Steps im u6 2 2 u7 := symRun_reloc cpRoEndBlock (by decide) hcE u6 hu6_pc' trivial
    have hu7_pres : RegsPreserved [.x19] u6 u7 := SymState.regsPreserved rfl u6 _
    have hu7_mem : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil rfl u6 _
    have hu6_keep : ∀ r, r ∈ [.x18, .x20, .x21, .x22] → u6.getReg r = u2.getReg r := by
      intro r hr
      have h1' : r ∉ ([.x6, .x10, .x11, .x12, .x28] : List Reg) := by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> decide
      have h2' : r ≠ .x1 := by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> decide
      have h3' : r ∉ ([.x11] : List Reg) := by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> decide
      have h4' : r ∉ ([.x6, .x10, .x12, .x14] : List Reg) := by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> decide
      exact (hu6_pres r h1').trans ((hu5_reg r h2').trans ((hu4_pres r h3').trans (hu3_pres r h4')))
    refine ⟨u7, Steps.of_eq ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7)
        (by omega) (by omega),
      by simp only [u7, SymState.toState_pc, cpRoEndBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl,
      by simpa using (hu7_pres .x18 (by decide)).trans ((hu6_keep .x18 (by simp)).trans hu2_18),
      by simp only [u7, SymState.toState_getReg, cpRoEndBlock.res, RegFile.get, E.eval, BinOp.eval, hu6_11, BitVec.add_zero, show (1 = 0) ↔ False by decide, ↓reduceIte],
      (hu7_pres .x20 (by decide)).trans ((hu6_keep .x20 (by simp)).trans hu2_20),
      (hu7_pres .x21 (by decide)).trans ((hu6_keep .x21 (by simp)).trans hu2_21),
      (hu7_pres .x22 (by decide)).trans ((hu6_keep .x22 (by simp)).trans hu2_22),
      fun a ha => (hu7_mem a).trans ((hu6_fr a ha).trans (hu4_mem a)),
      fun i hi => (hu7_mem _).trans ((hu6_cp i hi).trans (hu4_mem _))⟩

/-- Dispatch one `OP_MIR` (`b0 = 4, b1 = startIdx, b2 = 0, b3 = 0`). -/
private theorem exec_mir_raw {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {descAddr off pdPtr roPtr startIdx : Nat}
    (hpc : s.pc = pc + 460#64)
    (h18 : s.getReg .x18 = W pdPtr) (h19 : s.getReg .x19 = W roPtr)
    (h20 : s.getReg .x20 = W (descAddr + off)) (h22 : s.getReg .x22 = W 0xfe0800)
    (hsi_lo : 4 ≤ startIdx) (hsi_hi : startIdx < 256)
    (hpd8 : pdPtr % 8 = 0) (hpd_lo : 0xfea4e0 ≤ pdPtr) (hpd_hi : pdPtr + 8 * 449 ≤ 0xff2568)
    (hlim : descAddr + off + 4 ≤ MEMORY_BYTES)
    (hr0 : (s.getByte (W (descAddr + off))).zeroExtend 64 = 4#64)
    (hr1 : (s.getByte (W (descAddr + off + 1))).zeroExtend 64 = W startIdx)
    (hr2 : (s.getByte (W (descAddr + off + 2))).zeroExtend 64 = 0#64)
    (hr3 : (s.getByte (W (descAddr + off + 3))).zeroExtend 64 = 0#64) :
    ∃ t, Steps im s 52 52 t ∧ t.pc = pc + 460#64 ∧
      t.getReg .x18 = W (pdPtr + 8 * 449) ∧ t.getReg .x19 = W roPtr ∧
      t.getReg .x20 = W (descAddr + off + 4) ∧ t.getReg .x21 = s.getReg .x21 ∧
      t.getReg .x22 = W 0xfe0800 ∧
      MemEqOutside [(pdPtr + 8 * 444, pdPtr + 8 * 449)] s t ∧
      (∀ j < 5, t.getMem (W (pdPtr + 8 * (444 + j))) = s.getMem (W (pdPtr + 8 * (startIdx - j)))) := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨u1, h1, hu1_pc, hu1_5, hu1_6, _, _, hu1_pres, hu1_mem⟩ :=
    read_op_nz hc hpc h20 (by decide) (by decide) hsi_hi (by decide) (by decide) hlim hr0 hr1 hr2 hr3
  obtain ⟨d1, hd1, hd1_pc, hd1_20, hd1_pres, hd1_mem⟩ := disp_step_dp hc hu1_pc hu1_5 (by decide) (by decide)
  obtain ⟨d2, hd2, hd2_pc, hd2_pres, hd2_mem⟩ := disp_step_cp hc hd1_pc ((hd1_pres .x5 (by decide)).trans hu1_5) (by decide)
  rw [if_neg (by decide)] at hd2_pc
  obtain ⟨d3, hd3, hd3_pc, hd3_pres, hd3_mem⟩ := disp_step_one hc hd2_pc ((hd2_pres .x5 (by decide)).trans ((hd1_pres .x5 (by decide)).trans hu1_5)) (by decide)
  rw [if_neg (by decide)] at hd3_pc
  obtain ⟨u2, hd4, hu2_pc, hd4_pres, hd4_mem⟩ := disp_step_mir hc hd3_pc ((hd3_pres .x5 (by decide)).trans ((hd2_pres .x5 (by decide)).trans ((hd1_pres .x5 (by decide)).trans hu1_5))) (by decide)
  rw [if_pos rfl] at hu2_pc
  have h2 : Steps im u1 9 9 u2 := ((hd1.trans hd2).trans hd3).trans hd4
  have hu2_pres : RegsPreserved [.x15, .x20] u1 u2 := fun r hr =>
    (hd4_pres r (by simp at hr ⊢; tauto)).trans ((hd3_pres r (by simp at hr ⊢; tauto)).trans
      ((hd2_pres r (by simp at hr ⊢; tauto)).trans (hd1_pres r hr)))
  have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a =>
    (hd4_mem a).trans ((hd3_mem a).trans ((hd2_mem a).trans ((hd1_mem a).trans (hu1_mem a))))
  have hu2_20 : u2.getReg .x20 = W (descAddr + off + 4) := by
    rw [hd4_pres .x20 (by decide), hd3_pres .x20 (by decide), hd2_pres .x20 (by decide), hd1_20,
      hu1_pres .x20 (by decide), h20]; exact bv_ofNat_add _ 4
  have hu2_6 : u2.getReg .x6 = W startIdx := (hu2_pres .x6 (by decide)).trans hu1_6
  have hu2_18 : u2.getReg .x18 = W pdPtr := (hu2_pres .x18 (by decide)).trans ((hu1_pres .x18 (by decide)).trans h18)
  have hu2_19 : u2.getReg .x19 = W roPtr := (hu2_pres .x19 (by decide)).trans ((hu1_pres .x19 (by decide)).trans h19)
  have hu2_21 : u2.getReg .x21 = s.getReg .x21 := (hu2_pres .x21 (by decide)).trans (hu1_pres .x21 (by decide))
  have hu2_22 : u2.getReg .x22 = W 0xfe0800 := (hu2_pres .x22 (by decide)).trans ((hu1_pres .x22 (by decide)).trans h22)
  -- mirInit (6 steps: words 180..185)
  have hcI : CodeAt im (pc + 720#64) mirInitCode := CodeAt.sub hc 180 6 (by decide)
  let u3 := mirInitBlock.res.st.toState u2 (mirInitBlock.res.pc.eval u2 + ((pc + 720#64) - 0x1000#64))
  have h3 : Steps im u2 6 6 u3 := symRun_reloc mirInitBlock (by decide) hcI u2 hu2_pc trivial
  have hu3_pres : RegsPreserved [.x6, .x7, .x14, .x15] u2 u3 := SymState.regsPreserved rfl u2 _
  have hu3_mem : ∀ a, u3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (hu2_mem a)
  have hu3_pc : u3.pc = pc + 744#64 := by
    simp only [u3, SymState.toState_pc, mirInitBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu3_6 : u3.getReg .x6 = W (pdPtr + 8 * startIdx) := by
    simp only [u3, SymState.toState_getReg, mirInitBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_6, hu2_18]
    rw [bv_shl_nat (sh := 3) (by decide) (by omega), bv_ofNat_add]; congr 1; omega
  have hu3_7 : u3.getReg .x7 = W (pdPtr + 8 * 444) := by
    simp only [u3, SymState.toState_getReg, mirInitBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_18]
    rw [bv_ofNat_add]
  have hu3_14 : u3.getReg .x14 = W 5 := by
    simp only [u3, SymState.toState_getReg, mirInitBlock.res, RegFile.get, E.eval]
  -- 5-iteration mirror loop (30 steps)
  have hmirLp : ∀ (m j : Nat) (v : MachineState), 1 ≤ m → j + m = 5 →
      v.pc = pc + 744#64 →
      v.getReg .x6 = W (pdPtr + 8 * (startIdx - j)) →
      v.getReg .x7 = W (pdPtr + 8 * (444 + j)) →
      v.getReg .x14 = W m →
      ∃ w, Steps im v (6 * m) (6 * m) w ∧ w.pc = pc + 768#64 ∧
        w.getReg .x7 = W (pdPtr + 8 * 449) ∧
        RegsPreserved [.x6, .x7, .x14, .x28] v w ∧
        MemEqOutside [(pdPtr + 8 * (444 + j), pdPtr + 8 * 449)] v w ∧
        (∀ r < m, w.getMem (W (pdPtr + 8 * (444 + j + r))) = v.getMem (W (pdPtr + 8 * (startIdx - (j + r))))) := by
    intro m; induction m with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro j v _ hsum vpc v6 v7 v14
      have hcL : CodeAt im (pc + 744#64) mirLpCode := CodeAt.sub hc 186 6 (by decide)
      have hoblL : mirLpBlock.res.obligs v := by
        simp only [Result.obligs, mirLpBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v6, v7, BitVec.add_zero]
        exact ⟨accessValid_8 _ (by omega) (by omega), accessValid_8 _ (by omega) (by omega)⟩
      let v' := mirLpBlock.res.st.toState v (mirLpBlock.res.pc.eval v + ((pc + 744#64) - 0x1000#64))
      have hv' : Steps im v 6 6 v' := symRun_reloc mirLpBlock (by decide) hcL v vpc hoblL
      have hv'_pres : RegsPreserved [.x6, .x7, .x14, .x28] v v' := SymState.regsPreserved rfl v _
      have hv'_7 : v'.getReg .x7 = W (pdPtr + 8 * (444 + (j + 1))) := by
        simp only [v', SymState.toState_getReg, mirLpBlock.res, RegFile.get, E.eval, BinOp.eval, v7]
        rw [bv_ofNat_add]; congr 1
      have hv'_14 : v'.getReg .x14 = W r := by
        simp only [v', SymState.toState_getReg, mirLpBlock.res, RegFile.get, E.eval, BinOp.eval, v14]
        exact bv_add_neg1 (by omega) (by omega)
      have hv'_pc : v'.pc = if r = 0 then pc + 768#64 else pc + 744#64 := by
        simp only [v', SymState.toState_pc, mirLpBlock.res, E.eval, CmpOp.eval, BinOp.eval, v14]
        rw [bv_add_neg1 (by omega) (by omega), show r + 1 - 1 = r by omega, bv_bne_zero_iff (by omega)]
        by_cases hr0' : r = 0
        · subst hr0'; simp only [↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]
          exact bv_reloc_off pc _ _ _ rfl
        · rw [if_neg hr0', if_pos (by simp [hr0'])]; exact bv_reloc_off pc _ _ _ rfl
      have hv'_fr : MemEqOutside [(pdPtr + 8 * (444 + j), pdPtr + 8 * (444 + j + 1))] v v' := by
        refine SymState.memEqOutside v _ fun kv hkv a ha => ?_
        have hout := ha (pdPtr + 8 * (444 + j), pdPtr + 8 * (444 + j + 1)) (List.mem_cons_self ..)
        simp only [mirLpBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl; rintro rfl
        simp only [Addr.eval, E.eval, v7, BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega : pdPtr + 8 * (444 + j) < 2 ^ 64)] at hout; omega
      have hv'_wr : v'.getMem (W (pdPtr + 8 * (444 + j))) = v.getMem (W (pdPtr + 8 * (startIdx - j))) := by
        simp only [v', SymState.toState_getMem, mirLpBlock.res, memEval, Addr.eval, E.eval, v6, v7,
          BitVec.add_zero, ↓reduceIte]
      by_cases hr0' : r = 0
      · subst hr0'; rw [if_pos rfl] at hv'_pc
        refine ⟨v', hv', hv'_pc, by rw [hv'_7]; congr 1; omega, hv'_pres,
          by simpa [show 444 + j + 1 = 449 by omega] using hv'_fr, fun q hq => ?_⟩
        obtain rfl : q = 0 := by omega
        simpa using hv'_wr
      · rw [if_neg hr0'] at hv'_pc
        have hv'_6 : v'.getReg .x6 = W (pdPtr + 8 * (startIdx - (j + 1))) := by
          simp only [v', SymState.toState_getReg, mirLpBlock.res, RegFile.get, E.eval, BinOp.eval, v6]
          have h := bv_add_neg (n := pdPtr + 8 * (startIdx - j)) (k := 8) (by omega) (by omega) 0xfffffffffffffff8#64 (by decide)
          rw [h]; congr 1; omega
        obtain ⟨w, hw', hw_pc, hw_7, hw_pres, hw_fr, hw_wr⟩ :=
          ih (j + 1) v' (by omega) (by omega) hv'_pc hv'_6 hv'_7 hv'_14
        refine ⟨w, Steps.of_eq (hv'.trans hw') (by omega) (by omega), hw_pc, hw_7,
          hv'_pres.trans hw_pres (fun _ h => h) (fun _ h => h), ?_, ?_⟩
        · intro a ha
          have hout := ha (pdPtr + 8 * (444 + j), pdPtr + 8 * 449) (List.mem_cons_self ..)
          exact (hw_fr a (by simp; omega)).trans (hv'_fr a (by simp; omega))
        · intro q hq
          cases q with
          | zero =>
            have h1' : w.getMem (W (pdPtr + 8 * (444 + j))) = v'.getMem (W (pdPtr + 8 * (444 + j))) := by
              apply hw_fr; simp; omega
            simpa using h1'.trans hv'_wr
          | succ q' =>
            have h1' := hw_wr q' (by omega)
            rw [show 444 + (j + 1) + q' = 444 + j + (q' + 1) by omega,
                show j + 1 + q' = j + (q' + 1) by omega] at h1'
            have h2' : v'.getMem (W (pdPtr + 8 * (startIdx - (j + (q' + 1))))) =
                v.getMem (W (pdPtr + 8 * (startIdx - (j + (q' + 1))))) := by
              apply hv'_fr; simp; omega
            exact h1'.trans h2'
  obtain ⟨u4, h4, hu4_pc, hu4_7, hu4_pres, hu4_fr, hu4_wr⟩ :=
    hmirLp 5 0 u3 (by decide) rfl hu3_pc (by simpa using hu3_6) (by simpa using hu3_7) hu3_14
  -- mirEnd (2 steps: words 192..193)
  have hcE : CodeAt im (pc + 768#64) mirEndCode := CodeAt.sub hc 192 2 (by decide)
  let u5 := mirEndBlock.res.st.toState u4 (mirEndBlock.res.pc.eval u4 + ((pc + 768#64) - 0x1000#64))
  have h5 : Steps im u4 2 2 u5 := symRun_reloc mirEndBlock (by decide) hcE u4 hu4_pc trivial
  have hu5_pres : RegsPreserved [.x18] u4 u5 := SymState.regsPreserved rfl u4 _
  have hu5_mem : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
  have hu4_keep : ∀ r, r ∈ [.x19, .x20, .x21, .x22] → u4.getReg r = u2.getReg r := by
    intro r hr
    have h1' : r ∉ ([.x6, .x7, .x14, .x28] : List Reg) := by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> decide
    have h2' : r ∉ ([.x6, .x7, .x14, .x15] : List Reg) := by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> decide
    exact (hu4_pres r h1').trans (hu3_pres r h2')
  refine ⟨u5, Steps.of_eq ((((h1.trans h2).trans h3).trans h4).trans h5) (by decide) (by decide),
    by simp only [u5, SymState.toState_pc, mirEndBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl,
    by simp only [u5, SymState.toState_getReg, mirEndBlock.res, RegFile.get, E.eval, BinOp.eval, hu4_7, BitVec.add_zero],
    (hu5_pres .x19 (by decide)).trans ((hu4_keep .x19 (by simp)).trans hu2_19),
    (hu5_pres .x20 (by decide)).trans ((hu4_keep .x20 (by simp)).trans hu2_20),
    (hu5_pres .x21 (by decide)).trans ((hu4_keep .x21 (by simp)).trans hu2_21),
    (hu5_pres .x22 (by decide)).trans ((hu4_keep .x22 (by simp)).trans hu2_22),
    fun a ha => (hu5_mem a).trans ((hu4_fr a (by simpa using ha)).trans (hu3_mem a)),
    fun j hj => by rw [hu5_mem, ← hu3_mem]; simpa using hu4_wr j hj⟩

/-- Dispatch one `OP_ADV_RO` (`b0 = 5, b1 = n%256, b2 = n/256, b3 = 0`). -/
private theorem exec_adv_raw {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {descAddr off pdPtr roPtr n : Nat}
    (hpc : s.pc = pc + 460#64)
    (h18 : s.getReg .x18 = W pdPtr) (h19 : s.getReg .x19 = W roPtr)
    (h20 : s.getReg .x20 = W (descAddr + off)) (h22 : s.getReg .x22 = W 0xfe0800)
    (hn : n < 65536) (hlim : descAddr + off + 4 ≤ MEMORY_BYTES)
    (hr0 : (s.getByte (W (descAddr + off))).zeroExtend 64 = 5#64)
    (hr1 : (s.getByte (W (descAddr + off + 1))).zeroExtend 64 = W (n % 256))
    (hr2 : (s.getByte (W (descAddr + off + 2))).zeroExtend 64 = W (n / 256))
    (hr3 : (s.getByte (W (descAddr + off + 3))).zeroExtend 64 = 0#64) :
    ∃ t, Steps im s 19 19 t ∧ t.pc = pc + 460#64 ∧
      t.getReg .x18 = W pdPtr ∧ t.getReg .x19 = W (roPtr + 8 * n) ∧
      t.getReg .x20 = W (descAddr + off + 4) ∧ t.getReg .x21 = s.getReg .x21 ∧
      t.getReg .x22 = W 0xfe0800 ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u1, h1, hu1_pc, hu1_5, hu1_6, hu1_7, _, hu1_pres, hu1_mem⟩ :=
    read_op_nz hc hpc h20 (by decide) (by decide) (by omega) (by omega) (by decide) hlim hr0 hr1 hr2 hr3
  obtain ⟨d1, hd1, hd1_pc, hd1_20, hd1_pres, hd1_mem⟩ := disp_step_dp hc hu1_pc hu1_5 (by decide) (by decide)
  obtain ⟨d2, hd2, hd2_pc, hd2_pres, hd2_mem⟩ := disp_step_cp hc hd1_pc ((hd1_pres .x5 (by decide)).trans hu1_5) (by decide)
  rw [if_neg (by decide)] at hd2_pc
  obtain ⟨d3, hd3, hd3_pc, hd3_pres, hd3_mem⟩ := disp_step_one hc hd2_pc ((hd2_pres .x5 (by decide)).trans ((hd1_pres .x5 (by decide)).trans hu1_5)) (by decide)
  rw [if_neg (by decide)] at hd3_pc
  obtain ⟨d4, hd4, hd4_pc, hd4_pres, hd4_mem⟩ := disp_step_mir hc hd3_pc ((hd3_pres .x5 (by decide)).trans ((hd2_pres .x5 (by decide)).trans ((hd1_pres .x5 (by decide)).trans hu1_5))) (by decide)
  rw [if_neg (by decide)] at hd4_pc
  have hd4_pr : RegsPreserved [.x15, .x20] u1 d4 := fun r hr =>
    (hd4_pres r (by simp at hr ⊢; tauto)).trans ((hd3_pres r (by simp at hr ⊢; tauto)).trans
      ((hd2_pres r (by simp at hr ⊢; tauto)).trans (hd1_pres r hr)))
  have hcA : CodeAt im (pc + 516#64) dispAdvCode := CodeAt.sub hc 129 5 (by decide)
  let u2 := dispAdvBlock.res.st.toState d4 (dispAdvBlock.res.pc.eval d4 + ((pc + 516#64) - 0x1000#64))
  have h5 : Steps im d4 5 5 u2 := symRun_reloc dispAdvBlock (by decide) hcA d4 hd4_pc trivial
  have hu2_pres : RegsPreserved [.x6, .x7, .x19] d4 u2 := SymState.regsPreserved rfl d4 _
  have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil rfl d4 _ a).trans ((hd4_mem a).trans ((hd3_mem a).trans ((hd2_mem a).trans ((hd1_mem a).trans (hu1_mem a)))))
  refine ⟨u2, ((((h1.trans hd1).trans hd2).trans hd3).trans hd4).trans h5, ?_,
    (hu2_pres .x18 (by decide)).trans ((hd4_pr .x18 (by decide)).trans ((hu1_pres .x18 (by decide)).trans h18)),
    ?_,
    ?_,
    (hu2_pres .x21 (by decide)).trans ((hd4_pr .x21 (by decide)).trans (hu1_pres .x21 (by decide))),
    (hu2_pres .x22 (by decide)).trans ((hd4_pr .x22 (by decide)).trans ((hu1_pres .x22 (by decide)).trans h22)),
    hu2_mem⟩
  · simp only [u2, SymState.toState_pc, dispAdvBlock.res, E.eval]
    exact bv_reloc_off pc _ _ _ rfl
  · simp only [u2, SymState.toState_getReg, dispAdvBlock.res, RegFile.get, E.eval, BinOp.eval,
      (hd4_pr .x6 (by decide)).trans hu1_6, (hd4_pr .x7 (by decide)).trans hu1_7,
      (hd4_pr .x19 (by decide)).trans ((hu1_pres .x19 (by decide)).trans h19)]
    rw [bv_shl_nat (sh := 8) (by decide) (by omega), bv_ofNat_add,
      show n % 256 + n / 256 * 2 ^ 8 = n by omega,
      bv_shl_nat (sh := 3) (by decide) (by omega), bv_ofNat_add]
    congr 1; omega
  · rw [hu2_pres .x20 (by decide), hd4_pres .x20 (by decide), hd3_pres .x20 (by decide),
      hd2_pres .x20 (by decide), hd1_20, hu1_pres .x20 (by decide), h20]
    exact bv_ofNat_add _ 4

/-! ### 10. Symbolic schedule interpreter and `dpGen_run` -/

/-- State of one scratch buffer `BUF[b]`: either completely zero, or holding `count w p k`
    for `i < lim` and zero for `z ≤ i < 448`. -/
structure BufInfo where
  w : Nat
  p : Nat
  k : Nat
  lim : Nat
  z : Nat
  deriving Repr, DecidableEq

/-- Symbolic state between `DpAction`s. -/
structure SchedState where
  bufs : List (Option BufInfo)
  pdLen : Nat
  roLen : Nat
  roPtr : Nat
  pdOut : List (Nat × Nat × Nat × Bool)
  roOut : List (Nat × Nat × Nat × Nat)
  deriving Repr, DecidableEq

def initSched : SchedState :=
  ⟨List.replicate 9 none, 0, 0, 0, [], []⟩

def setBuf (bs : List (Option BufInfo)) (i : Nat) (v : Option BufInfo) : List (Option BufInfo) :=
  bs.set i v

def actionOK (st : SchedState) : DpAction → Option SchedState
  | .one buf flags w p =>
      if buf < 9 ∧ flags < 4 ∧ (w = 43 ∨ w = 54) ∧ (st.bufs.getD buf none).isNone ∧
         st.roPtr = st.roLen ∧
         (flags % 2 = 0 ∨ (w = 54 ∧ st.pdLen + 1 ≤ 4113)) ∧
         ((flags / 2) % 2 = 0 ∨ st.roLen + 1 ≤ 4262) then
        let pdL' := st.pdLen + (if flags % 2 = 1 then 1 else 0)
        let roL' := st.roLen + (if (flags / 2) % 2 = 1 then 1 else 0)
        let pdO' := if flags % 2 = 1 then st.pdOut ++ [(p, 0, 1, false)] else st.pdOut
        let roO' := if (flags / 2) % 2 = 1 then
          st.roOut ++ [(w, (if w = 54 then 10 else p), 0, 1)] else st.roOut
        some ⟨setBuf st.bufs buf (some ⟨w, p, 0, 448, 1⟩), pdL', roL', roL', pdO', roO'⟩
      else none
  | .dpBuf src dst w p k b8 =>
      match st.bufs.getD src none with
      | none => none
      | some bi =>
        let oldZ := match st.bufs.getD dst none with | none => 0 | some bd => bd.z
        if src < 9 ∧ dst < 9 ∧ src ≠ dst ∧ (w = 43 ∨ w = 54) ∧ 6 ≤ b8 ∧ b8 ≤ 56 ∧
           bi.w = w ∧ bi.k = k ∧ (bi.p = p ∨ (k ≤ bi.p ∧ k ≤ p)) ∧ 8 * b8 ≤ bi.lim then
          let lim' := if dpDegree w p (k + 1) < 8 * b8 ∧ oldZ ≤ 8 * b8 then 448 else 8 * b8
          let z' := max oldZ (8 * b8)
          some ⟨setBuf st.bufs dst (some ⟨w, p, k + 1, lim', z'⟩), st.pdLen, st.roLen, st.roPtr, st.pdOut, st.roOut⟩
        else none
  | .cpPd buf w p k n =>
      match st.bufs.getD buf none with
      | none => none
      | some bi =>
        if buf < 9 ∧ w = 54 ∧ n ≤ 444 ∧ n ≤ bi.lim ∧ st.pdLen + n ≤ 4113 ∧
           bi.w = 54 ∧ bi.k = k ∧ (bi.p = p ∨ (k ≤ bi.p ∧ k ≤ p)) then
          some ⟨st.bufs, st.pdLen + n, st.roLen, st.roPtr, st.pdOut ++ [(p, k, n, false)], st.roOut⟩
        else none
  | .cpRo buf w p k n =>
      match st.bufs.getD buf none with
      | none => none
      | some bi =>
        if buf < 9 ∧ (w = 43 ∨ w = 54) ∧ n ≤ 444 ∧ n ≤ bi.lim ∧ st.roPtr = st.roLen ∧ st.roLen + n ≤ 4262 ∧
           bi.w = w ∧ bi.k = k ∧ (bi.p = p ∨ (k ≤ bi.p ∧ k ≤ p)) then
          some ⟨st.bufs, st.pdLen, st.roLen + n, st.roLen + n, st.pdOut, st.roOut ++ [(w, p, k, n)]⟩
        else none
  | .dpMir src w p k b8 startIdx =>
      match st.bufs.getD src none with
      | none => none
      | some bi =>
        if src < 9 ∧ w = 54 ∧ b8 = 56 ∧ 4 ≤ startIdx ∧ startIdx < 256 ∧
           startIdx = dpDegree 54 p (k + 1) - 444 ∧ 448 ≤ dpDegree 54 p (k + 1) ∧
           st.pdLen + 449 ≤ 4113 ∧ 8 * b8 ≤ bi.lim ∧
           bi.w = 54 ∧ bi.k = k ∧ (bi.p = p ∨ (k ≤ bi.p ∧ k ≤ p)) then
          some ⟨st.bufs, st.pdLen + 449, st.roLen, st.roPtr, st.pdOut ++ [(p, k + 1, 449, true)], st.roOut⟩
        else none
  | .dpRoA src w p k b8 advN =>
      match st.bufs.getD src none with
      | none => none
      | some bi =>
        if src < 9 ∧ (w = 43 ∨ w = 54) ∧ 6 ≤ b8 ∧ b8 ≤ 56 ∧ advN ≤ 8 * b8 ∧ advN ≤ 444 ∧
           st.roPtr = st.roLen ∧ st.roLen + 8 * b8 ≤ 4266 ∧ st.roLen + advN ≤ 4262 ∧ 8 * b8 ≤ bi.lim ∧
           bi.w = w ∧ bi.k = k ∧ (bi.p = p ∨ (k ≤ bi.p ∧ k ≤ p)) then
          some ⟨st.bufs, st.pdLen, st.roLen + advN, st.roLen + advN, st.pdOut, st.roOut ++ [(w, p, k + 1, advN)]⟩
        else none
  | .dpRoL src w p k b8 outN =>
      match st.bufs.getD src none with
      | none => none
      | some bi =>
        if src < 9 ∧ (w = 43 ∨ w = 54) ∧ 6 ≤ b8 ∧ b8 ≤ 56 ∧ outN ≤ 8 * b8 ∧ outN ≤ 444 ∧
           st.roPtr = st.roLen ∧ st.roLen + 8 * b8 ≤ 4266 ∧ st.roLen + outN ≤ 4262 ∧ 8 * b8 ≤ bi.lim ∧
           bi.w = w ∧ bi.k = k ∧ (bi.p = p ∨ (k ≤ bi.p ∧ k ≤ p)) then
          some ⟨st.bufs, st.pdLen, st.roLen + outN, st.roPtr, st.pdOut, st.roOut ++ [(w, p, k + 1, outN)]⟩
        else none

def pdChunkBytes (c : Nat × Nat × Nat × Bool) : List Byte :=
  PairedDisk.chunk (c.1, c.2.1, c.2.2.1)

def roChunkBytes (c : Nat × Nat × Nat × Nat) : List Byte :=
  rowBytes c.1 c.2.1 c.2.2.1 c.2.2.2

def SchedState.pdBytes (st : SchedState) : List Byte := st.pdOut.flatMap pdChunkBytes
def SchedState.roBytes (st : SchedState) : List Byte := st.roOut.flatMap roChunkBytes

def finalSched : Option SchedState := dpSchedule.foldlM actionOK initSched

theorem finalSched_some : ∃ st, finalSched = some st ∧
    st.pdOut = PairedDisk.spec.map (fun x => (x.1, x.2.1, x.2.2, x.2.2 == 449)) ∧
    st.roOut = (List.range 12).map (fun k => (43, 11, k, dpSpan 43 11 k)) ++
               [(43, 9, 10, dpSpan 43 9 10), (43, 9, 11, dpSpan 43 9 11)] ++
               (List.range 12).map (fun k => (54, 10, k, dpSpan 54 10 k)) := by
  refine ⟨(finalSched.getD initSched), ?_, ?_, ?_⟩ <;> decide +kernel

theorem roOut_eq_tables :
    (((List.range 12).map (fun k => (43, 11, k, dpSpan 43 11 k)) ++
      [(43, 9, 10, dpSpan 43 9 10), (43, 9, 11, dpSpan 43 9 11)] ++
      (List.range 12).map (fun k => (54, 10, k, dpSpan 54 10 k))).flatMap roChunkBytes) =
    DpBoot.tables := by
  have hpack (w plain : Nat) (hw : 1 < w) : ∀ n,
      ((List.range (n + 1)).map (fun k => (w, plain, k, dpSpan w plain k))).flatMap roChunkBytes =
      dpPack w plain (WDp.widths w plain n) := by
    intro n; induction n with
    | zero =>
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, roChunkBytes]
      have hle : dpSpan w plain 0 ≤ 444 := min_le_left ..
      rw [rowBytes_eq_take hw hle]
      simp [dpPack, WDp.widths, dpRows]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.flatMap_append, ih, WDp.widths_succ, dpPack,
        WDp.widths_length]
      congr 1
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        roChunkBytes]
      have hle : dpSpan w plain (m + 1) ≤ 444 := min_le_left ..
      rw [rowBytes_eq_take hw hle]
      rw [WDp.widths_succ, dpRows]
      have hlast : ∀ (l : List (List Nat)) (x d : List Nat), (l ++ [x]).getLastD d = x := by
        intro l; induction l <;> simp [List.getLastD]
      rw [hlast]
  have hmid : ([(43, 9, 10, dpSpan 43 9 10), (43, 9, 11, dpSpan 43 9 11)].flatMap roChunkBytes) =
      DpBoot.middle := by
    rw [DpBoot.middle]
    have hd : dpBytes 43 2 11 = dpPack 43 9 (WDp.widths 43 9 11) := rfl
    have h11 := hpack 43 9 (by decide) 11
    have h9  := hpack 43 9 (by decide) 9
    have heq : List.range 12 = List.range 10 ++ [10, 11] := by decide
    rw [heq, List.map_append, List.flatMap_append, h9] at h11
    have hlen : (dpPack 43 9 (WDp.widths 43 9 9)).length = 7640 := by
      rw [dpPack_length, WDp.widths_length]; decide
    rw [hd, ← h11, ← hlen, List.drop_left]
    rfl
  simp only [List.flatMap_append]
  rw [hpack 43 11 (by decide) 11, hmid, hpack 54 10 (by decide) 11]
  rfl

theorem pdOut_eq_block :
    (PairedDisk.spec.map (fun x => (x.1, x.2.1, x.2.2, x.2.2 == 449))).flatMap pdChunkBytes =
    PairedDisk.block := by
  simp only [List.flatMap_map, pdChunkBytes, PairedDisk.block]

private theorem dataAt_keep_frame {bs : List Byte} {base : Nat} {s t : MachineState} {ws : List (Nat × Nat)}
    (hd : DataAt bs base s) (hfr : MemEqOutside ws s t) (hb : base + bs.length ≤ MEMORY_BYTES)
    (hdisj : ∀ r ∈ ws, r.2 ≤ base ∨ base + bs.length ≤ r.1) :
    DataAt bs base t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  intro i hi
  refine (hfr _ ?_).trans (hd i hi)
  intro r hr
  have := hdisj r hr
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem bufs_keep_frame {bufs : List (Option BufInfo)} {s t : MachineState} {ws : List (Nat × Nat)}
    (hfr : MemEqOutside ws s t)
    (hdisj : ∀ r ∈ ws, ∀ b < 9, r.2 ≤ bufAddr b ∨ bufAddr b + 8 * 448 ≤ r.1)
    (hb_ok : ∀ b < 9, match bufs.getD b none with
      | none => ∀ i < 448, s.getMem (W (bufAddr b + 8 * i)) = 0#64
      | some bi =>
          (∀ i < bi.lim, s.getMem (W (bufAddr b + 8 * i)) = W (count bi.w bi.p bi.k i)) ∧
          (∀ i, bi.z ≤ i → i < 448 → s.getMem (W (bufAddr b + 8 * i)) = 0#64))
    (hlim448 : ∀ b < 9, match bufs.getD b none with | none => True | some bi => bi.lim ≤ 448) :
    ∀ b < 9, match bufs.getD b none with
      | none => ∀ i < 448, t.getMem (W (bufAddr b + 8 * i)) = 0#64
      | some bi =>
          (∀ i < bi.lim, t.getMem (W (bufAddr b + 8 * i)) = W (count bi.w bi.p bi.k i)) ∧
          (∀ i, bi.z ≤ i → i < 448 → t.getMem (W (bufAddr b + 8 * i)) = 0#64) := by
  intro b hb
  have h1 := hb_ok b hb
  have h2 := hlim448 b hb
  cases hget : bufs.getD b none with
  | none =>
    rw [hget] at h1
    intro i hi
    refine (hfr _ ?_).trans (h1 i hi)
    intro r hr; have := hdisj r hr b hb
    rw [bv_ofNat_toNat_of_lt (by unfold bufAddr; omega)]; omega
  | some bi =>
    rw [hget] at h1 h2
    refine ⟨fun i hi => (hfr _ ?_).trans (h1.1 i hi), fun i hiz hi => (hfr _ ?_).trans (h1.2 i hiz hi)⟩
    · intro r hr; have := hdisj r hr b hb
      rw [bv_ofNat_toNat_of_lt (by unfold bufAddr; omega)]; omega
    · intro r hr; have := hdisj r hr b hb
      rw [bv_ofNat_toNat_of_lt (by unfold bufAddr; omega)]; omega

/-- Concrete machine invariant matching a `SchedState`. -/
structure Inv (descAddr off : Nat) (retPC : Word) (st : SchedState) (s : MachineState) : Prop where
  blen : st.bufs.length = 9
  blim : ∀ b < 9, match st.bufs.getD b none with | none => True | some bi => bi.lim ≤ 448
  pdLen_eq : st.pdBytes.length = 8 * st.pdLen
  roLen_eq : st.roBytes.length = 8 * st.roLen
  pdLen_le : st.pdLen ≤ 4113
  roLen_le : st.roLen ≤ 4262
  x18 : s.getReg .x18 = W (0xfea4e0 + 8 * st.pdLen)
  x19 : s.getReg .x19 = W (0xff4a40 + 8 * st.roPtr)
  x20 : s.getReg .x20 = W (descAddr + off)
  x21 : s.getReg .x21 = retPC
  x22 : s.getReg .x22 = W 0xfe0800
  desc : DataAt dpDesc descAddr s
  guard : ∀ b < 9, ∀ i < 64, s.getMem (W (bufAddr b - 8 * (i + 1))) = 0#64
  bufs_ok : ∀ b < 9, match st.bufs.getD b none with
    | none => ∀ i < 448, s.getMem (W (bufAddr b + 8 * i)) = 0#64
    | some bi =>
        (∀ i < bi.lim, s.getMem (W (bufAddr b + 8 * i)) = W (count bi.w bi.p bi.k i)) ∧
        (∀ i, bi.z ≤ i → i < 448 → s.getMem (W (bufAddr b + 8 * i)) = 0#64)
  pd_ok : DataAt st.pdBytes 0xfea4e0 s
  ro_ok : DataAt st.roBytes 0xff4a40 s

private theorem keep_inv_outside {descAddr : Nat} {s t : MachineState} {ws : List (Nat × Nat)}
    (hfr : MemEqOutside ws s t)
    (hlo : ∀ r ∈ ws, 0xfe0600 ≤ r.1 ∧ r.2 ≤ 0xffcf90)
    (hdesc_lo : 0xffcf90 ≤ descAddr) (hdesc_hi : descAddr + 344 ≤ MEMORY_BYTES) :
    (DataAt dpDesc descAddr s → DataAt dpDesc descAddr t) := by
  intro hd i hi
  rw [dpDesc_length] at hi
  refine (hfr _ ?_).trans (hd i (by rw [dpDesc_length]; exact hi))
  intro r hr
  have ⟨_, h2⟩ := hlo r hr
  have hmem : MEMORY_BYTES = 16777216 := rfl
  rw [bv_ofNat_toNat_of_lt (by omega)]; right; omega

private theorem keep_guard_of_frame {s t : MachineState} {ws : List (Nat × Nat)}
    (hfr : MemEqOutside ws s t)
    (hdisj : ∀ r ∈ ws, ∀ b < 9, r.2 ≤ bufAddr b - 512 ∨ bufAddr b ≤ r.1)
    (hg : ∀ b < 9, ∀ i < 64, s.getMem (W (bufAddr b - 8 * (i + 1))) = 0#64) :
    ∀ b < 9, ∀ i < 64, t.getMem (W (bufAddr b - 8 * (i + 1))) = 0#64 := by
  intro b hb i hi
  refine (hfr _ ?_).trans (hg b hb i hi)
  intro r hr
  have hd := hdisj r hr b hb
  rw [bv_ofNat_toNat_of_lt (by unfold bufAddr; omega)]; unfold bufAddr at hd ⊢; omega

private theorem setBuf_getD (bs : List (Option BufInfo)) (hlen : bs.length = 9)
    (idx : Nat) (hidx : idx < 9) (v : Option BufInfo) (b : Nat) (hb : b < 9) :
    (setBuf bs idx v).getD b none = if b = idx then v else bs.getD b none := by
  unfold setBuf
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases h : b = idx
  · subst h; rw [if_pos rfl, List.getElem?_set_self (by omega), Option.getD_some]
  · rw [if_neg h, List.getElem?_set_ne (Ne.symm h)]

private theorem rowBytes_zero_one (w p : Nat) : rowBytes w p 0 1 = wordsLE [1] := by
  simp [rowBytes, rowWords, count_zero_row]

private theorem dataAt_one {s : MachineState} {base : Nat} (h : s.getMem (W base) = 1#64) :
    DataAt (wordsLE [1]) base s := by
  apply dataAt_of_words
  intro i hi
  simp only [List.length_singleton] at hi
  obtain rfl : i = 0 := by omega
  simpa using h

private theorem exec_action {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {descAddr off : Nat} {retPC : Word} {st st' : SchedState} {a : DpAction} {s : MachineState}
    (hdesc8 : descAddr % 8 = 0) (hdesc_lo : 0xffcf90 ≤ descAddr) (hdesc_hi : descAddr + 344 ≤ MEMORY_BYTES)
    (hact : actionOK st a = some st')
    (hbytes : (dpDesc.drop off).take a.toBytes.length = a.toBytes)
    (hoff : off + a.toBytes.length ≤ 344)
    (hpc : s.pc = pc + 460#64) (hinv : Inv descAddr off retPC st s) :
    ∃ t, Steps im s a.steps a.steps t ∧ t.pc = pc + 460#64 ∧
      Inv descAddr (off + a.toBytes.length) retPC st' t ∧ MemEqOutside dpFrame s t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  have hpdL : (st.pdOut.flatMap pdChunkBytes).length = 8 * st.pdLen := hinv.pdLen_eq
  have hroL : (st.roOut.flatMap roChunkBytes).length = 8 * st.roLen := hinv.roLen_eq
  have hgetb : ∀ j < a.toBytes.length, dpDesc.getD (off + j) 0 = a.toBytes.getD j 0 := by
    intro j hj
    have h1 := congrArg (fun l : List Byte => l[j]?) hbytes
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop] at h1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1]
  have hread4 : ∀ k, k + 4 ≤ a.toBytes.length → ∀ u : MachineState, DataAt dpDesc descAddr u →
      (u.getByte (W (descAddr + (off + k)))).zeroExtend 64 = W (a.toBytes.getD k 0).toNat ∧
      (u.getByte (W (descAddr + (off + k) + 1))).zeroExtend 64 = W (a.toBytes.getD (k + 1) 0).toNat ∧
      (u.getByte (W (descAddr + (off + k) + 2))).zeroExtend 64 = W (a.toBytes.getD (k + 2) 0).toNat ∧
      (u.getByte (W (descAddr + (off + k) + 3))).zeroExtend 64 = W (a.toBytes.getD (k + 3) 0).toNat := by
    intro k hk u hu
    obtain ⟨r0, r1, r2, r3⟩ := read_desc4 hu hdesc8 hdesc_hi (off := off + k) (by omega)
    rw [hgetb k (by omega)] at r0
    rw [show off + k + 1 = off + (k + 1) by omega, hgetb (k + 1) (by omega)] at r1
    rw [show off + k + 2 = off + (k + 2) by omega, hgetb (k + 2) (by omega)] at r2
    rw [show off + k + 3 = off + (k + 3) by omega, hgetb (k + 3) (by omega)] at r3
    exact ⟨r0, r1, r2, r3⟩
  have hwid_bounds : ∀ w p k, (w = 43 ∨ w = 54) → 40 ≤ widthAt w p k ∧ widthAt w p k ≤ 64 ∧ 1 < w := by
    intro w p k hw; unfold widthAt; rcases hw with rfl | rfl <;> (split_ifs <;> omega)
  cases a with
  | one buf flags w p =>
    dsimp only [actionOK] at hact
    by_cases hcond : buf < 9 ∧ flags < 4 ∧ (w = 43 ∨ w = 54) ∧ (st.bufs.getD buf none).isNone ∧
        st.roPtr = st.roLen ∧
        (flags % 2 = 0 ∨ (w = 54 ∧ st.pdLen + 1 ≤ 4113)) ∧
        ((flags / 2) % 2 = 0 ∨ st.roLen + 1 ≤ 4262)
    · rw [if_pos hcond] at hact; injection hact with hst'
      obtain ⟨hbuf, hfl, hw4354, hnone, hroEq, hpdC, hroC⟩ := hcond
      simp only [DpAction.toBytes, List.length_cons, List.length_nil] at hoff
      obtain ⟨r0, r1, r2, r3⟩ := hread4 0 (by simp [DpAction.toBytes]) s hinv.desc
      simp only [DpAction.toBytes, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2 r3
      rw [show (BitVec.ofNat 8 buf).toNat = buf by rw [BitVec.toNat_ofNat]; omega] at r1
      rw [show (BitVec.ofNat 8 flags).toNat = flags by rw [BitVec.toNat_ofNat]; omega] at r2
      have hpd_hi' : flags % 2 = 1 → 0xfea4e0 + 8 * st.pdLen + 8 ≤ 0xff2568 := fun hf1 => by
        rcases hpdC with h0 | ⟨_, hle⟩ <;> omega
      have hro_hi' : (flags / 2) % 2 = 1 → 0xff4a40 + 8 * st.roLen + 8 ≤ 0xffcf90 := fun hf2 => by
        rcases hroC with h0 | hle <;> omega
      obtain ⟨t, hst, htpc, ht18, ht19, ht20, ht21, ht22, htbuf, htpd, htro, htfr⟩ :=
        exec_one_raw hc hpc hinv.x18 (by rw [hinv.x19, hroEq]) hinv.x20 hinv.x22 hbuf hfl
          (by omega) (by omega) hpd_hi' (by omega) (by omega) hro_hi' (by omega) r0 r1 r2 r3
      have hfr_dp : MemEqOutside dpFrame s t := mem_frame_sub htfr fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨(0xfe0600, 0xfe9600), by simp [dpFrame], by unfold bufAddr; omega, by unfold bufAddr; omega⟩
        · refine ⟨(0xfea4e0, 0xff2568), by simp [dpFrame], by omega, ?_⟩
          split_ifs with hf1
          · exact hpd_hi' hf1
          · have := hinv.pdLen_le; omega
        · refine ⟨(0xff4a40, 0xffcf90), by simp [dpFrame], by omega, ?_⟩
          split_ifs with hf2
          · exact hro_hi' hf2
          · have := hinv.roLen_le; omega
      have hws_hi : ∀ r ∈ [(bufAddr buf, bufAddr buf + 8),
          (0xfea4e0 + 8 * st.pdLen, 0xfea4e0 + 8 * st.pdLen + if flags % 2 = 1 then 8 else 0),
          (0xff4a40 + 8 * st.roLen, 0xff4a40 + 8 * st.roLen + if (flags / 2) % 2 = 1 then 8 else 0)],
          0xfe0600 ≤ r.1 ∧ r.2 ≤ 0xffcf90 := by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · unfold bufAddr; omega
        · split_ifs with hf1
          · have := hpd_hi' hf1; omega
          · have := hinv.pdLen_le; omega
        · split_ifs with hf2
          · have := hro_hi' hf2; omega
          · have := hinv.roLen_le; omega
      have hbuf_none : st.bufs.getD buf none = none := Option.isNone_iff_eq_none.mp hnone
      have hbuf_zero : ∀ i < 448, s.getMem (W (bufAddr buf + 8 * i)) = 0#64 := by
        have h := hinv.bufs_ok buf hbuf; rwa [hbuf_none] at h
      subst hst'
      refine ⟨t, hst, htpc, ?_, hfr_dp⟩
      refine ⟨by simp [setBuf, hinv.blen], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ht21.trans hinv.x21, ht22,
        keep_inv_outside htfr hws_hi hdesc_lo hdesc_hi hinv.desc, ?_, ?_, ?_, ?_⟩
      · intro b hb; rw [setBuf_getD _ hinv.blen buf hbuf _ b hb]
        split_ifs with hbi
        · dsimp only; omega
        · exact hinv.blim b hb
      · dsimp only [SchedState.pdBytes]
        split_ifs with hf1
        · rw [List.flatMap_append, List.length_append, hpdL]
          simp [pdChunkBytes, chunk_eq_rowBytes (by decide : 1 ≤ 444), rowBytes_length]; omega
        · rw [Nat.add_zero]; exact hpdL
      · dsimp only [SchedState.roBytes]
        by_cases hf2 : (flags / 2) % 2 = 1
        · simp only [hf2, ↓reduceIte, List.flatMap_append, List.length_append, hroL]
          simp [roChunkBytes, rowBytes_length]; omega
        · simp only [hf2, ↓reduceIte, Nat.add_zero]; exact hroL
      · dsimp only; split_ifs with hf1
        · rcases hpdC with h0 | ⟨_, hle⟩ <;> omega
        · exact hinv.pdLen_le
      · dsimp only; split_ifs with hf2
        · rcases hroC with h0 | hle <;> omega
        · exact hinv.roLen_le
      · dsimp only; rw [ht18]; congr 1
        by_cases hf1 : flags % 2 = 1 <;> simp only [hf1, ↓reduceIte] <;> omega
      · dsimp only; rw [ht19]; congr 1
        by_cases hf2 : (flags / 2) % 2 = 1 <;> simp only [hf2, ↓reduceIte] <;> omega
      · rw [ht20]; simp [DpAction.toBytes, Nat.add_assoc]
      · exact keep_guard_of_frame htfr (fun r hr b hb => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · unfold bufAddr; by_cases hlt : buf < b <;> omega
          · unfold bufAddr; omega
          · unfold bufAddr; omega) hinv.guard
      · intro b hb; rw [setBuf_getD _ hinv.blen buf hbuf _ b hb]
        split_ifs with hbi
        · subst hbi; dsimp only
          refine ⟨fun i hi => ?_, fun i hi1 hi2 => ?_⟩
          · cases i with
            | zero => simpa [count_zero_row] using htbuf
            | succ j =>
              rw [count_zero_row, if_neg (by omega)]
              refine (htfr _ ?_).trans (hbuf_zero (j + 1) hi)
              intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rw [bv_ofNat_toNat_of_lt (by unfold bufAddr; omega)]
              rcases hr with rfl | rfl | rfl <;> unfold bufAddr <;> omega
          · refine (htfr _ ?_).trans (hbuf_zero i hi2)
            intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rw [bv_ofNat_toNat_of_lt (by unfold bufAddr; omega)]
            rcases hr with rfl | rfl | rfl <;> unfold bufAddr <;> omega
        · have hdisj_b : ∀ r ∈ [(bufAddr buf, bufAddr buf + 8),
              (0xfea4e0 + 8 * st.pdLen, 0xfea4e0 + 8 * st.pdLen + if flags % 2 = 1 then 8 else 0),
              (0xff4a40 + 8 * st.roLen, 0xff4a40 + 8 * st.roLen + if (flags / 2) % 2 = 1 then 8 else 0)],
              r.2 ≤ bufAddr b ∨ bufAddr b + 8 * 448 ≤ r.1 := by
            intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> unfold bufAddr <;> omega
          have h1 := hinv.bufs_ok b hb; have h2 := hinv.blim b hb
          cases hget : st.bufs.getD b none with
          | none =>
            rw [hget] at h1; intro i hi
            refine (htfr _ ?_).trans (h1 i hi)
            intro r hr; have := hdisj_b r hr
            rw [bv_ofNat_toNat_of_lt (by unfold bufAddr; omega)]; omega
          | some bi =>
            rw [hget] at h1 h2
            refine ⟨fun i hi => (htfr _ ?_).trans (h1.1 i hi), fun i hiz hi => (htfr _ ?_).trans (h1.2 i hiz hi)⟩ <;>
            · intro r hr; have := hdisj_b r hr
              rw [bv_ofNat_toNat_of_lt (by unfold bufAddr; omega)]; omega
      · have hkeep_pd : DataAt (st.pdOut.flatMap pdChunkBytes) 0xfea4e0 t :=
          dataAt_keep_frame hinv.pd_ok htfr (by rw [hpdL]; have := hinv.pdLen_le; omega) fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rw [hpdL]
            rcases hr with rfl | rfl | rfl
            · left; unfold bufAddr; omega
            · right; omega
            · right; have := hinv.pdLen_le; omega
        dsimp only [SchedState.pdBytes]
        split_ifs with hf1
        · rw [List.flatMap_append]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pdChunkBytes]
          rw [chunk_eq_rowBytes (by decide : 1 ≤ 444), rowBytes_zero_one]
          exact joinData hkeep_pd (dataAt_one (htpd hf1)) (by rw [hpdL]) (by rw [hpdL]; omega)
        · exact hkeep_pd
      · have hkeep_ro : DataAt (st.roOut.flatMap roChunkBytes) 0xff4a40 t :=
          dataAt_keep_frame hinv.ro_ok htfr (by rw [hroL]; have := hinv.roLen_le; omega) fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rw [hroL]
            rcases hr with rfl | rfl | rfl
            · left; unfold bufAddr; omega
            · left
              split_ifs with hf1
              · have := hpd_hi' hf1; omega
              · have := hinv.pdLen_le; omega
            · right; omega
        dsimp only [SchedState.roBytes]
        by_cases hf2 : (flags / 2) % 2 = 1
        · simp only [hf2, ↓reduceIte, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, roChunkBytes, rowBytes_zero_one]
          exact joinData hkeep_ro (dataAt_one (htro hf2)) (by rw [hroL]) (by rw [hroL]; omega)
        · simp only [hf2, ↓reduceIte]; exact hkeep_ro
    · rw [if_neg hcond] at hact; cases hact
  | dpBuf src dst w p k b8 =>
    dsimp only [actionOK] at hact
    cases hsrc_get : st.bufs.getD src none with
    | none => rw [hsrc_get] at hact; cases hact
    | some bi =>
      rw [hsrc_get] at hact; simp only at hact
      by_cases hcond : src < 9 ∧ dst < 9 ∧ src ≠ dst ∧ (w = 43 ∨ w = 54) ∧ 6 ≤ b8 ∧ b8 ≤ 56 ∧
          bi.w = w ∧ bi.k = k ∧ (bi.p = p ∨ (k ≤ bi.p ∧ k ≤ p)) ∧ 8 * b8 ≤ bi.lim
      · rw [if_pos hcond] at hact; injection hact with hst'
        obtain ⟨hsrc, hdst, hne, hw4354, hb8_lo, hb8_hi, hbiw, hbik, hbip, hlim_le⟩ := hcond
        simp only [DpAction.toBytes, List.length_cons, List.length_nil] at hoff
        obtain ⟨hw_ge, hw_le, hw1⟩ := hwid_bounds w p k hw4354
        obtain ⟨r0, r1, r2, r3⟩ := hread4 0 (by simp [DpAction.toBytes]) s hinv.desc
        simp only [DpAction.toBytes, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2 r3
        rw [show (BitVec.ofNat 8 (src * 16 + dst)).toNat = src * 16 + dst by rw [BitVec.toNat_ofNat]; omega] at r1
        rw [show (BitVec.ofNat 8 (widthAt w p k)).toNat = widthAt w p k by rw [BitVec.toNat_ofNat]; omega] at r2
        rw [show (BitVec.ofNat 8 b8).toNat = b8 by rw [BitVec.toNat_ofNat]; omega] at r3
        have hprev : ∀ i < 8 * b8, s.getMem (W (bufAddr src + 8 * i)) = W (count w p k i) := by
          intro i hi
          have h1 := hinv.bufs_ok src hsrc; rw [hsrc_get] at h1
          have h2 := h1.1 i (by omega)
          rw [hbiw, hbik] at h2
          rcases hbip with rfl | ⟨hkp1, hkp2⟩
          · exact h2
          · rw [count_plain_eq hkp1 hkp2] at h2; exact h2
        have hcur_eq : (if dst = 14 then 0xfea4e0 + 8 * st.pdLen else if dst = 15 then 0xff4a40 + 8 * st.roPtr else bufAddr dst) =
            bufAddr dst := by rw [if_neg (by omega), if_neg (by omega)]
        obtain ⟨t, hst, htpc, ht18, ht19, ht20, ht21, ht22, htfr, htwr⟩ :=
          exec_dp_raw hc hpc hinv.x18 hinv.x19 hinv.x20 hinv.x22 hsrc (.inl hdst) hw1 hw_ge hw_le hb8_lo hb8_hi
            (by omega) (by omega) (by omega) r0 r1 r2 r3 (hinv.guard src hsrc) hprev
            (by dsimp only; rw [hcur_eq]; refine ⟨by unfold bufAddr; omega, by unfold bufAddr; omega, ?_⟩
                unfold bufAddr; by_cases hlt : dst < src <;> omega)
        rw [hcur_eq] at htfr htwr
        rw [if_neg (by omega), if_neg (by omega)] at hst
        have hfr_dp : MemEqOutside dpFrame s t := mem_frame_sub htfr fun r hr => by
          rcases List.mem_singleton.mp hr with rfl
          exact ⟨(0xfe0600, 0xfe9600), by simp [dpFrame], by unfold bufAddr; omega, by unfold bufAddr; omega⟩
        have hdst_old_z : ∀ i, (match st.bufs.getD dst none with | none => 0 | some bd => bd.z) ≤ i →
            i < 448 → s.getMem (W (bufAddr dst + 8 * i)) = 0#64 := by
          have h := hinv.bufs_ok dst hdst
          cases hdget : st.bufs.getD dst none with
          | none => rw [hdget] at h; intro i _ hi; exact h i hi
          | some bd => rw [hdget] at h; exact h.2
        subst hst'
        refine ⟨t, hst, htpc, ?_, hfr_dp⟩
        refine ⟨by simp [setBuf, hinv.blen], ?_, hinv.pdLen_eq, hinv.roLen_eq, hinv.pdLen_le, hinv.roLen_le,
          ht18, ht19, by rw [ht20]; exact congrArg W (by simp [DpAction.toBytes]; omega), ht21.trans hinv.x21, ht22,
          keep_inv_outside htfr (fun r hr => by rcases List.mem_singleton.mp hr with rfl; unfold bufAddr; omega)
            hdesc_lo hdesc_hi hinv.desc,
          keep_guard_of_frame htfr (fun r hr b hb => by
            rcases List.mem_singleton.mp hr with rfl; unfold bufAddr; by_cases hlt : dst < b <;> omega) hinv.guard,
          ?_,
          dataAt_keep_frame hinv.pd_ok htfr (by dsimp only [SchedState.pdBytes]; rw [hpdL]; have := hinv.pdLen_le; omega) (fun r hr => by
            rcases List.mem_singleton.mp hr with rfl; left; unfold bufAddr; omega),
          dataAt_keep_frame hinv.ro_ok htfr (by dsimp only [SchedState.roBytes]; rw [hroL]; have := hinv.roLen_le; omega) (fun r hr => by
            rcases List.mem_singleton.mp hr with rfl; left; unfold bufAddr; omega)⟩
        · intro b hb; rw [setBuf_getD _ hinv.blen dst hdst _ b hb]
          by_cases hbi : b = dst
          · simp only [hbi, ↓reduceIte]; split_ifs <;> omega
          · simp only [hbi, ↓reduceIte]; exact hinv.blim b hb
        · intro b hb; rw [setBuf_getD _ hinv.blen dst hdst _ b hb]
          by_cases hbi : b = dst
          · simp only [hbi, ↓reduceIte]
            refine ⟨fun i hi => ?_, fun i hiz hi => ?_⟩
            · by_cases hi_lt : i < 8 * b8
              · exact htwr i hi_lt
              · split_ifs at hi with hdeg
                · rw [WDp.count_outside hw1 p (k + 1) i (by omega)]
                  have h0 : t.getMem (W (bufAddr dst + 8 * i)) = s.getMem (W (bufAddr dst + 8 * i)) := by
                    apply htfr; simp [bufAddr]; omega
                  exact h0.trans (hdst_old_z i (by omega) hi)
                · omega
            · have h0 : t.getMem (W (bufAddr dst + 8 * i)) = s.getMem (W (bufAddr dst + 8 * i)) := by
                apply htfr; simp [bufAddr]; omega
              exact h0.trans (hdst_old_z i (by omega) hi)
          · simp only [hbi, ↓reduceIte]
            have h1 := hinv.bufs_ok b hb; have h2 := hinv.blim b hb
            cases hget : st.bufs.getD b none with
            | none =>
              rw [hget] at h1; intro i hi
              refine (htfr _ ?_).trans (h1 i hi)
              simp [bufAddr]; omega
            | some bi' =>
              rw [hget] at h1 h2
              refine ⟨fun i hi => (htfr _ ?_).trans (h1.1 i hi), fun i hiz hi => (htfr _ ?_).trans (h1.2 i hiz hi)⟩ <;>
              · simp [bufAddr]; omega
      · rw [if_neg hcond] at hact; cases hact
  | cpPd buf w p k n =>
    dsimp only [actionOK] at hact
    cases hget : st.bufs.getD buf none with
    | none => rw [hget] at hact; cases hact
    | some bi =>
      rw [hget] at hact; simp only at hact
      by_cases hcond : buf < 9 ∧ w = 54 ∧ n ≤ 444 ∧ n ≤ bi.lim ∧ st.pdLen + n ≤ 4113 ∧
          bi.w = 54 ∧ bi.k = k ∧ (bi.p = p ∨ (k ≤ bi.p ∧ k ≤ p))
      · rw [if_pos hcond] at hact; injection hact with hst'
        obtain ⟨hbuf, rfl, hn444, hnlim, hpd_le', hbiw, hbik, hbip⟩ := hcond
        simp only [DpAction.toBytes, List.length_cons, List.length_nil] at hoff
        obtain ⟨r0, r1, r2, r3⟩ := hread4 0 (by simp [DpAction.toBytes]) s hinv.desc
        simp only [DpAction.toBytes, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2 r3
        rw [show (BitVec.ofNat 8 buf).toNat = buf by rw [BitVec.toNat_ofNat]; omega] at r1
        rw [show (BitVec.ofNat 8 (n % 256)).toNat = n % 256 by rw [BitVec.toNat_ofNat]; omega] at r2
        rw [show (BitVec.ofNat 8 (n / 256)).toNat = n / 256 by rw [BitVec.toNat_ofNat]; omega] at r3
        obtain ⟨t, hst, htpc, ht18, ht19, ht20, ht21, ht22, htfr, htcp⟩ :=
          exec_cp_raw hc hpc hinv.x18 hinv.x19 hinv.x20 hinv.x22 (sel := 0) (by decide) hbuf (by omega)
            (by omega) (by omega) (fun _ => by omega) (by omega) (by omega) (fun h => by omega)
            (by omega) r0 (by simpa using r1) r2 r3
        rw [if_pos rfl] at ht18 ht19 htfr htcp
        have hfr_dp : MemEqOutside dpFrame s t := mem_frame_sub htfr fun r hr => by
          rcases List.mem_singleton.mp hr with rfl
          exact ⟨(0xfea4e0, 0xff2568), by simp [dpFrame], by omega, by omega⟩
        have hchunk : DataAt (PairedDisk.chunk (p, k, n)) (0xfea4e0 + 8 * st.pdLen) t := by
          rw [chunk_eq_rowBytes hn444, rowBytes]
          apply dataAt_of_words
          intro i hi
          rw [rowWords, List.length_map, List.length_range] at hi
          rw [rowWords, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
            Option.getD_some, List.getElem_map, List.getElem_range]
          have h1 := htcp i hi
          have h2 := hinv.bufs_ok buf hbuf; rw [hget] at h2
          have h3 := h2.1 i (by omega)
          rw [hbiw, hbik] at h3
          rcases hbip with rfl | ⟨hkp1, hkp2⟩
          · exact h1.trans h3
          · rw [count_plain_eq hkp1 hkp2] at h3; exact h1.trans h3
        subst hst'
        refine ⟨t, hst, htpc, ?_, hfr_dp⟩
        refine ⟨hinv.blen, hinv.blim, ?_, hinv.roLen_eq, hpd_le', hinv.roLen_le,
          by dsimp only; rw [ht18]; exact congrArg W (by omega), by simpa using ht19,
          by rw [ht20]; exact congrArg W (by simp [DpAction.toBytes]; omega), ht21.trans hinv.x21, ht22,
          keep_inv_outside htfr (fun r hr => by rcases List.mem_singleton.mp hr with rfl; omega)
            hdesc_lo hdesc_hi hinv.desc,
          keep_guard_of_frame htfr (fun r hr b hb => by
            rcases List.mem_singleton.mp hr with rfl; unfold bufAddr; omega) hinv.guard,
          bufs_keep_frame htfr (fun r hr b hb => by
            rcases List.mem_singleton.mp hr with rfl; unfold bufAddr; omega) hinv.bufs_ok hinv.blim,
          ?_,
          dataAt_keep_frame hinv.ro_ok htfr (by dsimp only [SchedState.roBytes]; rw [hroL]; have := hinv.roLen_le; omega) (fun r hr => by
            rcases List.mem_singleton.mp hr with rfl; left; omega)⟩
        · dsimp only [SchedState.pdBytes]; rw [List.flatMap_append, List.length_append, hpdL]
          simp [pdChunkBytes, chunk_eq_rowBytes hn444, rowBytes_length]; omega
        · dsimp only [SchedState.pdBytes]; rw [List.flatMap_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pdChunkBytes]
          have hkeep : DataAt (st.pdOut.flatMap pdChunkBytes) 0xfea4e0 t :=
            dataAt_keep_frame hinv.pd_ok htfr (by rw [hpdL]; omega) (fun r hr => by
              rcases List.mem_singleton.mp hr with rfl; rw [hpdL]; right; omega)
          exact joinData hkeep hchunk (by rw [hpdL]) (by rw [hpdL]; omega)
      · rw [if_neg hcond] at hact; cases hact
  | cpRo buf w p k n =>
    dsimp only [actionOK] at hact
    cases hget : st.bufs.getD buf none with
    | none => rw [hget] at hact; cases hact
    | some bi =>
      rw [hget] at hact; simp only at hact
      by_cases hcond : buf < 9 ∧ (w = 43 ∨ w = 54) ∧ n ≤ 444 ∧ n ≤ bi.lim ∧ st.roPtr = st.roLen ∧ st.roLen + n ≤ 4262 ∧
          bi.w = w ∧ bi.k = k ∧ (bi.p = p ∨ (k ≤ bi.p ∧ k ≤ p))
      · rw [if_pos hcond] at hact; injection hact with hst'
        obtain ⟨hbuf, hw4354, hn444, hnlim, hroEq, hro_le', hbiw, hbik, hbip⟩ := hcond
        simp only [DpAction.toBytes, List.length_cons, List.length_nil] at hoff
        obtain ⟨r0, r1, r2, r3⟩ := hread4 0 (by simp [DpAction.toBytes]) s hinv.desc
        simp only [DpAction.toBytes, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2 r3
        rw [show (BitVec.ofNat 8 (16 + buf)).toNat = 1 * 16 + buf by rw [BitVec.toNat_ofNat]; omega] at r1
        rw [show (BitVec.ofNat 8 (n % 256)).toNat = n % 256 by rw [BitVec.toNat_ofNat]; omega] at r2
        rw [show (BitVec.ofNat 8 (n / 256)).toNat = n / 256 by rw [BitVec.toNat_ofNat]; omega] at r3
        obtain ⟨t, hst, htpc, ht18, ht19, ht20, ht21, ht22, htfr, htcp⟩ :=
          exec_cp_raw hc hpc hinv.x18 (by rw [hinv.x19, hroEq]) hinv.x20 hinv.x22 (sel := 1) (by decide) hbuf (by omega)
            (by omega) (by omega) (fun h => by omega) (by omega) (by omega) (fun _ => by omega)
            (by omega) r0 r1 r2 r3
        rw [if_neg (by decide)] at ht18 ht19 htfr htcp
        have hfr_dp : MemEqOutside dpFrame s t := mem_frame_sub htfr fun r hr => by
          rcases List.mem_singleton.mp hr with rfl
          exact ⟨(0xff4a40, 0xffcf90), by simp [dpFrame], by omega, by omega⟩
        have hchunk : DataAt (rowBytes w p k n) (0xff4a40 + 8 * st.roLen) t := by
          rw [rowBytes]
          apply dataAt_of_words
          intro i hi
          rw [rowWords, List.length_map, List.length_range] at hi
          rw [rowWords, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
            Option.getD_some, List.getElem_map, List.getElem_range]
          have h1 := htcp i hi
          have h2 := hinv.bufs_ok buf hbuf; rw [hget] at h2
          have h3 := h2.1 i (by omega)
          rw [hbiw, hbik] at h3
          rcases hbip with rfl | ⟨hkp1, hkp2⟩
          · exact h1.trans h3
          · rw [count_plain_eq hkp1 hkp2] at h3; exact h1.trans h3
        subst hst'
        refine ⟨t, hst, htpc, ?_, hfr_dp⟩
        refine ⟨hinv.blen, hinv.blim, hinv.pdLen_eq, ?_, hinv.pdLen_le, hro_le',
          by simpa using ht18, by dsimp only; rw [ht19]; exact congrArg W (by omega),
          by rw [ht20]; exact congrArg W (by simp [DpAction.toBytes]; omega), ht21.trans hinv.x21, ht22,
          keep_inv_outside htfr (fun r hr => by rcases List.mem_singleton.mp hr with rfl; omega)
            hdesc_lo hdesc_hi hinv.desc,
          keep_guard_of_frame htfr (fun r hr b hb => by
            rcases List.mem_singleton.mp hr with rfl; unfold bufAddr; omega) hinv.guard,
          bufs_keep_frame htfr (fun r hr b hb => by
            rcases List.mem_singleton.mp hr with rfl; unfold bufAddr; omega) hinv.bufs_ok hinv.blim,
          dataAt_keep_frame hinv.pd_ok htfr (by dsimp only [SchedState.pdBytes]; rw [hpdL]; have := hinv.pdLen_le; omega) (fun r hr => by
            rcases List.mem_singleton.mp hr with rfl; right; dsimp only [SchedState.pdBytes]; rw [hpdL]; have := hinv.pdLen_le; omega),
          ?_⟩
        · dsimp only [SchedState.roBytes]; rw [List.flatMap_append, List.length_append, hroL]
          simp [roChunkBytes, rowBytes_length]; omega
        · dsimp only [SchedState.roBytes]; rw [List.flatMap_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, roChunkBytes]
          have hkeep : DataAt (st.roOut.flatMap roChunkBytes) 0xff4a40 t :=
            dataAt_keep_frame hinv.ro_ok htfr (by rw [hroL]; omega) (fun r hr => by
              rcases List.mem_singleton.mp hr with rfl; rw [hroL]; right; omega)
          exact joinData hkeep hchunk (by rw [hroL]) (by rw [hroL]; omega)
      · rw [if_neg hcond] at hact; cases hact
  | dpMir src w p k b8 startIdx =>
    dsimp only [actionOK] at hact
    cases hget : st.bufs.getD src none with
    | none => rw [hget] at hact; cases hact
    | some bi =>
      rw [hget] at hact; simp only at hact
      by_cases hcond : src < 9 ∧ w = 54 ∧ b8 = 56 ∧ 4 ≤ startIdx ∧ startIdx < 256 ∧
          startIdx = dpDegree 54 p (k + 1) - 444 ∧ 448 ≤ dpDegree 54 p (k + 1) ∧
          st.pdLen + 449 ≤ 4113 ∧ 8 * b8 ≤ bi.lim ∧
          bi.w = 54 ∧ bi.k = k ∧ (bi.p = p ∨ (k ≤ bi.p ∧ k ≤ p))
      · rw [if_pos hcond] at hact; injection hact with hst'
        obtain ⟨hsrc, rfl, rfl, hsi_lo, hsi_hi, hsi_eq, hdeg448, hpd_le', hlim_le, hbiw, hbik, hbip⟩ := hcond
        simp only [DpAction.toBytes, List.length_cons, List.length_nil] at hoff
        obtain ⟨hw_ge, hw_le, hw1⟩ := hwid_bounds 54 p k (.inr rfl)
        obtain ⟨r0, r1, r2, r3⟩ := hread4 0 (by simp [DpAction.toBytes]) s hinv.desc
        simp only [DpAction.toBytes, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2 r3
        rw [show (BitVec.ofNat 8 (src * 16 + 14)).toNat = src * 16 + 14 by rw [BitVec.toNat_ofNat]; omega] at r1
        rw [show (BitVec.ofNat 8 (widthAt 54 p k)).toNat = widthAt 54 p k by rw [BitVec.toNat_ofNat]; omega] at r2
        rw [show (BitVec.ofNat 8 56).toNat = 56 by rfl] at r3
        have hprev : ∀ i < 8 * 56, s.getMem (W (bufAddr src + 8 * i)) = W (count 54 p k i) := by
          intro i hi
          have h1 := hinv.bufs_ok src hsrc; rw [hget] at h1
          have h2 := h1.1 i (by omega)
          rw [hbiw, hbik] at h2
          rcases hbip with rfl | ⟨hkp1, hkp2⟩
          · exact h2
          · rw [count_plain_eq hkp1 hkp2] at h2; exact h2
        obtain ⟨u, hsu, hupc, hu18, hu19, hu20, hu21, hu22, hufr, huwr⟩ :=
          exec_dp_raw hc hpc hinv.x18 hinv.x19 hinv.x20 hinv.x22 hsrc (.inr (.inl rfl)) hw1 hw_ge hw_le
            (by decide) le_rfl (by omega) (by omega) (by omega) r0 r1 r2 r3 (hinv.guard src hsrc) hprev
            (by dsimp only; rw [if_pos rfl]; exact ⟨by omega, by omega, Or.inr (by unfold bufAddr; omega)⟩)
        rw [if_pos rfl] at hsu hufr huwr
        have hu_desc : DataAt dpDesc descAddr u :=
          keep_inv_outside hufr (fun r hr => by rcases List.mem_singleton.mp hr with rfl; omega)
            hdesc_lo hdesc_hi hinv.desc
        obtain ⟨m0, m1, m2, m3⟩ := hread4 4 (by simp [DpAction.toBytes]) u hu_desc
        simp only [DpAction.toBytes, List.getD_cons_zero, List.getD_cons_succ] at m0 m1 m2 m3
        rw [show (BitVec.ofNat 8 startIdx).toNat = startIdx by rw [BitVec.toNat_ofNat]; omega] at m1
        obtain ⟨t, hst, htpc, ht18, ht19, ht20, ht21, ht22, htfr, htmir⟩ :=
          exec_mir_raw hc hupc hu18 hu19 (by rw [hu20]; exact congrArg W (by omega)) hu22 hsi_lo hsi_hi
            (by omega) (by omega) (by omega) (by omega) m0 m1 m2 m3
        have hfr_u : MemEqOutside dpFrame s u := mem_frame_sub hufr fun r hr => by
          rcases List.mem_singleton.mp hr with rfl
          exact ⟨(0xfea4e0, 0xff2568), by simp [dpFrame], by omega, by omega⟩
        have hfr_t : MemEqOutside dpFrame u t := mem_frame_sub htfr fun r hr => by
          rcases List.mem_singleton.mp hr with rfl
          exact ⟨(0xfea4e0, 0xff2568), by simp [dpFrame], by omega, by omega⟩
        have hfr_dp : MemEqOutside dpFrame s t := mem_frame_trans hfr_u hfr_t
        have hfr_pd : MemEqOutside [(0xfea4e0 + 8 * st.pdLen, 0xfea4e0 + 8 * (st.pdLen + 449))] s t := fun a ha => by
          have hout := ha _ (List.mem_cons_self ..)
          exact (htfr a (by simp; omega)).trans (hufr a (by simp; omega))
        have hchunk : DataAt (PairedDisk.chunk (p, k + 1, 449)) (0xfea4e0 + 8 * st.pdLen) t := by
          rw [chunk_449_eq hdeg448 (by omega)]
          refine joinData ?_ ?_ (by rw [rowBytes_length]) (by rw [rowBytes_length])
          · rw [rowBytes]; apply dataAt_of_words; intro i hi
            rw [rowWords, List.length_map, List.length_range] at hi
            rw [rowWords, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
              Option.getD_some, List.getElem_map, List.getElem_range]
            have hf : t.getMem (W (0xfea4e0 + 8 * st.pdLen + 8 * i)) = u.getMem (W (0xfea4e0 + 8 * st.pdLen + 8 * i)) := by
              apply htfr; simp; omega
            exact hf.trans (huwr i (by omega))
          · apply dataAt_of_words; intro j hj
            rw [List.length_map, List.length_range] at hj
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]),
              Option.getD_some, List.getElem_map, List.getElem_range]
            have h1 := htmir j hj
            rw [show 0xfea4e0 + 8 * st.pdLen + 8 * 444 + 8 * j = 0xfea4e0 + 8 * st.pdLen + 8 * (444 + j) by omega]
            rw [h1, huwr (startIdx - j) (by omega), hsi_eq]
        subst hst'
        refine ⟨t, Steps.of_eq (hsu.trans hst) (by simp [DpAction.steps]) (by simp [DpAction.steps]), htpc, ?_, hfr_dp⟩
        refine ⟨hinv.blen, hinv.blim, ?_, hinv.roLen_eq, hpd_le', hinv.roLen_le,
          by dsimp only; rw [ht18]; exact congrArg W (by omega), ht19,
          by rw [ht20]; exact congrArg W (by simp [DpAction.toBytes]; omega), ht21.trans (hu21.trans hinv.x21), ht22,
          keep_inv_outside hfr_pd (fun r hr => by rcases List.mem_singleton.mp hr with rfl; omega)
            hdesc_lo hdesc_hi hinv.desc,
          keep_guard_of_frame hfr_pd (fun r hr b hb => by
            rcases List.mem_singleton.mp hr with rfl; unfold bufAddr; omega) hinv.guard,
          bufs_keep_frame hfr_pd (fun r hr b hb => by
            rcases List.mem_singleton.mp hr with rfl; unfold bufAddr; omega) hinv.bufs_ok hinv.blim,
          ?_,
          dataAt_keep_frame hinv.ro_ok hfr_pd (by dsimp only [SchedState.roBytes]; rw [hroL]; have := hinv.roLen_le; omega) (fun r hr => by
            rcases List.mem_singleton.mp hr with rfl; left; omega)⟩
        · dsimp only [SchedState.pdBytes]; rw [List.flatMap_append, List.length_append, hpdL]
          simp [pdChunkBytes, PairedDisk.chunk, wordsLE_length, PairedDisk.cells_length]; omega
        · dsimp only [SchedState.pdBytes]; rw [List.flatMap_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pdChunkBytes]
          have hkeep : DataAt (st.pdOut.flatMap pdChunkBytes) 0xfea4e0 t :=
            dataAt_keep_frame hinv.pd_ok hfr_pd (by rw [hpdL]; omega) (fun r hr => by
              rcases List.mem_singleton.mp hr with rfl; rw [hpdL]; right; omega)
          exact joinData hkeep hchunk (by rw [hpdL]) (by rw [hpdL]; omega)
      · rw [if_neg hcond] at hact; cases hact
  | dpRoA src w p k b8 advN =>
    dsimp only [actionOK] at hact
    cases hget : st.bufs.getD src none with
    | none => rw [hget] at hact; cases hact
    | some bi =>
      rw [hget] at hact; simp only at hact
      by_cases hcond : src < 9 ∧ (w = 43 ∨ w = 54) ∧ 6 ≤ b8 ∧ b8 ≤ 56 ∧ advN ≤ 8 * b8 ∧ advN ≤ 444 ∧
          st.roPtr = st.roLen ∧ st.roLen + 8 * b8 ≤ 4266 ∧ st.roLen + advN ≤ 4262 ∧ 8 * b8 ≤ bi.lim ∧
          bi.w = w ∧ bi.k = k ∧ (bi.p = p ∨ (k ≤ bi.p ∧ k ≤ p))
      · rw [if_pos hcond] at hact; injection hact with hst'
        obtain ⟨hsrc, hw4354, hb8_lo, hb8_hi, hadv_b8, hadv444, hroEq, hro_b8, hro_le', hlim_le, hbiw, hbik, hbip⟩ := hcond
        simp only [DpAction.toBytes, List.length_cons, List.length_nil] at hoff
        obtain ⟨hw_ge, hw_le, hw1⟩ := hwid_bounds w p k hw4354
        obtain ⟨r0, r1, r2, r3⟩ := hread4 0 (by simp [DpAction.toBytes]) s hinv.desc
        simp only [DpAction.toBytes, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2 r3
        rw [show (BitVec.ofNat 8 (src * 16 + 15)).toNat = src * 16 + 15 by rw [BitVec.toNat_ofNat]; omega] at r1
        rw [show (BitVec.ofNat 8 (widthAt w p k)).toNat = widthAt w p k by rw [BitVec.toNat_ofNat]; omega] at r2
        rw [show (BitVec.ofNat 8 b8).toNat = b8 by rw [BitVec.toNat_ofNat]; omega] at r3
        have hprev : ∀ i < 8 * b8, s.getMem (W (bufAddr src + 8 * i)) = W (count w p k i) := by
          intro i hi
          have h1 := hinv.bufs_ok src hsrc; rw [hget] at h1
          have h2 := h1.1 i (by omega)
          rw [hbiw, hbik] at h2
          rcases hbip with rfl | ⟨hkp1, hkp2⟩
          · exact h2
          · rw [count_plain_eq hkp1 hkp2] at h2; exact h2
        obtain ⟨u, hsu, hupc, hu18, hu19, hu20, hu21, hu22, hufr, huwr⟩ :=
          exec_dp_raw hc hpc hinv.x18 (by rw [hinv.x19, hroEq]) hinv.x20 hinv.x22 hsrc (.inr (.inr rfl)) hw1 hw_ge hw_le
            hb8_lo hb8_hi (by omega) (by omega) (by omega) r0 r1 r2 r3 (hinv.guard src hsrc) hprev
            (by dsimp only; rw [if_neg (by decide), if_pos rfl]; exact ⟨by omega, by omega, Or.inr (by unfold bufAddr; omega)⟩)
        rw [if_neg (by decide), if_pos rfl] at hsu hufr huwr
        have hu_desc : DataAt dpDesc descAddr u :=
          keep_inv_outside hufr (fun r hr => by rcases List.mem_singleton.mp hr with rfl; omega)
            hdesc_lo hdesc_hi hinv.desc
        obtain ⟨a0, a1, a2, a3⟩ := hread4 4 (by simp [DpAction.toBytes]) u hu_desc
        simp only [DpAction.toBytes, List.getD_cons_zero, List.getD_cons_succ] at a0 a1 a2 a3
        rw [show (BitVec.ofNat 8 (advN % 256)).toNat = advN % 256 by rw [BitVec.toNat_ofNat]; omega] at a1
        rw [show (BitVec.ofNat 8 (advN / 256)).toNat = advN / 256 by rw [BitVec.toNat_ofNat]; omega] at a2
        obtain ⟨t, hst, htpc, ht18, ht19, ht20, ht21, ht22, htmem⟩ :=
          exec_adv_raw hc hupc hu18 hu19 (by rw [hu20]; exact congrArg W (by omega)) hu22 (by omega) (by omega) a0 a1 a2 a3
        have hfr_ro : MemEqOutside [(0xff4a40 + 8 * st.roLen, 0xff4a40 + 8 * st.roLen + 64 * b8)] s t :=
          fun a ha => (htmem a).trans (hufr a ha)
        have hfr_dp : MemEqOutside dpFrame s t := mem_frame_sub hfr_ro fun r hr => by
          rcases List.mem_singleton.mp hr with rfl
          exact ⟨(0xff4a40, 0xffcf90), by simp [dpFrame], by omega, by omega⟩
        have hchunk : DataAt (rowBytes w p (k + 1) advN) (0xff4a40 + 8 * st.roLen) t := by
          rw [rowBytes]; apply dataAt_of_words; intro i hi
          rw [rowWords, List.length_map, List.length_range] at hi
          rw [rowWords, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
            Option.getD_some, List.getElem_map, List.getElem_range]
          exact (htmem _).trans (huwr i (by omega))
        subst hst'
        refine ⟨t, Steps.of_eq (hsu.trans hst) (by simp [DpAction.steps]) (by simp [DpAction.steps]), htpc, ?_, hfr_dp⟩
        refine ⟨hinv.blen, hinv.blim, hinv.pdLen_eq, ?_, hinv.pdLen_le, hro_le',
          ht18, by dsimp only; rw [ht19]; exact congrArg W (by omega),
          by rw [ht20]; exact congrArg W (by simp [DpAction.toBytes]; omega), ht21.trans (hu21.trans hinv.x21), ht22,
          keep_inv_outside hfr_ro (fun r hr => by rcases List.mem_singleton.mp hr with rfl; omega)
            hdesc_lo hdesc_hi hinv.desc,
          keep_guard_of_frame hfr_ro (fun r hr b hb => by
            rcases List.mem_singleton.mp hr with rfl; unfold bufAddr; omega) hinv.guard,
          bufs_keep_frame hfr_ro (fun r hr b hb => by
            rcases List.mem_singleton.mp hr with rfl; unfold bufAddr; omega) hinv.bufs_ok hinv.blim,
          dataAt_keep_frame hinv.pd_ok hfr_ro (by dsimp only [SchedState.pdBytes]; rw [hpdL]; have := hinv.pdLen_le; omega) (fun r hr => by
            rcases List.mem_singleton.mp hr with rfl; right; dsimp only [SchedState.pdBytes]; rw [hpdL]; have := hinv.pdLen_le; omega),
          ?_⟩
        · dsimp only [SchedState.roBytes]; rw [List.flatMap_append, List.length_append, hroL]
          simp [roChunkBytes, rowBytes_length]; omega
        · dsimp only [SchedState.roBytes]; rw [List.flatMap_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, roChunkBytes]
          have hkeep : DataAt (st.roOut.flatMap roChunkBytes) 0xff4a40 t :=
            dataAt_keep_frame hinv.ro_ok hfr_ro (by rw [hroL]; omega) (fun r hr => by
              rcases List.mem_singleton.mp hr with rfl; rw [hroL]; right; omega)
          exact joinData hkeep hchunk (by rw [hroL]) (by rw [hroL]; omega)
      · rw [if_neg hcond] at hact; cases hact
  | dpRoL src w p k b8 outN =>
    dsimp only [actionOK] at hact
    cases hget : st.bufs.getD src none with
    | none => rw [hget] at hact; cases hact
    | some bi =>
      rw [hget] at hact; simp only at hact
      by_cases hcond : src < 9 ∧ (w = 43 ∨ w = 54) ∧ 6 ≤ b8 ∧ b8 ≤ 56 ∧ outN ≤ 8 * b8 ∧ outN ≤ 444 ∧
          st.roPtr = st.roLen ∧ st.roLen + 8 * b8 ≤ 4266 ∧ st.roLen + outN ≤ 4262 ∧ 8 * b8 ≤ bi.lim ∧
          bi.w = w ∧ bi.k = k ∧ (bi.p = p ∨ (k ≤ bi.p ∧ k ≤ p))
      · rw [if_pos hcond] at hact; injection hact with hst'
        obtain ⟨hsrc, hw4354, hb8_lo, hb8_hi, hout_b8, hout444, hroEq, hro_b8, hro_le', hlim_le, hbiw, hbik, hbip⟩ := hcond
        simp only [DpAction.toBytes, List.length_cons, List.length_nil] at hoff
        obtain ⟨hw_ge, hw_le, hw1⟩ := hwid_bounds w p k hw4354
        obtain ⟨r0, r1, r2, r3⟩ := hread4 0 (by simp [DpAction.toBytes]) s hinv.desc
        simp only [DpAction.toBytes, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at r0 r1 r2 r3
        rw [show (BitVec.ofNat 8 (src * 16 + 15)).toNat = src * 16 + 15 by rw [BitVec.toNat_ofNat]; omega] at r1
        rw [show (BitVec.ofNat 8 (widthAt w p k)).toNat = widthAt w p k by rw [BitVec.toNat_ofNat]; omega] at r2
        rw [show (BitVec.ofNat 8 b8).toNat = b8 by rw [BitVec.toNat_ofNat]; omega] at r3
        have hprev : ∀ i < 8 * b8, s.getMem (W (bufAddr src + 8 * i)) = W (count w p k i) := by
          intro i hi
          have h1 := hinv.bufs_ok src hsrc; rw [hget] at h1
          have h2 := h1.1 i (by omega)
          rw [hbiw, hbik] at h2
          rcases hbip with rfl | ⟨hkp1, hkp2⟩
          · exact h2
          · rw [count_plain_eq hkp1 hkp2] at h2; exact h2
        obtain ⟨t, hst, htpc, ht18, ht19, ht20, ht21, ht22, htfr, htwr⟩ :=
          exec_dp_raw hc hpc hinv.x18 (by rw [hinv.x19, hroEq]) hinv.x20 hinv.x22 hsrc (.inr (.inr rfl)) hw1 hw_ge hw_le
            hb8_lo hb8_hi (by omega) (by omega) (by omega) r0 r1 r2 r3 (hinv.guard src hsrc) hprev
            (by dsimp only; rw [if_neg (by decide), if_pos rfl]; exact ⟨by omega, by omega, Or.inr (by unfold bufAddr; omega)⟩)
        rw [if_neg (by decide), if_pos rfl] at hst htfr htwr
        have hfr_dp : MemEqOutside dpFrame s t := mem_frame_sub htfr fun r hr => by
          rcases List.mem_singleton.mp hr with rfl
          exact ⟨(0xff4a40, 0xffcf90), by simp [dpFrame], by omega, by omega⟩
        have hchunk : DataAt (rowBytes w p (k + 1) outN) (0xff4a40 + 8 * st.roLen) t := by
          rw [rowBytes]; apply dataAt_of_words; intro i hi
          rw [rowWords, List.length_map, List.length_range] at hi
          rw [rowWords, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
            Option.getD_some, List.getElem_map, List.getElem_range]
          exact htwr i (by omega)
        subst hst'
        refine ⟨t, hst, htpc, ?_, hfr_dp⟩
        refine ⟨hinv.blen, hinv.blim, hinv.pdLen_eq, ?_, hinv.pdLen_le, hro_le',
          ht18, by rw [ht19, ← hroEq],
          by rw [ht20]; exact congrArg W (by simp [DpAction.toBytes]; omega), ht21.trans hinv.x21, ht22,
          keep_inv_outside htfr (fun r hr => by rcases List.mem_singleton.mp hr with rfl; omega)
            hdesc_lo hdesc_hi hinv.desc,
          keep_guard_of_frame htfr (fun r hr b hb => by
            rcases List.mem_singleton.mp hr with rfl; unfold bufAddr; omega) hinv.guard,
          bufs_keep_frame htfr (fun r hr b hb => by
            rcases List.mem_singleton.mp hr with rfl; unfold bufAddr; omega) hinv.bufs_ok hinv.blim,
          dataAt_keep_frame hinv.pd_ok htfr (by dsimp only [SchedState.pdBytes]; rw [hpdL]; have := hinv.pdLen_le; omega) (fun r hr => by
            rcases List.mem_singleton.mp hr with rfl; right; dsimp only [SchedState.pdBytes]; rw [hpdL]; have := hinv.pdLen_le; omega),
          ?_⟩
        · dsimp only [SchedState.roBytes]; rw [List.flatMap_append, List.length_append, hroL]
          simp [roChunkBytes, rowBytes_length]; omega
        · dsimp only [SchedState.roBytes]; rw [List.flatMap_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, roChunkBytes]
          have hkeep : DataAt (st.roOut.flatMap roChunkBytes) 0xff4a40 t :=
            dataAt_keep_frame hinv.ro_ok htfr (by rw [hroL]; omega) (fun r hr => by
              rcases List.mem_singleton.mp hr with rfl; rw [hroL]; right; omega)
          exact joinData hkeep hchunk (by rw [hroL]) (by rw [hroL]; omega)
      · rw [if_neg hcond] at hact; cases hact

private theorem exec_schedule {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {descAddr : Nat} {retPC : Word}
    (hdesc8 : descAddr % 8 = 0) (hdesc_lo : 0xffcf90 ≤ descAddr) (hdesc_hi : descAddr + 344 ≤ MEMORY_BYTES) :
    ∀ (acts : List DpAction) (off : Nat) (st st' : SchedState) (s : MachineState),
      acts.foldlM actionOK st = some st' →
      (dpDesc.drop off).take (acts.flatMap DpAction.toBytes).length = acts.flatMap DpAction.toBytes →
      off + (acts.flatMap DpAction.toBytes).length ≤ 344 →
      s.pc = pc + 460#64 → Inv descAddr off retPC st s →
      ∃ t, Steps im s (acts.map DpAction.steps).sum (acts.map DpAction.steps).sum t ∧
        t.pc = pc + 460#64 ∧
        Inv descAddr (off + (acts.flatMap DpAction.toBytes).length) retPC st' t ∧
        MemEqOutside dpFrame s t
  | [], off, st, st', s, hfold, _, _, hpc, hinv => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hfold
    subst hfold
    exact ⟨s, Steps.refl _, hpc, by simpa using hinv, fun _ _ => rfl⟩
  | a :: rest, off, st, st', s, hfold, hbytes, hoff, hpc, hinv => by
    simp only [List.foldlM_cons, Option.bind_eq_bind] at hfold
    cases h1 : actionOK st a with
    | none => rw [h1] at hfold; simp at hfold
    | some mid =>
      rw [h1] at hfold; simp only [Option.bind_some] at hfold
      rw [List.flatMap_cons, List.length_append] at hbytes hoff
      have hba : (dpDesc.drop off).take a.toBytes.length = a.toBytes := by
        have h := congrArg (List.take a.toBytes.length) hbytes
        rw [List.take_take, min_eq_left (Nat.le_add_right ..), List.take_left] at h
        exact h
      have hbr : (dpDesc.drop (off + a.toBytes.length)).take (rest.flatMap DpAction.toBytes).length =
          rest.flatMap DpAction.toBytes := by
        have h := congrArg (List.drop a.toBytes.length) hbytes
        rw [List.drop_take, List.drop_drop,
          Nat.add_sub_cancel_left, List.drop_left] at h
        exact h
      obtain ⟨u, hsu, hupc, huinv, hufr⟩ := exec_action hc hdesc8 hdesc_lo hdesc_hi h1 hba (by omega) hpc hinv
      obtain ⟨t, hst, htpc, htinv, htfr⟩ :=
        exec_schedule hc hdesc8 hdesc_lo hdesc_hi rest (off + a.toBytes.length) mid st' u hfold hbr (by omega) hupc huinv
      refine ⟨t, Steps.of_eq (hsu.trans hst) (by simp) (by simp), htpc, ?_, mem_frame_trans hufr htfr⟩
      rw [List.flatMap_cons, List.length_append, ← Nat.add_assoc]
      exact htinv

/-- Main DP table generator theorem: position-independent synthesis of all 67,000 bytes
    (`PairedDisk.block` at `0xfea4e0` and `DpBoot.tables` at `0xff4a40`) in exactly 77,057 cycles. -/
theorem dpGen_run {im : Image} {pc : Word} (hc : CodeAt im pc dpCode)
    {s : MachineState} {descAddr : Nat} {retPC : Word}
    (hpc : s.pc = pc + 436#64)
    (h20 : s.getReg .x20 = W descAddr) (h21 : s.getReg .x21 = retPC)
    (hret_al : retPC &&& ~~~1#64 = retPC)
    (hdesc8 : descAddr % 8 = 0) (hdesc_lo : 0xffcf90 ≤ descAddr) (hdesc_hi : descAddr + 344 ≤ MEMORY_BYTES)
    (hdesc : DataAt dpDesc descAddr s)
    (hscratch : ∀ a : Word, 0xfe0600 ≤ a.toNat → a.toNat < 0xfe9600 → s.getMem a = 0#64) :
    ∃ t, Steps im s 77057 77057 t ∧ t.pc = retPC ∧
      DataAt PairedDisk.block 0xfea4e0 t ∧
      DataAt DpBoot.tables 0xff4a40 t ∧
      MemEqOutside dpFrame s t := by
  have hmem : MEMORY_BYTES = 16777216 := rfl
  -- 1. genInit (6 steps: words 109..114)
  have hcI : CodeAt im (pc + 436#64) genInitCode := CodeAt.sub hc 109 6 (by decide)
  let u1 := genInitBlock.res.st.toState s (genInitBlock.res.pc.eval s + ((pc + 436#64) - 0x1000#64))
  have h1 : Steps im s 6 6 u1 := symRun_reloc genInitBlock (by decide) hcI s hpc trivial
  have hu1_pres : RegsPreserved [.x18, .x19, .x22] s u1 := SymState.regsPreserved rfl s _
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_pc : u1.pc = pc + 460#64 := by
    simp only [u1, SymState.toState_pc, genInitBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hinv0 : Inv descAddr 0 retPC initSched u1 := by
    refine ⟨rfl, fun b hb => by simp only [initSched, List.getD_eq_getElem?_getD, List.getElem?_replicate, hb, ↓reduceIte, Option.getD_some], rfl, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_,
      fun i hi => (hu1_mem _).trans (hdesc i hi), ?_, ?_, fun i hi => by simp [initSched, SchedState.pdBytes] at hi,
      fun i hi => by simp [initSched, SchedState.roBytes] at hi⟩
    · simp only [u1, SymState.toState_getReg, genInitBlock.res, RegFile.get, E.eval]; rfl
    · simp only [u1, SymState.toState_getReg, genInitBlock.res, RegFile.get, E.eval]; rfl
    · simpa using (hu1_pres .x20 (by decide)).trans h20
    · exact (hu1_pres .x21 (by decide)).trans h21
    · simp only [u1, SymState.toState_getReg, genInitBlock.res, RegFile.get, E.eval]
    · intro b hb i hi; rw [hu1_mem]
      exact hscratch _ (by rw [bv_ofNat_toNat_of_lt (by unfold bufAddr; omega)]; unfold bufAddr; omega)
        (by rw [bv_ofNat_toNat_of_lt (by unfold bufAddr; omega)]; unfold bufAddr; omega)
    · intro b hb; simp only [initSched, List.getD_eq_getElem?_getD, List.getElem?_replicate, hb, ↓reduceIte, Option.getD_some]
      intro i hi; rw [hu1_mem]
      exact hscratch _ (by rw [bv_ofNat_toNat_of_lt (by unfold bufAddr; omega)]; unfold bufAddr; omega)
        (by rw [bv_ofNat_toNat_of_lt (by unfold bufAddr; omega)]; unfold bufAddr; omega)
  -- 2. Execute all actions in dpSchedule
  obtain ⟨stF, hfoldF, hpdF, hroF⟩ := finalSched_some
  have hlen_act : (dpSchedule.flatMap DpAction.toBytes).length = 340 := by
    have h := congrArg List.length dpSchedule_bytes
    rw [List.length_append, dpDesc_length] at h; simpa using h
  have hbytes0 : (dpDesc.drop 0).take (dpSchedule.flatMap DpAction.toBytes).length =
      dpSchedule.flatMap DpAction.toBytes := by
    rw [List.drop_zero, ← dpSchedule_bytes, List.take_left]
  obtain ⟨u2, h2, hu2_pc, hu2_inv, hu2_fr⟩ :=
    exec_schedule hc hdesc8 hdesc_lo hdesc_hi dpSchedule 0 initSched stF u1 hfoldF hbytes0 (by omega) hu1_pc hinv0
  -- 3. Stop opcode (3 steps)
  have hstop_b : (u2.getByte (W (descAddr + 340))).zeroExtend 64 = 0#64 := by
    have hb := dataAt_getByte hu2_inv.desc hdesc8 (by rw [dpDesc_length]; exact hdesc_hi)
      (by rw [dpDesc_length]; decide : 340 < dpDesc.length)
    rw [hb]; decide
  obtain ⟨t, h3, htpc, htmem⟩ :=
    read_op_stop hc hu2_pc (by rw [hu2_inv.x20, Nat.zero_add, hlen_act]) (by omega) hstop_b
  have hpd_eq : stF.pdBytes = PairedDisk.block := by
    rw [SchedState.pdBytes, hpdF, pdOut_eq_block]
  have hro_eq : stF.roBytes = DpBoot.tables := by
    rw [SchedState.roBytes, hroF, roOut_eq_tables]
  refine ⟨t, Steps.of_eq ((h1.trans h2).trans h3) dpSchedule_steps dpSchedule_steps,
    by rw [htpc, hu2_inv.x21, hret_al], ?_, ?_,
    fun a ha => (htmem a).trans ((hu2_fr a ha).trans (hu1_mem a))⟩
  · intro i hi; rw [htmem, ← hpd_eq]; exact hu2_inv.pd_ok i (by rwa [hpd_eq])
  · intro i hi; rw [htmem, ← hro_eq]; exact hu2_inv.ro_ok i (by rwa [hro_eq])

end ShrincsGolfCandidate.S2769.Machine.PairedDpGen
