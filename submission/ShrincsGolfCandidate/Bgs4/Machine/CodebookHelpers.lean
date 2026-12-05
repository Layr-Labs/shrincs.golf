import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.SchemeCodec
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
import ShrincsGolfCandidate.Bgs4.Machine.GammaSelect

/-!
# `S = 2,899 B` verified RV64IM specs for the shared codebook subroutines (`CodebookHelpers.lean`)

EXT-7 port of the Wave D `CodebookHelpers.lean` onto the `2,899 B` images. Relocatable RV64IM
specifications shared identically between `signImage` and `verifyImage`:
1. `bgsBuildDp_spec`: `bgs_build_dp` (`41` insns, `≤ 15429` steps = cycles), populates `ADDR_DP`
   (`64`-byte rows, `BgsDpTableAt`) matching `Codebook.bgsDp m rem` for all `m ≤ 7`, `rem ≤ BGS_E = 16`
   (D180 caps `[3,4,5,6,7,7,8]`).
2. `bgsUnrank_spec`: `bgs_unrank` (`31` insns, `≤ 800` cycles), writes `(bgsUnrank rank j).val`
   to `ADDR_DIGITS + j` for `j : Fin 7`.
3. `bgsCheckHMsg_spec`: `bgs_check_hmsg` (`44` insns, `≤ 42` steps = cycles, zero memory writes),
   returns `1` iff `hmsgGateOk ans` (40-bit `gate40 < T_GATE = 15,441,834`, layer-3 leaf `< 416`,
   `W2, W3 < BGS_LIM4`) else `0`; `decodeHMsg_isSome_iff_gateOk` identifies it with `Codebook.decodeHMsg`.
4. `bgsExtractRanks_spec`: `bgs_extract_ranks` (`55` insns, `160` steps, `214` cycles), writes the `8`
   base-`5352` rank indices `k_s` and replaces each by `d180Sel k_s = (d180SelFin k_s).val` through the D180
   select table at `SEL_BASE = 0xffd630` (`SelTableAt`); no rejection, no return value.
5. `decodeWots_spec`: `decode_wots` (`72` insns, `≤ 460` steps / `≤ 546` cycles; SIGN-CAP tightened from `610`), unified table-driven
   WOTS+C decoder for all 4 hypertree layers (`489 / 2^136` hit on the 72-bit `w1'`, `LIMHI = 35 / 24`),
   matching `Codebook.decodeHWots l ans` and `Scheme.step1Idx`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.GammaSelect
open scoped BigOperators

set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

/-! ### 0. Shared Arithmetic, BitVec & Memory Helper Lemmas -/

private theorem bv_ult_eq (a b : Word) : BitVec.ult a b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

private theorem pc_setPC (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
private theorem getByte_setPC (s : MachineState) (p a : Word) : (s.setPC p).getByte a = s.getByte a := rfl
private theorem getHalfword_setPC (s : MachineState) (p a : Word) : (s.setPC p).getHalfword a = s.getHalfword a := rfl

private theorem rv64_divu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n / d) := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1
    simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

private theorem rv64_remu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n % d) := by
  unfold rv64_remu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1
    simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hd0) hd)]

private theorem accessValid_dp_hw {off : Nat} (hoff : off + 2 ≤ 512) (hal : off % 2 = 0) :
    accessValid (ADDR_DP + BitVec.ofNat 64 off) 2 = true := by
  rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 2
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem accessValid_ccap_byte {j : Nat} (hj : j < 8) :
    accessValid (ADDR_CCAP + BitVec.ofNat 64 j) 1 = true := by
  rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by omega)

private theorem accessValid_digits_byte {n : Nat} (hn : n < 24) :
    accessValid (ADDR_DIGITS + BitVec.ofNat 64 n) 1 = true := by
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by omega)

private theorem accessValid_ranks_hw {idx : Nat} (hidx : idx < 8) :
    accessValid (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) 2 = true := by
  rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 2
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem digits_addr_ne {a b : Nat} (ha : a < 24) (hb : b < 24) (hne : a ≠ b) :
    ADDR_DIGITS + BitVec.ofNat 64 a ≠ ADDR_DIGITS + BitVec.ofNat 64 b := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem dp_addr_ne {a b : Nat} (ha : a < 512) (hb : b < 512) (hne : a ≠ b) :
    ADDR_DP + BitVec.ofNat 64 a ≠ ADDR_DP + BitVec.ofNat 64 b := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem ranks_addr_ne {a b : Nat} (ha : a < 8) (hb : b < 8) (hne : a ≠ b) :
    ADDR_RANKS + BitVec.ofNat 64 (2 * a) ≠ ADDR_RANKS + BitVec.ofNat 64 (2 * b) := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem getHalfword_of_zero_mem {s : MachineState} {a : Word}
    (hz : s.getMem (alignToDword a) = 0#64) :
    s.getHalfword a = 0#16 := by
  unfold MachineState.getHalfword
  rw [hz]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [extractHalfword_getLsbD]

private theorem bgsDp_le_N : ∀ m ≤ 7, ∀ rem ≤ BGS_E, bgsDp m rem ≤ BGS_N := by
  have hfast : ∀ m < 8, ∀ rem < 18, (bgsDpFast m).getD rem 0 ≤ BGS_N := by decide
  intro m hm rem hrem
  rw [bgsDp_eq_fast m rem hrem]
  exact hfast m (by omega) rem (by unfold BGS_E at hrem; omega)

private theorem bv_ofNat_shl5_eq {k : Nat} (_hk : 32 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((5#64 : Word).toNat % 64)) = BitVec.ofNat 64 (32 * k) := by
  simpa [show (5#64 : Word).toNat % 64 = 5 by rfl, show 2 ^ 5 = 32 by decide, Nat.mul_comm] using bv_ofNat_shl k 5

private theorem bv_ofNat_shl6_eq {k : Nat} (_hk : 64 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((6#64 : Word).toNat % 64)) = BitVec.ofNat 64 (64 * k) := by
  simpa [show (6#64 : Word).toNat % 64 = 6 by rfl, show 2 ^ 6 = 64 by decide, Nat.mul_comm] using bv_ofNat_shl k 6

private theorem bv_ofNat_shl1_eq {k : Nat} (_hk : 2 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (2 * k) := by
  simpa [show (1#64 : Word).toNat % 64 = 1 by rfl, show 2 ^ 1 = 2 by decide, Nat.mul_comm] using bv_ofNat_shl k 1

private theorem bv_ofNat_shl7_eq {k : Nat} :
    (BitVec.ofNat 64 k <<< ((7#64 : Word).toNat % 64)) = BitVec.ofNat 64 (128 * k) := by
  simpa [show (7#64 : Word).toNat % 64 = 7 by rfl, show 2 ^ 7 = 128 by decide, Nat.mul_comm] using bv_ofNat_shl k 7

private theorem bgsCap_val_lt_256 (j : Nat) : bgsCap j < 256 := by
  have h := bgsCap_le_nine j; omega

/-! ============================================================================
    SECTION 1: `bgs_build_dp` (`41` insns, shared between `sign` and `verify`)
    ============================================================================ -/

/-- `ADDR_DP + 64*m + 2*rem` holds `bgsDp m rem` as a 16-bit unsigned halfword (`m ≤ 7, rem ≤ 16`). -/
def BgsDpTableAt (s : MachineState) : Prop :=
  ∀ m ≤ 7, ∀ rem ≤ BGS_E,
    (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem))).toNat = bgsDp m rem

/-- Exact set of registers clobbered by `bgs_build_dp`. -/
def bgsBuildDpClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31]

/-- Memory range written by `bgs_build_dp`: `ADDR_DP[0..512)` (`[0x1400, 0x1600)`). -/
def bgsBuildDpMem : List (Nat × Nat) := [(0x1400, 0x1600)]


def bgsUnrankClob : List Reg := bgsBuildDpClob
def bgsUnrankMem : List (Nat × Nat) := [(0x1300, 0x1308)]

section NewUnrankSec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open scoped BigOperators

set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

/-- The 26-word `bgs_unrank` rewrite.
```
 0  lui  t0, 0x1          13  add  t5, a3, t6
 1  addi t0, t0, 1024     14  lhu  t5, 0(t5)
 2  li   t2, 16           15  bltu a0, t5, bu_found
 3  li   t3, 0            16  sub  a0, a0, t5
 4  li   a1, 6            17  addi t4, t4, 1
 5  add  t4, t0, t3       18  j    bu_d
 6  lbu  a2, -224(t4)     19  add  t5, t0, t3        (bu_found)
 7  sub  a3, a1, t3       20  sb   t4, -256(t5)
 8  slli a3, a3, 6        21  sub  t2, t2, t4
 9  add  a3, a3, t0       22  addi t3, t3, 1
10  li   t4, 0            23  blt  t3, a1, bu_j
11  sub  t6, t2, t4       24  sb   t2, -250(t0)
12  slli t6, t6, 1        25  ret
```
-/
def newUnrankCode : List (BitVec 32) := [
  0x000012b7#32, 0x40028293#32, 0x01000393#32, 0x00000e13#32, 0x00600593#32, 0x01c28eb3#32,
  0xf20ec603#32, 0x41c586b3#32, 0x00669693#32, 0x005686b3#32, 0x00000e93#32, 0x41d38fb3#32,
  0x001f9f93#32, 0x01f68f33#32, 0x000f5f03#32, 0x01e56863#32, 0x41e50533#32, 0x001e8e93#32,
  0xfe5ff06f#32, 0x01c28f33#32, 0xf1df0023#32, 0x41d383b3#32, 0x001e0e13#32, 0xfabe4ce3#32,
  0xf0728323#32, 0x00008067#32]

/-! ### 0. Helper lemmas (copies of private `CodebookHelpers` lemmas, prefix `nur_`) -/

private theorem nur_bv_ult_eq (a b : Word) : BitVec.ult a b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

private theorem nur_pc_setPC (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
private theorem nur_getByte_setPC (s : MachineState) (p a : Word) :
    (s.setPC p).getByte a = s.getByte a := rfl

private theorem nur_accessValid_dp_hw {off : Nat} (hoff : off + 2 ≤ 512) (hal : off % 2 = 0) :
    accessValid (ADDR_DP + BitVec.ofNat 64 off) 2 = true := by
  rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 2
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem nur_accessValid_ccap_byte {j : Nat} (hj : j < 8) :
    accessValid (ADDR_CCAP + BitVec.ofNat 64 j) 1 = true := by
  rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by omega)

private theorem nur_accessValid_digits_byte {n : Nat} (hn : n < 24) :
    accessValid (ADDR_DIGITS + BitVec.ofNat 64 n) 1 = true := by
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by omega)

private theorem nur_digits_addr_ne {a b : Nat} (ha : a < 24) (hb : b < 24) (hne : a ≠ b) :
    ADDR_DIGITS + BitVec.ofNat 64 a ≠ ADDR_DIGITS + BitVec.ofNat 64 b := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem nur_bgsDp_le_N : ∀ m ≤ 7, ∀ rem ≤ BGS_E, bgsDp m rem ≤ BGS_N := by
  have hfast : ∀ m < 8, ∀ rem < 18, (bgsDpFast m).getD rem 0 ≤ BGS_N := by decide
  intro m hm rem hrem
  rw [bgsDp_eq_fast m rem hrem]
  exact hfast m (by omega) rem (by unfold BGS_E at hrem; omega)

private theorem nur_bv_ofNat_shl6_eq {k : Nat} (_hk : 64 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((6#64 : Word).toNat % 64)) = BitVec.ofNat 64 (64 * k) := by
  simpa [show (6#64 : Word).toNat % 64 = 6 by rfl, show 2 ^ 6 = 64 by decide, Nat.mul_comm] using
    bv_ofNat_shl k 6

private theorem nur_bv_ofNat_shl1_eq {k : Nat} (_hk : 2 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (2 * k) := by
  simpa [show (1#64 : Word).toNat % 64 = 1 by rfl, show 2 ^ 1 = 2 by decide, Nat.mul_comm] using
    bv_ofNat_shl k 1

private theorem nur_setByte_digits_unrankMem (s : MachineState) {n : Nat} (hn : n < 8) (b : BitVec 8) :
    MemEqOutside bgsUnrankMem s (s.setByte (ADDR_DIGITS + BitVec.ofNat 64 n) b) := by
  apply setByte_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1300, 0x1308) (by simp [bgsUnrankMem])
  rw [heq, alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem nur_bgsUnrankStep_bounds (m rem cap : Nat) :
    ∀ (fuel d r : Nat), d + fuel = cap + 1 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then bgsDp m (rem - (d + k)) else 0) →
      let p := bgsUnrankStep m rem r d fuel
      d ≤ p.1 ∧ p.1 ≤ cap ∧ p.1 ≤ rem ∧ p.2 < bgsDp m (rem - p.1) := by
  intro fuel
  induction fuel with
  | zero => intro d r _ hr; simp at hr
  | succ fuel ih =>
    intro d r hdf hr
    rw [Finset.sum_range_succ'] at hr
    simp only [Nat.add_zero] at hr
    unfold bgsUnrankStep
    by_cases hlt : r < (if d ≤ rem then bgsDp m (rem - d) else 0)
    · simp only [hlt, ↓reduceIte]
      have hdrem : d ≤ rem := by by_contra h; simp [h] at hlt
      simp only [hdrem, ↓reduceIte] at hlt
      exact ⟨le_rfl, by omega, hdrem, hlt⟩
    · simp only [hlt, ↓reduceIte]
      set c := if d ≤ rem then bgsDp m (rem - d) else 0
      have hrc : r - c < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then bgsDp m (rem - (d + 1 + k)) else 0 := by
        have hsum : (∑ k ∈ Finset.range fuel,
            if d + (k + 1) ≤ rem then bgsDp m (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel, if d + 1 + k ≤ rem then bgsDp m (rem - (d + 1 + k)) else 0 :=
          Finset.sum_congr rfl fun k _ => by rw [show d + (k + 1) = d + 1 + k by omega]
        omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (d + 1) (r - c) (by omega) hrc
      exact ⟨by omega, h2, h3, h4⟩

/-! ### 1. New decodings and `DP`-relative address arithmetic -/

private theorem nur_decode_lhu_x30_x30_0 :
    decodeInstruction 0x000f5f03#32 = some (.base (.LHU .x30 .x30 0#12)) := rfl
private theorem nur_decode_lbu_x12_x29_m224 :
    decodeInstruction 0xf20ec603#32 = some (.base (.LBU .x12 .x29 0xf20#12)) := rfl
private theorem nur_decode_sb_x30_x29_m256 :
    decodeInstruction 0xf1df0023#32 = some (.base (.SB .x30 .x29 0xf00#12)) := rfl
private theorem nur_decode_sb_x5_x7_m250 :
    decodeInstruction 0xf0728323#32 = some (.base (.SB .x5 .x7 0xf06#12)) := rfl

/-- `DP + j - 224 = C_CAP + j`. -/
private theorem nur_ccap_addr (j : Nat) :
    ADDR_DP + BitVec.ofNat 64 j + signExtend12 0xf20#12 = ADDR_CCAP + BitVec.ofNat 64 j := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 j), ← BitVec.add_assoc,
    show ADDR_DP + signExtend12 0xf20#12 = ADDR_CCAP from rfl]

/-- `DP + j - 256 = DIGITS + j`. -/
private theorem nur_digits_addr (j : Nat) :
    ADDR_DP + BitVec.ofNat 64 j + signExtend12 0xf00#12 = ADDR_DIGITS + BitVec.ofNat 64 j := by
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 j), ← BitVec.add_assoc,
    show ADDR_DP + signExtend12 0xf00#12 = ADDR_DIGITS from rfl]

/-- `DP - 250 = DIGITS + 6`. -/
private theorem nur_digits6_addr :
    ADDR_DP + signExtend12 0xf06#12 = ADDR_DIGITS + BitVec.ofNat 64 6 := rfl

/-! ### 2. Symbolic basic blocks -/

private def nuBlkInit      : List (BitVec 32) := (newUnrankCode.drop 0).take 5
private def nuBlkJAddr     : List (BitVec 32) := (newUnrankCode.drop 5).take 1
private def nuBlkJSetup    : List (BitVec 32) := (newUnrankCode.drop 7).take 4
private def nuBlkDAddr     : List (BitVec 32) := (newUnrankCode.drop 11).take 3
private def nuBlkDBr       : List (BitVec 32) := (newUnrankCode.drop 15).take 1
private def nuBlkDStep     : List (BitVec 32) := (newUnrankCode.drop 16).take 3
private def nuBlkFoundAddr : List (BitVec 32) := (newUnrankCode.drop 19).take 1
private def nuBlkJNext     : List (BitVec 32) := (newUnrankCode.drop 21).take 3

shrincs_block nuSymInit      := symRun {} nuBlkInit 0x1000#64 8
shrincs_block nuSymJAddr     := symRun {} nuBlkJAddr 0x1000#64 4
shrincs_block nuSymJSetup    := symRun {} nuBlkJSetup 0x1000#64 8
shrincs_block nuSymDAddr     := symRun {} nuBlkDAddr 0x1000#64 6
shrincs_block nuSymDBr       := symRun {} nuBlkDBr 0x1000#64 4
shrincs_block nuSymDStep     := symRun {} nuBlkDStep 0x1000#64 6
shrincs_block nuSymFoundAddr := symRun {} nuBlkFoundAddr 0x1000#64 4
shrincs_block nuSymJNext     := symRun {} nuBlkJNext 0x1000#64 6

private theorem nuIndepInit      : allPcIndep nuBlkInit = true := rfl
private theorem nuIndepJAddr     : allPcIndep nuBlkJAddr = true := rfl
private theorem nuIndepJSetup    : allPcIndep nuBlkJSetup = true := rfl
private theorem nuIndepDAddr     : allPcIndep nuBlkDAddr = true := rfl
private theorem nuIndepDBr       : allPcIndep nuBlkDBr = true := rfl
private theorem nuIndepDStep     : allPcIndep nuBlkDStep = true := rfl
private theorem nuIndepFoundAddr : allPcIndep nuBlkFoundAddr = true := rfl
private theorem nuIndepJNext     : allPcIndep nuBlkJNext = true := rfl

private theorem nuPresInit      : regFilePreserved [.x5, .x7, .x11, .x28] nuSymInit.res.st.regs = true := rfl
private theorem nuPresJAddr     : regFilePreserved [.x29] nuSymJAddr.res.st.regs = true := rfl
private theorem nuPresJSetup    : regFilePreserved [.x13, .x29] nuSymJSetup.res.st.regs = true := rfl
private theorem nuPresDAddr     : regFilePreserved [.x30, .x31] nuSymDAddr.res.st.regs = true := rfl
private theorem nuPresDBr       : regFilePreserved [] nuSymDBr.res.st.regs = true := rfl
private theorem nuPresDStep     : regFilePreserved [.x10, .x29] nuSymDStep.res.st.regs = true := rfl
private theorem nuPresFoundAddr : regFilePreserved [.x30] nuSymFoundAddr.res.st.regs = true := rfl
private theorem nuPresJNext     : regFilePreserved [.x7, .x28] nuSymJNext.res.st.regs = true := rfl

private theorem nuMemNilInit      : nuSymInit.res.st.mem = [] := rfl
private theorem nuMemNilJAddr     : nuSymJAddr.res.st.mem = [] := rfl
private theorem nuMemNilJSetup    : nuSymJSetup.res.st.mem = [] := rfl
private theorem nuMemNilDAddr     : nuSymDAddr.res.st.mem = [] := rfl
private theorem nuMemNilDBr       : nuSymDBr.res.st.mem = [] := rfl
private theorem nuMemNilDStep     : nuSymDStep.res.st.mem = [] := rfl
private theorem nuMemNilFoundAddr : nuSymFoundAddr.res.st.mem = [] := rfl
private theorem nuMemNilJNext     : nuSymJNext.res.st.mem = [] := rfl

/-! ### 3. Inner search loop `bu_d` (`words 11..18`, exits at `word 19`) -/

private theorem nur_d_loop {image : Image} {base : Word}
    (hcode : CodeAt image base newUnrankCode)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) nuBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) nuBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) nuBlkDStep)
    (hlhu_code : newUnrankCode[14]? = some 0x000f5f03#32)
    (j rem : Nat) (hj : j < 6) (hrem : rem ≤ BGS_E) :
    ∀ (fuel d r : Nat) (s : MachineState),
      d + fuel = bgsCap j + 1 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) →
      BgsDpTableAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 11) →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x13 = ADDR_DP + BitVec.ofNat 64 (64 * (6 - j)) →
      s.getReg .x29 = BitVec.ofNat 64 d →
      let p := bgsUnrankStep (6 - j) rem r d fuel
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 8 * fuel ∧ c ≤ 8 * fuel ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 19) ∧
        t.getReg .x10 = BitVec.ofNat 64 p.2 ∧
        t.getReg .x29 = BitVec.ofNat 64 p.1 ∧
        RegsPreserved [.x10, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro fuel
  induction fuel with
  | zero => intro d r s _ hr; simp at hr
  | succ fuel ih =>
    intro d r s hdf hr hdp hpc hx7 hx10 hx13 hx29
    have hd_le_rem : d ≤ rem := by
      by_contra hgt
      have hz : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        simp [show ¬ (d + k ≤ rem) by omega]
      omega
    have hcap5 : bgsCap j ≤ 9 := bgsCap_le_nine j
    have hd_le5 : d ≤ 9 := by omega
    have hrem_d : rem - d ≤ BGS_E := by omega
    -- 1. nuBlkDAddr (3 steps): x30 = ADDR_DP + 64*(6-j) + 2*(rem-d)
    have hstAddr := symRun_reloc nuSymDAddr nuIndepDAddr hsubDAddr s hpc trivial
    set s1 := nuSymDAddr.res.st.toState s
      (nuSymDAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
    have hregs1 : RegsPreserved [.x30, .x31] s s1 := SymState.regsPreserved nuPresDAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil nuMemNilDAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 14) := by
      simp only [s1, SymState.toState_pc, nuSymDAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 0xc#64
    have hrem_sub : BitVec.ofNat 64 rem - BitVec.ofNat 64 d = BitVec.ofNat 64 (rem - d) :=
      bv_ofNat_sub hd_le_rem (by unfold BGS_E at hrem; omega)
    have hs1_x30 : s1.getReg .x30 = ADDR_DP + BitVec.ofNat 64 (64 * (6 - j) + 2 * (rem - d)) := by
      simp only [s1, SymState.toState_getReg, nuSymDAddr.res, RegFile.get, E.eval, BinOp.eval,
        CmpOp.eval, hx7, hx13, hx29, hrem_sub]
      rw [nur_bv_ofNat_shl1_eq (by unfold BGS_E at hrem; omega), BitVec.add_assoc, bv_ofNat_add]
    -- 2. lhu x30, 0(x30) (1 step)
    have hfetch_lhu : fetch image s1 = some (.base (.LHU .x30 .x30 0#12)) := by
      rw [CodeAt.fetch_at hcode 14 0x000f5f03#32 hlhu_code s1 hs1_pc, nur_decode_lhu_x30_x30_0]
    have hvalid_lhu : accessValid (s1.getReg .x30 + signExtend12 0#12) 2 = true := by
      rw [hs1_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact nur_accessValid_dp_hw (by unfold BGS_E at hrem; omega) (by omega)
    have hstLhu := Steps.of_lhu hfetch_lhu hvalid_lhu
    set s2 := (s1.setReg .x30 ((s1.getHalfword (s1.getReg .x30 + signExtend12 0#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x30, .x31] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x30 ∈ [.x30, .x31]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (fun _ h => h) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 15) := by
      simp only [s2, nur_pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    set cVal := bgsDp (6 - j) (rem - d)
    have hc_le : cVal ≤ BGS_N := nur_bgsDp_le_N (6 - j) (by omega) (rem - d) hrem_d
    have hr_lt64 : r < 2 ^ 64 := by
      have hsum_le : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) ≤ (fuel + 1) * BGS_N := by
        calc (∑ k ∈ Finset.range (fuel + 1), if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0)
            ≤ ∑ _k ∈ Finset.range (fuel + 1), BGS_N := by
              apply Finset.sum_le_sum; intro k _
              split_ifs with hle
              · exact nur_bgsDp_le_N (6 - j) (by omega) (rem - (d + k)) (by omega)
              · exact Nat.zero_le _
          _ = (fuel + 1) * BGS_N := by simp
      unfold BGS_N at hsum_le; omega
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 cVal := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide),
        hs1_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, show s1.getHalfword _ = s.getHalfword _ by
        unfold MachineState.getHalfword; rw [hmem1]]
      rw [hdp (6 - j) (by omega) (rem - d) hrem_d, bv_ofNat_toNat_of_lt (by unfold BGS_N at hc_le; omega)]
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 r := (hregs2 .x10 (by decide)).trans hx10
    -- 3. nuBlkDBr (1 step): bltu x10, x30, bu_found
    have hstBr := symRun_reloc nuSymDBr nuIndepDBr hsubDBr s2 hs2_pc trivial
    set s3 := nuSymDBr.res.st.toState s2
      (nuSymDBr.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
    have hregs3 : RegsPreserved [.x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved nuPresDBr s2 _) (fun _ h => h) (by simp)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil nuMemNilDBr s2 _ a).trans (hmem2 a)
    have hult : BitVec.ult (BitVec.ofNat 64 r) (BitVec.ofNat 64 cVal) = decide (r < cVal) := by
      rw [nur_bv_ult_eq, bv_ofNat_toNat_of_lt hr_lt64,
          bv_ofNat_toNat_of_lt (by unfold BGS_N at hc_le; omega)]
    by_cases hlt : r < cVal
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
        simp only [s3, SymState.toState_pc, nuSymDBr.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x10,
          hs2_x30, hult, hlt, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x10#64
      have hstep_eq : bgsUnrankStep (6 - j) rem r d (fuel + 1) = (d, r) := by
        simp [bgsUnrankStep, hd_le_rem, cVal, hlt]
      refine ⟨5, 5, s3, by omega, by omega,
        Steps.of_eq ((hstAddr.trans hstLhu).trans hstBr) rfl rfl,
        hs3_pc,
        by rw [hstep_eq]; exact (hregs3 .x10 (by decide)).trans hx10,
        by rw [hstep_eq]; exact (hregs3 .x29 (by decide)).trans hx29,
        hregs3.mono (by decide), hmem3⟩
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 16) := by
        simp only [s3, SymState.toState_pc, nuSymDBr.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x10,
          hs2_x30, hult, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 4#64
      -- 4. nuBlkDStep (3 steps): x10 := r - cVal, x29 := d + 1, j bu_d
      have hstStep := symRun_reloc nuSymDStep nuIndepDStep hsubDStep s3 hs3_pc trivial
      set s4 := nuSymDStep.res.st.toState s3
        (nuSymDStep.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
      have hregs4 : RegsPreserved [.x10, .x29, .x30, .x31] s s4 :=
        hregs3.trans (SymState.regsPreserved nuPresDStep s3 _) (by decide) (by decide)
      have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil nuMemNilDStep s3 _ a).trans (hmem3 a)
      have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 11) := by
        simp only [s4, SymState.toState_pc, nuSymDStep.res, E.eval, BinOp.eval, CmpOp.eval]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0xffffffffffffffec#64
      have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 r := (hregs3 .x10 (by decide)).trans hx10
      have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 cVal :=
        (SymState.regsPreserved nuPresDBr s2 _ .x30 (by decide)).trans hs2_x30
      have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 d := (hregs3 .x29 (by decide)).trans hx29
      have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 (r - cVal) := by
        simp only [s4, SymState.toState_getReg, nuSymDStep.res, RegFile.get, E.eval, BinOp.eval,
          CmpOp.eval, hs3_x10, hs3_x30]
        exact bv_ofNat_sub (by omega) hr_lt64
      have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
        simp only [s4, SymState.toState_getReg, nuSymDStep.res, RegFile.get, E.eval, BinOp.eval,
          CmpOp.eval, hs3_x29, show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
      have hrc : r - cVal < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then bgsDp (6 - j) (rem - (d + 1 + k)) else 0 := by
        rw [Finset.sum_range_succ'] at hr
        simp only [Nat.add_zero, hd_le_rem, ↓reduceIte] at hr
        have hsh : (∑ k ∈ Finset.range fuel,
            if d + (k + 1) ≤ rem then bgsDp (6 - j) (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel, if d + 1 + k ≤ rem then bgsDp (6 - j) (rem - (d + 1 + k)) else 0 :=
          Finset.sum_congr rfl fun k _ => by rw [show d + (k + 1) = d + 1 + k by omega]
        rw [hsh] at hr; omega
      have hdp4 : BgsDpTableAt s4 := fun m' hm' rem' hrem' => by
        unfold MachineState.getHalfword; rw [hmem4]; exact hdp m' hm' rem' hrem'
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx10, htx29, hrtail, htmem⟩ :=
        ih (d + 1) (r - cVal) s4 (by omega) hrc hdp4 hs4_pc
          ((hregs4 .x7 (by decide)).trans hx7) hs4_x10
          ((hregs4 .x13 (by decide)).trans hx13) hs4_x29
      have hstep_eq : bgsUnrankStep (6 - j) rem r d (fuel + 1) =
          bgsUnrankStep (6 - j) rem (r - cVal) (d + 1) fuel := by
        simp [bgsUnrankStep, hd_le_rem, cVal, hlt]
      refine ⟨8 + kt, 8 + ct, t, by omega, by omega,
        Steps.of_eq (((hstAddr.trans hstLhu).trans hstBr).trans hstStep |>.trans hstTail)
          (by simp only [nuSymDAddr.res, nuSymDBr.res, nuSymDStep.res]; try omega)
          (by simp only [nuSymDAddr.res, nuSymDBr.res, nuSymDStep.res]; try omega),
        htpc, by rw [hstep_eq]; exact htx10, by rw [hstep_eq]; exact htx29,
        hregs4.trans hrtail (fun _ h => h) (fun _ h => h),
        fun a => (htmem a).trans (hmem4 a)⟩

/-! ### 4. Outer coordinate loop `bu_j` (`words 5..23`, exits at `word 24`) -/

private theorem nur_j_loop {image : Image} {base : Word}
    (hcode : CodeAt image base newUnrankCode)
    (hsubJAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) nuBlkJAddr)
    (hsubJSetup : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) nuBlkJSetup)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) nuBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) nuBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) nuBlkDStep)
    (hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) nuBlkFoundAddr)
    (hsubJNext : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) nuBlkJNext)
    (hlbu_code : newUnrankCode[6]? = some 0xf20ec603#32)
    (hlhu_code : newUnrankCode[14]? = some 0x000f5f03#32)
    (hsb_code  : newUnrankCode[20]? = some 0xf1df0023#32) :
    ∀ (remJ j rem r : Nat) (s : MachineState),
      j + remJ = 6 → 1 ≤ remJ → rem ≤ BGS_E → r < bgsDp (remJ + 1) rem →
      BgsDpTableAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 5) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x11 = 6#64 →
      s.getReg .x28 = BitVec.ofNat 64 j →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 128 * remJ ∧ c ≤ 128 * remJ ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
        t.getReg .x5 = ADDR_DP ∧
        t.getReg .x7 = BitVec.ofNat 64 (bgsUnrankRec (remJ + 1) rem r ⟨remJ, by omega⟩) ∧
        (∀ i : Fin (remJ + 1), i.val < remJ →
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (j + i.val))).toNat =
            bgsUnrankRec (remJ + 1) rem r i) ∧
        (∀ idx < j, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x7, .x10, .x12, .x13, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside bgsUnrankMem s t := by
  intro remJ
  induction remJ with
  | zero => intro j rem r s _ hpos; omega
  | succ remJ ih =>
    intro j rem r s hjr _ hrem hr hdp hpc hx5 hx7 hx10 hx11 hx28
    have hj6 : j < 6 := by omega
    have h6j : 6 - j = remJ + 1 := by omega
    -- 1. nuBlkJAddr (1 step): x29 = ADDR_DP + j
    have hstJAddr := symRun_reloc nuSymJAddr nuIndepJAddr hsubJAddr s hpc trivial
    set s1 := nuSymJAddr.res.st.toState s
      (nuSymJAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 5) - 0x1000#64))
    have hregs1 : RegsPreserved [.x29] s s1 := SymState.regsPreserved nuPresJAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil nuMemNilJAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 6) := by
      simp only [s1, SymState.toState_pc, nuSymJAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 5)) 4#64
    have hs1_x29 : s1.getReg .x29 = ADDR_DP + BitVec.ofNat 64 j := by
      simp only [s1, SymState.toState_getReg, nuSymJAddr.res, RegFile.get, E.eval, BinOp.eval,
        CmpOp.eval, hx5, hx28]
    -- 2. lbu x12, -224(x29) (1 step): x12 = C_CAP[j] (unused afterwards)
    have hfetch_lbu : fetch image s1 = some (.base (.LBU .x12 .x29 0xf20#12)) := by
      rw [CodeAt.fetch_at hcode 6 0xf20ec603#32 hlbu_code s1 hs1_pc, nur_decode_lbu_x12_x29_m224]
    have hvalid_lbu : accessValid (s1.getReg .x29 + signExtend12 0xf20#12) 1 = true := by
      rw [hs1_x29, nur_ccap_addr]
      exact nur_accessValid_ccap_byte (by omega)
    have hstLbu := Steps.of_lbu hfetch_lbu hvalid_lbu
    set s2 := (s1.setReg .x12 ((s1.getByte (s1.getReg .x29 + signExtend12 0xf20#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x12, .x29] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x12 ∈ [.x12, .x29]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (by decide) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 7) := by
      simp only [s2, nur_pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    -- 3. nuBlkJSetup (4 steps): x13 = ADDR_DP + 64*(6-j), x29 = 0
    have hstJS := symRun_reloc nuSymJSetup nuIndepJSetup hsubJSetup s2 hs2_pc trivial
    set s3 := nuSymJSetup.res.st.toState s2
      (nuSymJSetup.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64))
    have hregs3 : RegsPreserved [.x12, .x13, .x29] s s3 :=
      hregs2.trans (SymState.regsPreserved nuPresJSetup s2 _) (by decide) (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil nuMemNilJSetup s2 _ a).trans (hmem2 a)
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 11) := by
      simp only [s3, SymState.toState_pc, nuSymJSetup.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 7)) 0x10#64
    have h6j_sub : 6#64 - BitVec.ofNat 64 j = BitVec.ofNat 64 (6 - j) := by
      rw [show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
      exact bv_ofNat_sub (by omega) (by decide)
    have hs3_x13 : s3.getReg .x13 = ADDR_DP + BitVec.ofNat 64 (64 * (6 - j)) := by
      have h2x5 : s2.getReg .x5 = ADDR_DP := (hregs2 .x5 (by decide)).trans hx5
      have h2x11 : s2.getReg .x11 = 6#64 := (hregs2 .x11 (by decide)).trans hx11
      have h2x28 : s2.getReg .x28 = BitVec.ofNat 64 j := (hregs2 .x28 (by decide)).trans hx28
      simp only [s3, SymState.toState_getReg, nuSymJSetup.res, RegFile.get, E.eval, BinOp.eval,
        CmpOp.eval, h2x5, h2x11, h2x28, h6j_sub]
      rw [nur_bv_ofNat_shl6_eq (by omega), BitVec.add_comm]
    -- 4. nur_d_loop (≤ 8*(bgsCap j + 1) ≤ 80 steps)
    have hr_sum : r < ∑ k ∈ Finset.range (bgsCap j + 1),
        if 0 + k ≤ rem then bgsDp (6 - j) (rem - (0 + k)) else 0 := by
      simpa [bgsDp, convSpec, show 6 - (remJ + 1) = j by omega, h6j] using hr
    have hdp3 : BgsDpTableAt s3 := fun m' hm' rem' hrem' => by
      unfold MachineState.getHalfword; rw [hmem3]; exact hdp m' hm' rem' hrem'
    obtain ⟨kd, cd, s4, hkd, hcd, hstD, hs4_pc, hs4_x10, hs4_x29, hregsD, hmemD⟩ :=
      nur_d_loop hcode hsubDAddr hsubDBr hsubDStep hlhu_code j rem hj6 hrem
        (bgsCap j + 1) 0 r s3 (Nat.zero_add _) hr_sum hdp3 hs3_pc
        ((hregs3 .x7 (by decide)).trans hx7) ((hregs3 .x10 (by decide)).trans hx10)
        hs3_x13
        (by simp [s3, nuSymJSetup.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
    have hregs4 : RegsPreserved [.x10, .x12, .x13, .x29, .x30, .x31] s s4 :=
      hregs3.trans hregsD (by decide) (by decide)
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => (hmemD a).trans (hmem3 a)
    set p := bgsUnrankStep (6 - j) rem r 0 (bgsCap j + 1)
    have hp_bnds := nur_bgsUnrankStep_bounds (6 - j) rem (bgsCap j) (bgsCap j + 1) 0 r
      (Nat.zero_add _) hr_sum
    have hp1_le5 : p.1 ≤ 9 := le_trans hp_bnds.2.1 (bgsCap_le_nine j)
    have hp1_le_rem : p.1 ≤ rem := hp_bnds.2.2.1
    have hp2_lt : p.2 < bgsDp (remJ + 1) (rem - p.1) := by simpa [p, h6j] using hp_bnds.2.2.2
    have hcap_le5 : bgsCap j ≤ 9 := bgsCap_le_nine j
    -- 5. nuBlkFoundAddr (1 step): x30 = ADDR_DP + j
    have hstFA := symRun_reloc nuSymFoundAddr nuIndepFoundAddr hsubFoundAddr s4 hs4_pc trivial
    set s5 := nuSymFoundAddr.res.st.toState s4
      (nuSymFoundAddr.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
    have hregs5 : RegsPreserved [.x10, .x12, .x13, .x29, .x30, .x31] s s5 :=
      hregs4.trans (SymState.regsPreserved nuPresFoundAddr s4 _) (fun _ h => h) (by decide)
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil nuMemNilFoundAddr s4 _ a).trans (hmem4 a)
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [s5, SymState.toState_pc, nuSymFoundAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 4#64
    have hs5_x30 : s5.getReg .x30 = ADDR_DP + BitVec.ofNat 64 j := by
      have h4x5 : s4.getReg .x5 = ADDR_DP := (hregs4 .x5 (by decide)).trans hx5
      have h4x28 : s4.getReg .x28 = BitVec.ofNat 64 j := (hregs4 .x28 (by decide)).trans hx28
      simp only [s5, SymState.toState_getReg, nuSymFoundAddr.res, RegFile.get, E.eval, BinOp.eval,
        CmpOp.eval, h4x5, h4x28]
    have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 p.1 :=
      (SymState.regsPreserved nuPresFoundAddr s4 _ .x29 (by decide)).trans hs4_x29
    -- 6. sb x29, -256(x30) (1 step): DIGITS[j] = p.1
    have hfetch_sb : fetch image s5 = some (.base (.SB .x30 .x29 0xf00#12)) := by
      rw [CodeAt.fetch_at hcode 20 0xf1df0023#32 hsb_code s5 hs5_pc, nur_decode_sb_x30_x29_m256]
    have hs5_addr : s5.getReg .x30 + signExtend12 0xf00#12 = ADDR_DIGITS + BitVec.ofNat 64 j := by
      rw [hs5_x30, nur_digits_addr]
    have hvalid_sb : accessValid (s5.getReg .x30 + signExtend12 0xf00#12) 1 = true := by
      rw [hs5_addr]
      exact nur_accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    rw [hs5_addr] at hstSb
    set s6 := (s5.setByte (ADDR_DIGITS + BitVec.ofNat 64 j) ((s5.getReg .x29).truncate 8)).setPC
      (s5.pc + 4#64)
    have hregs6 : RegsPreserved [.x10, .x12, .x13, .x29, .x30, .x31] s s6 :=
      hregs5.trans ((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem6_out : MemEqOutside bgsUnrankMem s s6 := fun a ha => by
      have h1 := nur_setByte_digits_unrankMem s5 (n := j) (by omega) ((s5.getReg .x29).truncate 8) a ha
      simp only [s6, MachineState.getMem_setPC]
      exact h1.trans (hmem5 a)
    have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 21) := by
      simp only [s6, nur_pc_setPC, hs5_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs6_byte_eq : (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j)).toNat = p.1 := by
      simp only [s6, nur_getByte_setPC, hs5_x29]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
    have hs6_byte_ne : ∀ idx < 24, idx ≠ j →
        s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [s6, nur_getByte_setPC]
      rw [getByte_setByte_ne _ _ _ _ (nur_digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem5]
    -- 7. nuBlkJNext (3 steps): x7 := rem - p.1, x28 := j + 1, blt x28, x11, bu_j
    have hstNext := symRun_reloc nuSymJNext nuIndepJNext hsubJNext s6 hs6_pc trivial
    set s7 := nuSymJNext.res.st.toState s6
      (nuSymJNext.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
    have hregs7 : RegsPreserved [.x7, .x10, .x12, .x13, .x28, .x29, .x30, .x31] s s7 :=
      hregs6.trans (SymState.regsPreserved nuPresJNext s6 _) (by decide) (by decide)
    have hmem7_eq : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil nuMemNilJNext s6 _
    have hmem7_out : MemEqOutside bgsUnrankMem s s7 := fun a ha => (hmem7_eq a).trans (hmem6_out a ha)
    have hs6_x7 : s6.getReg .x7 = BitVec.ofNat 64 rem := (hregs6 .x7 (by decide)).trans hx7
    have hs6_x11 : s6.getReg .x11 = 6#64 := (hregs6 .x11 (by decide)).trans hx11
    have hs6_x28 : s6.getReg .x28 = BitVec.ofNat 64 j := (hregs6 .x28 (by decide)).trans hx28
    have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 p.1 :=
      ((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        .x29 (by decide)).trans hs5_x29
    have hs7_x7 : s7.getReg .x7 = BitVec.ofNat 64 (rem - p.1) := by
      simp only [s7, SymState.toState_getReg, nuSymJNext.res, RegFile.get, E.eval, BinOp.eval,
        CmpOp.eval, hs6_x7, hs6_x29]
      exact bv_ofNat_sub hp1_le_rem (by unfold BGS_E at hrem; omega)
    have hj_add : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs7_x28 : s7.getReg .x28 = BitVec.ofNat 64 (j + 1) := by
      simp only [s7, SymState.toState_getReg, nuSymJNext.res, RegFile.get, E.eval, BinOp.eval,
        CmpOp.eval, hs6_x28, hj_add]
    have hbrJ : BitVec.slt (BitVec.ofNat 64 (j + 1)) 6#64 = decide (j + 1 < 6) := by
      rw [show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
      exact bv_ofNat_slt (by omega) (by decide)
    -- Relate bgsUnrankRec (remJ + 2) rem r to p
    have hcap_match : bgsCap (6 - (remJ + 1)) = bgsCap j := by rw [show 6 - (remJ + 1) = j by omega]
    have hp_match : bgsUnrankStep (remJ + 1) rem r 0 (bgsCap (6 - (remJ + 1)) + 1) = p := by
      simp only [p, h6j, hcap_match]
    have hrec0 : bgsUnrankRec (remJ + 2) rem r ⟨0, by omega⟩ = p.1 := by
      simp only [bgsUnrankRec, hp_match]; cases p; rfl
    have hrecS : ∀ i : Fin (remJ + 2), 0 < i.val →
        bgsUnrankRec (remJ + 2) rem r i =
          bgsUnrankRec (remJ + 1) (rem - p.1) p.2 ⟨i.val - 1, by omega⟩ := by
      intro i hi
      simp only [bgsUnrankRec, hp_match, show ¬ (i.val = 0) by omega, ↓reduceDIte]
    cases remJ with
    | zero =>
      have hj5 : j = 5 := by omega
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 24) := by
        simp only [s7, SymState.toState_pc, nuSymJNext.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x28,
          hs6_x11, hj_add, hbrJ, show ¬ (j + 1 < 6) by omega, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0xc#64
      have hrec1 : bgsUnrankRec 2 rem r ⟨1, by omega⟩ = rem - p.1 := by
        rw [hrecS ⟨1, by omega⟩ Nat.zero_lt_one]; rfl
      refine ⟨1 + 1 + 4 + kd + 1 + 1 + 3, 1 + 1 + 4 + cd + 1 + 1 + 3, s7, by omega, by omega,
        Steps.of_eq ((((((hstJAddr.trans hstLbu).trans hstJS).trans hstD).trans hstFA).trans
            hstSb).trans hstNext)
          (by simp only [nuSymJAddr.res, nuSymJSetup.res, nuSymFoundAddr.res, nuSymJNext.res]; try omega)
          (by simp only [nuSymJAddr.res, nuSymJSetup.res, nuSymFoundAddr.res, nuSymJNext.res]; try omega),
        hs7_pc, (hregs7 .x5 (by decide)).trans hx5, by rw [hrec1]; exact hs7_x7, ?_, ?_, hregs7,
        hmem7_out⟩
      · intro i hi
        have hi0 : i = ⟨0, by decide⟩ := Fin.ext (show i.val = 0 by omega)
        rw [hi0]
        simp only [Fin.val_zero, Nat.add_zero, hrec0]
        unfold MachineState.getByte; rw [hmem7_eq]; exact hs6_byte_eq
      · intro idx hidx
        unfold MachineState.getByte; rw [hmem7_eq]
        exact hs6_byte_ne idx (by omega) (by omega)
    | succ remJ' =>
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 5) := by
        simp only [s7, SymState.toState_pc, nuSymJNext.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x28,
          hs6_x11, hj_add, hbrJ, show j + 1 < 6 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0xffffffffffffffc0#64
      have hdp7 : BgsDpTableAt s7 := fun m' hm' rem' hrem' => by
        rw [hmem7_out.getHalfword (by decide) (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem')) (by
          intro rng hrng; simp only [bgsUnrankMem, List.mem_singleton] at hrng; subst hrng
          rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem'; omega)]
          right; omega)]
        exact hdp m' hm' rem' hrem'
      have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 p.2 :=
        (SymState.regsPreserved nuPresJNext s6 _ .x10 (by decide)).trans
          (((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _)
              (fun _ h => h) (by simp) .x10 (by decide)).trans
            ((SymState.regsPreserved nuPresFoundAddr s4 _ .x10 (by decide)).trans hs4_x10))
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx5, htx7, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (j + 1) (rem - p.1) p.2 s7 (by omega) (by omega) (by omega) hp2_lt hdp7 hs7_pc
          ((hregs7 .x5 (by decide)).trans hx5) hs7_x7 hs7_x10
          ((hregs7 .x11 (by decide)).trans hx11) hs7_x28
      refine ⟨1 + 1 + 4 + kd + 1 + 1 + 3 + kt, 1 + 1 + 4 + cd + 1 + 1 + 3 + ct, t,
        by omega, by omega,
        Steps.of_eq (((((((hstJAddr.trans hstLbu).trans hstJS).trans hstD).trans hstFA).trans
            hstSb).trans hstNext).trans hstTail)
          (by simp only [nuSymJAddr.res, nuSymJSetup.res, nuSymFoundAddr.res, nuSymJNext.res]; try omega)
          (by simp only [nuSymJAddr.res, nuSymJSetup.res, nuSymFoundAddr.res, nuSymJNext.res]; try omega),
        htpc, htx5, ?_, ?_, ?_,
        hregs7.trans hrtail (fun _ h => h) (fun _ h => h),
        hmem7_out.trans hmtail⟩
      · rw [hrecS ⟨remJ' + 2, by omega⟩ (Nat.zero_lt_succ _)]; exact htx7
      · intro i hi
        by_cases hi0 : i.val = 0
        · have heq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
          rw [heq]
          simp only [Fin.val_zero, Nat.add_zero, hrec0]
          rw [htprev j (by omega)]
          unfold MachineState.getByte; rw [hmem7_eq]; exact hs6_byte_eq
        · rw [hrecS i (by omega)]
          have h1 := htbytes ⟨i.val - 1, by omega⟩ (by dsimp; omega)
          rwa [show j + 1 + (i.val - 1) = j + i.val by omega] at h1
      · intro idx hidx
        rw [htprev idx (by omega)]
        unfold MachineState.getByte; rw [hmem7_eq]
        exact hs6_byte_ne idx (by omega) (by omega)

/-! ### 5. Main specification -/

/-- Verified relocatable RV64IM specification for the 26-word `bgs_unrank` rewrite (`≤ 800` cycles);
    identical statement to `CodebookHelpers.bgsUnrank_spec` with `newUnrankCode` for `bgsUnrankCode`. -/
theorem newUnrank_spec {image : Image} {base : Word}
    (hcode : CodeAt image base newUnrankCode)
    (rank : Fin BGS_N) (s : MachineState) (hpc : s.pc = base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 rank.val)
    (hdp : BgsDpTableAt s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 800 ∧ c ≤ 800 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ j : Fin 7, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (bgsUnrank rank j).val) ∧
      RegsPreserved bgsUnrankClob s t ∧
      MemEqOutside bgsUnrankMem s t := by
  have hlbu_code : newUnrankCode[6]? = some 0xf20ec603#32 := rfl
  have hlhu_code : newUnrankCode[14]? = some 0x000f5f03#32 := rfl
  have hsb_code  : newUnrankCode[20]? = some 0xf1df0023#32 := rfl
  have hsb6_code : newUnrankCode[24]? = some 0xf0728323#32 := rfl
  have hret_code : newUnrankCode[25]? = some 0x00008067#32 := rfl
  have hsubInit      : CodeAt image base nuBlkInit := by
    simpa [nuBlkInit] using CodeAt.sub hcode 0 5 (by decide)
  have hsubJAddr     : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) nuBlkJAddr :=
    CodeAt.sub hcode 5 1 (by decide)
  have hsubJSetup    : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) nuBlkJSetup :=
    CodeAt.sub hcode 7 4 (by decide)
  have hsubDAddr     : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) nuBlkDAddr :=
    CodeAt.sub hcode 11 3 (by decide)
  have hsubDBr       : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) nuBlkDBr :=
    CodeAt.sub hcode 15 1 (by decide)
  have hsubDStep     : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) nuBlkDStep :=
    CodeAt.sub hcode 16 3 (by decide)
  have hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) nuBlkFoundAddr :=
    CodeAt.sub hcode 19 1 (by decide)
  have hsubJNext     : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) nuBlkJNext :=
    CodeAt.sub hcode 21 3 (by decide)
  -- 1. Init (5 steps): x5 = DP, x7 = 16, x28 = 0, x11 = 6
  have hstInit := symRun_reloc nuSymInit nuIndepInit hsubInit s hpc trivial
  set s1 := nuSymInit.res.st.toState s (nuSymInit.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x7, .x11, .x28] s s1 := SymState.regsPreserved nuPresInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil nuMemNilInit s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 5) := by
    simp only [s1, SymState.toState_pc, nuSymInit.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc0 base 0x14#64
  have hdp1 : BgsDpTableAt s1 := fun m' hm' rem' hrem' => by
    unfold MachineState.getHalfword; rw [hmem1]; exact hdp m' hm' rem' hrem'
  -- 2. Outer loop bu_j (≤ 768 steps)
  have hr_lt : rank.val < bgsDp 7 BGS_E := by rw [bgsDp_7_E]; exact rank.isLt
  obtain ⟨kj, cj, s2, hkj, hcj, hstJ, hs2_pc, hs2_x5, hs2_x7, hbytes2, _, hregsJ, hmemJ⟩ :=
    nur_j_loop hcode hsubJAddr hsubJSetup hsubDAddr hsubDBr hsubDStep hsubFoundAddr hsubJNext
      hlbu_code hlhu_code hsb_code 6 0 BGS_E rank.val s1 rfl (by decide) le_rfl hr_lt hdp1 hs1_pc
      (by simp [s1, nuSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_DP])
      (by simp [s1, nuSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, BGS_E])
      ((hregs1 .x10 (by decide)).trans hx10)
      (by simp [s1, nuSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s1, nuSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hregs2 : RegsPreserved bgsUnrankClob s s2 :=
    hregs1.trans hregsJ (by decide) (by decide)
  have hmem2 : MemEqOutside bgsUnrankMem s s2 := fun a ha => (hmemJ a ha).trans (hmem1 a)
  -- 3. sb x7, -250(x5) (1 step): DIGITS[6] = rem
  have hfetch_sb6 : fetch image s2 = some (.base (.SB .x5 .x7 0xf06#12)) := by
    rw [CodeAt.fetch_at hcode 24 0xf0728323#32 hsb6_code s2 hs2_pc, nur_decode_sb_x5_x7_m250]
  have hs2_addr : s2.getReg .x5 + signExtend12 0xf06#12 = ADDR_DIGITS + BitVec.ofNat 64 6 := by
    rw [hs2_x5, nur_digits6_addr]
  have hvalid_sb6 : accessValid (s2.getReg .x5 + signExtend12 0xf06#12) 1 = true := by
    rw [hs2_addr]
    exact nur_accessValid_digits_byte (by decide)
  have hstSb6 := Steps.of_sb hfetch_sb6 hvalid_sb6
  rw [hs2_addr] at hstSb6
  set s3 := (s2.setByte (ADDR_DIGITS + BitVec.ofNat 64 6) ((s2.getReg .x7).truncate 8)).setPC
    (s2.pc + 4#64)
  have hregs3 : RegsPreserved bgsUnrankClob s s3 :=
    hregs2.trans ((setByte_regsPreserved [] s2 _ _).trans (setPC_regsPreserved [] _ _)
      (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
  have hmem3 : MemEqOutside bgsUnrankMem s s3 := fun a ha => by
    have h1 := nur_setByte_digits_unrankMem s2 (n := 6) (by decide) ((s2.getReg .x7).truncate 8) a ha
    simp only [s3, MachineState.getMem_setPC]
    exact h1.trans (hmem2 a ha)
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 25) := by
    simp only [s3, nur_pc_setPC, hs2_pc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
  -- 4. ret (1 step)
  have hstRet := Steps.of_ret hcode 25 hret_code s3 hs3_pc
  set t := s3.setPC (s3.getReg .x1 &&& ~~~1#64)
  refine ⟨5 + kj + 1 + 1, 5 + cj + 1 + 1, t, by omega, by omega,
    Steps.of_eq (((hstInit.trans hstJ).trans hstSb6).trans hstRet)
      (by simp only [nuSymInit.res]; try omega) (by simp only [nuSymInit.res]; try omega),
    by change s3.getReg .x1 &&& ~~~1#64 = _; rw [hregs3 .x1 (by decide)],
    ?_,
    hregs3.trans (setPC_regsPreserved [] s3 _) (fun _ h => h) (by simp),
    hmem3.trans (setPC_memEqOutside bgsUnrankMem s3 _)⟩
  intro j
  have hval_lt : (bgsUnrank rank j).val < 256 := lt_trans (bgsUnrank rank j).isLt (by decide)
  simp only [t, nur_getByte_setPC]
  by_cases hj6 : j.val < 6
  · simp only [s3, nur_getByte_setPC]
    rw [getByte_setByte_ne _ _ _ _ (nur_digits_addr_ne (by omega) (by decide) (by omega))]
    simpa [bgsUnrank] using hbytes2 j hj6
  · have hj_lt : j.val < 7 := j.isLt
    have hj_eq : j = ⟨6, by decide⟩ := Fin.ext (show j.val = 6 by omega)
    subst hj_eq
    simp only [s3, nur_getByte_setPC, hs2_x7]
    rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by simpa [bgsUnrank] using hval_lt)]
    rfl

end NewUnrankSec

namespace U92

private theorem decode_lhu_x30_x30_0 : decodeInstruction 0x000f5f03#32 = some (.base (.LHU .x30 .x30 0#12)) := rfl

/-- The original `bgs_unrank` (31 instructions), kept for its generic specification. -/
def bgsUnrankCode        : List (BitVec 32) := [
  0x000012b7#32, 0x40028293#32, 0x00001337#32, 0x30030313#32, 0x000016b7#32, 0x32068693#32,
  0x01000393#32, 0x00000e13#32, 0x00600593#32, 0x01c68eb3#32, 0x000ec603#32, 0x00000e93#32,
  0x00600f13#32, 0x41cf0f33#32, 0x006f1f13#32, 0x41d38fb3#32, 0x001f9f93#32, 0x01ff0f33#32,
  0x01e28f33#32, 0x000f5f03#32, 0x01e56863#32, 0x41e50533#32, 0x001e8e93#32, 0xfd5ff06f#32,
  0x01c30f33#32, 0x01df0023#32, 0x41d383b3#32, 0x001e0e13#32, 0xfabe4ae3#32, 0x00730323#32,
  0x00008067#32
]

/-! ============================================================================
    SECTION 2: `bgs_unrank` (`31` insns, shared between `sign` and `verify`)
    ============================================================================ -/



private def buBlkInit      : List (BitVec 32) := (bgsUnrankCode.drop 0).take 9
private def buBlkJAddr     : List (BitVec 32) := (bgsUnrankCode.drop 9).take 1
private def buBlkDZero     : List (BitVec 32) := (bgsUnrankCode.drop 11).take 1
private def buBlkDAddr     : List (BitVec 32) := (bgsUnrankCode.drop 12).take 7
private def buBlkDBr       : List (BitVec 32) := (bgsUnrankCode.drop 20).take 1
private def buBlkDStep     : List (BitVec 32) := (bgsUnrankCode.drop 21).take 3
private def buBlkFoundAddr : List (BitVec 32) := (bgsUnrankCode.drop 24).take 1
private def buBlkJNext     : List (BitVec 32) := (bgsUnrankCode.drop 26).take 3

shrincs_block buSymInit      := symRun {} buBlkInit 0x1000#64 12
shrincs_block buSymJAddr     := symRun {} buBlkJAddr 0x1000#64 4
shrincs_block buSymDZero     := symRun {} buBlkDZero 0x1000#64 4
shrincs_block buSymDAddr     := symRun {} buBlkDAddr 0x1000#64 10
shrincs_block buSymDBr       := symRun {} buBlkDBr 0x1000#64 4
shrincs_block buSymDStep     := symRun {} buBlkDStep 0x1000#64 6
shrincs_block buSymFoundAddr := symRun {} buBlkFoundAddr 0x1000#64 4
shrincs_block buSymJNext     := symRun {} buBlkJNext 0x1000#64 6

private theorem buIndepInit      : allPcIndep buBlkInit = true := rfl
private theorem buIndepJAddr     : allPcIndep buBlkJAddr = true := rfl
private theorem buIndepDZero     : allPcIndep buBlkDZero = true := rfl
private theorem buIndepDAddr     : allPcIndep buBlkDAddr = true := rfl
private theorem buIndepDBr       : allPcIndep buBlkDBr = true := rfl
private theorem buIndepDStep     : allPcIndep buBlkDStep = true := rfl
private theorem buIndepFoundAddr : allPcIndep buBlkFoundAddr = true := rfl
private theorem buIndepJNext     : allPcIndep buBlkJNext = true := rfl

private theorem buPresInit      : regFilePreserved [.x5, .x6, .x7, .x11, .x13, .x28] buSymInit.res.st.regs = true := rfl
private theorem buPresJAddr     : regFilePreserved [.x29] buSymJAddr.res.st.regs = true := rfl
private theorem buPresDZero     : regFilePreserved [.x29] buSymDZero.res.st.regs = true := rfl
private theorem buPresDAddr     : regFilePreserved [.x30, .x31] buSymDAddr.res.st.regs = true := rfl
private theorem buPresDBr       : regFilePreserved [] buSymDBr.res.st.regs = true := rfl
private theorem buPresDStep     : regFilePreserved [.x10, .x29] buSymDStep.res.st.regs = true := rfl
private theorem buPresFoundAddr : regFilePreserved [.x30] buSymFoundAddr.res.st.regs = true := rfl
private theorem buPresJNext     : regFilePreserved [.x7, .x28] buSymJNext.res.st.regs = true := rfl

private theorem buMemNilInit      : buSymInit.res.st.mem = [] := rfl
private theorem buMemNilJAddr     : buSymJAddr.res.st.mem = [] := rfl
private theorem buMemNilDZero     : buSymDZero.res.st.mem = [] := rfl
private theorem buMemNilDAddr     : buSymDAddr.res.st.mem = [] := rfl
private theorem buMemNilDBr       : buSymDBr.res.st.mem = [] := rfl
private theorem buMemNilDStep     : buSymDStep.res.st.mem = [] := rfl
private theorem buMemNilFoundAddr : buSymFoundAddr.res.st.mem = [] := rfl
private theorem buMemNilJNext     : buSymJNext.res.st.mem = [] := rfl

private theorem decode_lbu_x12_x29_0 : decodeInstruction 0x000ec603#32 = some (.base (.LBU .x12 .x29 0#12)) := rfl
private theorem decode_sb_x30_x29_0  : decodeInstruction 0x01df0023#32 = some (.base (.SB .x30 .x29 0#12)) := rfl
private theorem decode_sb_x6_x7_6    : decodeInstruction 0x00730323#32 = some (.base (.SB .x6 .x7 6#12)) := rfl

private theorem setByte_digits_unrankMem (s : MachineState) {n : Nat} (hn : n < 8) (b : BitVec 8) :
    MemEqOutside bgsUnrankMem s (s.setByte (ADDR_DIGITS + BitVec.ofNat 64 n) b) := by
  apply setByte_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1300, 0x1308) (by simp [bgsUnrankMem])
  rw [heq, alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem bgsUnrankStep_bounds (m rem cap : Nat) :
    ∀ (fuel d r : Nat), d + fuel = cap + 1 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then bgsDp m (rem - (d + k)) else 0) →
      let p := bgsUnrankStep m rem r d fuel
      d ≤ p.1 ∧ p.1 ≤ cap ∧ p.1 ≤ rem ∧ p.2 < bgsDp m (rem - p.1) := by
  intro fuel
  induction fuel with
  | zero => intro d r _ hr; simp at hr
  | succ fuel ih =>
    intro d r hdf hr
    rw [Finset.sum_range_succ'] at hr
    simp only [Nat.add_zero] at hr
    unfold bgsUnrankStep
    by_cases hlt : r < (if d ≤ rem then bgsDp m (rem - d) else 0)
    · simp only [hlt, ↓reduceIte]
      have hdrem : d ≤ rem := by by_contra h; simp [h] at hlt
      simp only [hdrem, ↓reduceIte] at hlt
      exact ⟨le_rfl, by omega, hdrem, hlt⟩
    · simp only [hlt, ↓reduceIte]
      set c := if d ≤ rem then bgsDp m (rem - d) else 0
      have hrc : r - c < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then bgsDp m (rem - (d + 1 + k)) else 0 := by
        have hsum : (∑ k ∈ Finset.range fuel, if d + (k + 1) ≤ rem then bgsDp m (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel, if d + 1 + k ≤ rem then bgsDp m (rem - (d + 1 + k)) else 0 :=
          Finset.sum_congr rfl fun k _ => by rw [show d + (k + 1) = d + 1 + k by omega]
        omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (d + 1) (r - c) (by omega) hrc
      exact ⟨by omega, h2, h3, h4⟩

/-- Inner search loop `bu_d` (`words 12..23`, exits at `word 24`), exact match to `bgsUnrankStep`. -/
private theorem compactBu_d_loop {image : Image} {base : Word}
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) buBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) buBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) buBlkDStep)
    {off : BitVec 12}
    (load : ∀ s : MachineState, s.pc = base + BitVec.ofNat 64 (4 * 19) → fetch image s = some (.base (.LHU .x30 .x30 off)))
    (anchor : Word) (anchor_dp : anchor + signExtend12 off = ADDR_DP)
    (j rem : Nat) (hj : j < 6) (hrem : rem ≤ BGS_E) :
    ∀ (fuel d r : Nat) (s : MachineState),
      d + fuel = bgsCap j + 1 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) →
      BgsDpTableAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 12) →
      s.getReg .x5 = anchor →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x28 = BitVec.ofNat 64 j →
      s.getReg .x29 = BitVec.ofNat 64 d →
      let p := bgsUnrankStep (6 - j) rem r d fuel
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 12 * fuel ∧ c ≤ 12 * fuel ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
        t.getReg .x10 = BitVec.ofNat 64 p.2 ∧
        t.getReg .x29 = BitVec.ofNat 64 p.1 ∧
        RegsPreserved [.x10, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro fuel
  induction fuel with
  | zero => intro d r s _ hr; simp at hr
  | succ fuel ih =>
    intro d r s hdf hr hdp hpc hx5 hx7 hx10 hx28 hx29
    have hd_le_rem : d ≤ rem := by
      by_contra hgt
      have hz : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        simp [show ¬ (d + k ≤ rem) by omega]
      omega
    have hcap5 : bgsCap j ≤ 9 := bgsCap_le_nine j
    have hd_le5 : d ≤ 9 := by omega
    have hrem_d : rem - d ≤ BGS_E := by omega
    -- 1. buBlkDAddr (7 steps): x30 = ADDR_DP + 32*(6-j) + 2*(rem-d)
    have hstAddr := symRun_reloc buSymDAddr buIndepDAddr hsubDAddr s hpc trivial
    set s1 := buSymDAddr.res.st.toState s
      (buSymDAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
    have hregs1 : RegsPreserved [.x30, .x31] s s1 := SymState.regsPreserved buPresDAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil buMemNilDAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [s1, SymState.toState_pc, buSymDAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) 0x1c#64
    have h6j_sub : 6#64 - BitVec.ofNat 64 j = BitVec.ofNat 64 (6 - j) := by
      rw [show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
      exact bv_ofNat_sub (by omega) (by decide)
    have hrem_sub : BitVec.ofNat 64 rem - BitVec.ofNat 64 d = BitVec.ofNat 64 (rem - d) :=
      bv_ofNat_sub hd_le_rem (by unfold BGS_E at hrem; omega)
    have hs1_x30 : s1.getReg .x30 = anchor + BitVec.ofNat 64 (64 * (6 - j) + 2 * (rem - d)) := by
      simp only [s1, SymState.toState_getReg, buSymDAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx5, hx7, hx28, hx29,
        h6j_sub, hrem_sub]
      rw [bv_ofNat_shl6_eq (by omega), bv_ofNat_shl1_eq (by unfold BGS_E at hrem; omega), bv_ofNat_add]
    -- The immediate completes the address regardless of which anchor the caller loaded.
    have hs1_addr : s1.getReg .x30 + signExtend12 off =
        ADDR_DP + BitVec.ofNat 64 (64 * (6 - j) + 2 * (rem - d)) := by
      rw [hs1_x30, BitVec.add_assoc,
        BitVec.add_comm (BitVec.ofNat 64 (64 * (6 - j) + 2 * (rem - d))),
        ← BitVec.add_assoc, anchor_dp]
    have hvalid_lhu : accessValid (s1.getReg .x30 + signExtend12 off) 2 = true := by
      rw [hs1_addr]
      exact accessValid_dp_hw (by unfold BGS_E at hrem; omega) (by omega)
    have hstLhu := Steps.of_lhu (load s1 hs1_pc) hvalid_lhu
    set s2 := (s1.setReg .x30 ((s1.getHalfword (s1.getReg .x30 + signExtend12 off)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x30, .x31] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x30 ∈ [.x30, .x31]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (fun _ h => h) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    set cVal := bgsDp (6 - j) (rem - d)
    have hc_le : cVal ≤ BGS_N := bgsDp_le_N (6 - j) (by omega) (rem - d) hrem_d
    have hr_lt64 : r < 2 ^ 64 := by
      have hsum_le : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) ≤ (fuel + 1) * BGS_N := by
        calc (∑ k ∈ Finset.range (fuel + 1), if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0)
            ≤ ∑ _k ∈ Finset.range (fuel + 1), BGS_N := by
              apply Finset.sum_le_sum; intro k _
              split_ifs with hle
              · exact bgsDp_le_N (6 - j) (by omega) (rem - (d + k)) (by omega)
              · exact Nat.zero_le _
          _ = (fuel + 1) * BGS_N := by simp
      unfold BGS_N at hsum_le; omega
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 cVal := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide),
        hs1_addr]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, show s1.getHalfword _ = s.getHalfword _ by
        unfold MachineState.getHalfword; rw [hmem1]]
      rw [hdp (6 - j) (by omega) (rem - d) hrem_d, bv_ofNat_toNat_of_lt (by unfold BGS_N at hc_le; omega)]
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 r := (hregs2 .x10 (by decide)).trans hx10
    -- 3. buBlkDBr (1 step): bltu x10, x30, bu_found
    have hstBr := symRun_reloc buSymDBr buIndepDBr hsubDBr s2 hs2_pc trivial
    set s3 := buSymDBr.res.st.toState s2
      (buSymDBr.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
    have hregs3 : RegsPreserved [.x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved buPresDBr s2 _) (fun _ h => h) (by simp)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil buMemNilDBr s2 _ a).trans (hmem2 a)
    have hult : BitVec.ult (BitVec.ofNat 64 r) (BitVec.ofNat 64 cVal) = decide (r < cVal) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hr_lt64,
          bv_ofNat_toNat_of_lt (by unfold BGS_N at hc_le; omega)]
    by_cases hlt : r < cVal
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 24) := by
        simp only [s3, SymState.toState_pc, buSymDBr.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x10, hs2_x30,
          hult, hlt, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0x10#64
      have hstep_eq : bgsUnrankStep (6 - j) rem r d (fuel + 1) = (d, r) := by
        simp [bgsUnrankStep, hd_le_rem, cVal, hlt]
      refine ⟨9, 9, s3, by omega, by omega,
        Steps.of_eq ((hstAddr.trans hstLhu).trans hstBr) rfl rfl,
        hs3_pc,
        by rw [hstep_eq]; exact (hregs3 .x10 (by decide)).trans hx10,
        by rw [hstep_eq]; exact (hregs3 .x29 (by decide)).trans hx29,
        hregs3.mono (by decide), hmem3⟩
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 21) := by
        simp only [s3, SymState.toState_pc, buSymDBr.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x10, hs2_x30,
          hult, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 4#64
      -- 4. buBlkDStep (3 steps): x10 := r - cVal, x29 := d + 1, j bu_d
      have hstStep := symRun_reloc buSymDStep buIndepDStep hsubDStep s3 hs3_pc trivial
      set s4 := buSymDStep.res.st.toState s3
        (buSymDStep.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
      have hregs4 : RegsPreserved [.x10, .x29, .x30, .x31] s s4 :=
        hregs3.trans (SymState.regsPreserved buPresDStep s3 _) (by decide) (by decide)
      have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil buMemNilDStep s3 _ a).trans (hmem3 a)
      have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [s4, SymState.toState_pc, buSymDStep.res, E.eval, BinOp.eval, CmpOp.eval]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0xffffffffffffffdc#64
      have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 r := (hregs3 .x10 (by decide)).trans hx10
      have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 cVal :=
        (SymState.regsPreserved buPresDBr s2 _ .x30 (by decide)).trans hs2_x30
      have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 d := (hregs3 .x29 (by decide)).trans hx29
      have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 (r - cVal) := by
        simp only [s4, SymState.toState_getReg, buSymDStep.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs3_x10, hs3_x30]
        exact bv_ofNat_sub (by omega) hr_lt64
      have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
        simp only [s4, SymState.toState_getReg, buSymDStep.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs3_x29,
          show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
      have hrc : r - cVal < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then bgsDp (6 - j) (rem - (d + 1 + k)) else 0 := by
        rw [Finset.sum_range_succ'] at hr
        simp only [Nat.add_zero, hd_le_rem, ↓reduceIte] at hr
        have hsh : (∑ k ∈ Finset.range fuel, if d + (k + 1) ≤ rem then bgsDp (6 - j) (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel, if d + 1 + k ≤ rem then bgsDp (6 - j) (rem - (d + 1 + k)) else 0 :=
          Finset.sum_congr rfl fun k _ => by rw [show d + (k + 1) = d + 1 + k by omega]
        rw [hsh] at hr; omega
      have hdp4 : BgsDpTableAt s4 := fun m' hm' rem' hrem' => by
        unfold MachineState.getHalfword; rw [hmem4]; exact hdp m' hm' rem' hrem'
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx10, htx29, hrtail, htmem⟩ :=
        ih (d + 1) (r - cVal) s4 (by omega) hrc hdp4 hs4_pc
          ((hregs4 .x5 (by decide)).trans hx5) ((hregs4 .x7 (by decide)).trans hx7)
          hs4_x10 ((hregs4 .x28 (by decide)).trans hx28) hs4_x29
      have hstep_eq : bgsUnrankStep (6 - j) rem r d (fuel + 1) =
          bgsUnrankStep (6 - j) rem (r - cVal) (d + 1) fuel := by
        simp [bgsUnrankStep, hd_le_rem, cVal, hlt]
      refine ⟨12 + kt, 12 + ct, t, by omega, by omega,
        Steps.of_eq (((hstAddr.trans hstLhu).trans hstBr).trans hstStep |>.trans hstTail)
          (by simp only [buSymDAddr.res, buSymDBr.res, buSymDStep.res]; try omega) (by simp only [buSymDAddr.res, buSymDBr.res, buSymDStep.res]; try omega),
        htpc, by rw [hstep_eq]; exact htx10, by rw [hstep_eq]; exact htx29,
        hregs4.trans hrtail (fun _ h => h) (fun _ h => h),
        fun a => (htmem a).trans (hmem4 a)⟩

private theorem bu_d_loop {image : Image} {base : Word}
    (hcode : CodeAt image base bgsUnrankCode)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) buBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) buBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) buBlkDStep)
    (hlhu_code : bgsUnrankCode[19]? = some 0x000f5f03#32)
    (j rem : Nat) (hj : j < 6) (hrem : rem ≤ BGS_E) :
    ∀ (fuel d r : Nat) (s : MachineState),
      d + fuel = bgsCap j + 1 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) →
      BgsDpTableAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 12) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x28 = BitVec.ofNat 64 j →
      s.getReg .x29 = BitVec.ofNat 64 d →
      let p := bgsUnrankStep (6 - j) rem r d fuel
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 12 * fuel ∧ c ≤ 12 * fuel ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 24) ∧
        t.getReg .x10 = BitVec.ofNat 64 p.2 ∧
        t.getReg .x29 = BitVec.ofNat 64 p.1 ∧
        RegsPreserved [.x10, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro fuel
  induction fuel with
  | zero => intro d r s _ hr; simp at hr
  | succ fuel ih =>
    intro d r s hdf hr hdp hpc hx5 hx7 hx10 hx28 hx29
    have hd_le_rem : d ≤ rem := by
      by_contra hgt
      have hz : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        simp [show ¬ (d + k ≤ rem) by omega]
      omega
    have hcap5 : bgsCap j ≤ 9 := bgsCap_le_nine j
    have hd_le5 : d ≤ 9 := by omega
    have hrem_d : rem - d ≤ BGS_E := by omega
    -- 1. buBlkDAddr (7 steps): x30 = ADDR_DP + 32*(6-j) + 2*(rem-d)
    have hstAddr := symRun_reloc buSymDAddr buIndepDAddr hsubDAddr s hpc trivial
    set s1 := buSymDAddr.res.st.toState s
      (buSymDAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
    have hregs1 : RegsPreserved [.x30, .x31] s s1 := SymState.regsPreserved buPresDAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil buMemNilDAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [s1, SymState.toState_pc, buSymDAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) 0x1c#64
    have h6j_sub : 6#64 - BitVec.ofNat 64 j = BitVec.ofNat 64 (6 - j) := by
      rw [show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
      exact bv_ofNat_sub (by omega) (by decide)
    have hrem_sub : BitVec.ofNat 64 rem - BitVec.ofNat 64 d = BitVec.ofNat 64 (rem - d) :=
      bv_ofNat_sub hd_le_rem (by unfold BGS_E at hrem; omega)
    have hs1_x30 : s1.getReg .x30 = ADDR_DP + BitVec.ofNat 64 (64 * (6 - j) + 2 * (rem - d)) := by
      simp only [s1, SymState.toState_getReg, buSymDAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx5, hx7, hx28, hx29,
        h6j_sub, hrem_sub]
      rw [bv_ofNat_shl6_eq (by omega), bv_ofNat_shl1_eq (by unfold BGS_E at hrem; omega), bv_ofNat_add]
    -- 2. lhu x30, 0(x30) (1 step)
    have hfetch_lhu : fetch image s1 = some (.base (.LHU .x30 .x30 0#12)) := by
      rw [CodeAt.fetch_at hcode 19 0x000f5f03#32 hlhu_code s1 hs1_pc, decode_lhu_x30_x30_0]
    have hvalid_lhu : accessValid (s1.getReg .x30 + signExtend12 0#12) 2 = true := by
      rw [hs1_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_dp_hw (by unfold BGS_E at hrem; omega) (by omega)
    have hstLhu := Steps.of_lhu hfetch_lhu hvalid_lhu
    set s2 := (s1.setReg .x30 ((s1.getHalfword (s1.getReg .x30 + signExtend12 0#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x30, .x31] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x30 ∈ [.x30, .x31]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (fun _ h => h) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    set cVal := bgsDp (6 - j) (rem - d)
    have hc_le : cVal ≤ BGS_N := bgsDp_le_N (6 - j) (by omega) (rem - d) hrem_d
    have hr_lt64 : r < 2 ^ 64 := by
      have hsum_le : (∑ k ∈ Finset.range (fuel + 1),
          if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0) ≤ (fuel + 1) * BGS_N := by
        calc (∑ k ∈ Finset.range (fuel + 1), if d + k ≤ rem then bgsDp (6 - j) (rem - (d + k)) else 0)
            ≤ ∑ _k ∈ Finset.range (fuel + 1), BGS_N := by
              apply Finset.sum_le_sum; intro k _
              split_ifs with hle
              · exact bgsDp_le_N (6 - j) (by omega) (rem - (d + k)) (by omega)
              · exact Nat.zero_le _
          _ = (fuel + 1) * BGS_N := by simp
      unfold BGS_N at hsum_le; omega
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 cVal := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide),
        hs1_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, show s1.getHalfword _ = s.getHalfword _ by
        unfold MachineState.getHalfword; rw [hmem1]]
      rw [hdp (6 - j) (by omega) (rem - d) hrem_d, bv_ofNat_toNat_of_lt (by unfold BGS_N at hc_le; omega)]
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 r := (hregs2 .x10 (by decide)).trans hx10
    -- 3. buBlkDBr (1 step): bltu x10, x30, bu_found
    have hstBr := symRun_reloc buSymDBr buIndepDBr hsubDBr s2 hs2_pc trivial
    set s3 := buSymDBr.res.st.toState s2
      (buSymDBr.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
    have hregs3 : RegsPreserved [.x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved buPresDBr s2 _) (fun _ h => h) (by simp)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil buMemNilDBr s2 _ a).trans (hmem2 a)
    have hult : BitVec.ult (BitVec.ofNat 64 r) (BitVec.ofNat 64 cVal) = decide (r < cVal) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt hr_lt64,
          bv_ofNat_toNat_of_lt (by unfold BGS_N at hc_le; omega)]
    by_cases hlt : r < cVal
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 24) := by
        simp only [s3, SymState.toState_pc, buSymDBr.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x10, hs2_x30,
          hult, hlt, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 0x10#64
      have hstep_eq : bgsUnrankStep (6 - j) rem r d (fuel + 1) = (d, r) := by
        simp [bgsUnrankStep, hd_le_rem, cVal, hlt]
      refine ⟨9, 9, s3, by omega, by omega,
        Steps.of_eq ((hstAddr.trans hstLhu).trans hstBr) rfl rfl,
        hs3_pc,
        by rw [hstep_eq]; exact (hregs3 .x10 (by decide)).trans hx10,
        by rw [hstep_eq]; exact (hregs3 .x29 (by decide)).trans hx29,
        hregs3.mono (by decide), hmem3⟩
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 21) := by
        simp only [s3, SymState.toState_pc, buSymDBr.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x10, hs2_x30,
          hult, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 20)) 4#64
      -- 4. buBlkDStep (3 steps): x10 := r - cVal, x29 := d + 1, j bu_d
      have hstStep := symRun_reloc buSymDStep buIndepDStep hsubDStep s3 hs3_pc trivial
      set s4 := buSymDStep.res.st.toState s3
        (buSymDStep.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
      have hregs4 : RegsPreserved [.x10, .x29, .x30, .x31] s s4 :=
        hregs3.trans (SymState.regsPreserved buPresDStep s3 _) (by decide) (by decide)
      have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil buMemNilDStep s3 _ a).trans (hmem3 a)
      have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [s4, SymState.toState_pc, buSymDStep.res, E.eval, BinOp.eval, CmpOp.eval]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 0xffffffffffffffdc#64
      have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 r := (hregs3 .x10 (by decide)).trans hx10
      have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 cVal :=
        (SymState.regsPreserved buPresDBr s2 _ .x30 (by decide)).trans hs2_x30
      have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 d := (hregs3 .x29 (by decide)).trans hx29
      have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 (r - cVal) := by
        simp only [s4, SymState.toState_getReg, buSymDStep.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs3_x10, hs3_x30]
        exact bv_ofNat_sub (by omega) hr_lt64
      have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
        simp only [s4, SymState.toState_getReg, buSymDStep.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs3_x29,
          show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
      have hrc : r - cVal < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then bgsDp (6 - j) (rem - (d + 1 + k)) else 0 := by
        rw [Finset.sum_range_succ'] at hr
        simp only [Nat.add_zero, hd_le_rem, ↓reduceIte] at hr
        have hsh : (∑ k ∈ Finset.range fuel, if d + (k + 1) ≤ rem then bgsDp (6 - j) (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel, if d + 1 + k ≤ rem then bgsDp (6 - j) (rem - (d + 1 + k)) else 0 :=
          Finset.sum_congr rfl fun k _ => by rw [show d + (k + 1) = d + 1 + k by omega]
        rw [hsh] at hr; omega
      have hdp4 : BgsDpTableAt s4 := fun m' hm' rem' hrem' => by
        unfold MachineState.getHalfword; rw [hmem4]; exact hdp m' hm' rem' hrem'
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx10, htx29, hrtail, htmem⟩ :=
        ih (d + 1) (r - cVal) s4 (by omega) hrc hdp4 hs4_pc
          ((hregs4 .x5 (by decide)).trans hx5) ((hregs4 .x7 (by decide)).trans hx7)
          hs4_x10 ((hregs4 .x28 (by decide)).trans hx28) hs4_x29
      have hstep_eq : bgsUnrankStep (6 - j) rem r d (fuel + 1) =
          bgsUnrankStep (6 - j) rem (r - cVal) (d + 1) fuel := by
        simp [bgsUnrankStep, hd_le_rem, cVal, hlt]
      refine ⟨12 + kt, 12 + ct, t, by omega, by omega,
        Steps.of_eq (((hstAddr.trans hstLhu).trans hstBr).trans hstStep |>.trans hstTail)
          (by simp only [buSymDAddr.res, buSymDBr.res, buSymDStep.res]; try omega) (by simp only [buSymDAddr.res, buSymDBr.res, buSymDStep.res]; try omega),
        htpc, by rw [hstep_eq]; exact htx10, by rw [hstep_eq]; exact htx29,
        hregs4.trans hrtail (fun _ h => h) (fun _ h => h),
        fun a => (htmem a).trans (hmem4 a)⟩

/-- Outer coordinate loop `bu_j` (`words 9..28`, exits at `word 29`) + exact match to `bgsUnrankRec`. -/
private theorem bu_j_loop {image : Image} {base : Word}
    (hcode : CodeAt image base bgsUnrankCode)
    (hsubJAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) buBlkJAddr)
    (hsubDZero : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) buBlkDZero)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) buBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) buBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) buBlkDStep)
    (hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) buBlkFoundAddr)
    (hsubJNext : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) buBlkJNext)
    (hlbu_code : bgsUnrankCode[10]? = some 0x000ec603#32)
    (hlhu_code : bgsUnrankCode[19]? = some 0x000f5f03#32)
    (hsb_code  : bgsUnrankCode[25]? = some 0x01df0023#32) :
    ∀ (remJ j rem r : Nat) (s : MachineState),
      j + remJ = 6 → 1 ≤ remJ → rem ≤ BGS_E → r < bgsDp (remJ + 1) rem →
      BgsDpTableAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 9) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x6 = ADDR_DIGITS →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x11 = 6#64 →
      s.getReg .x13 = ADDR_CCAP →
      s.getReg .x28 = BitVec.ofNat 64 j →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 128 * remJ ∧ c ≤ 128 * remJ ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 29) ∧
        t.getReg .x6 = ADDR_DIGITS ∧
        t.getReg .x7 = BitVec.ofNat 64 (bgsUnrankRec (remJ + 1) rem r ⟨remJ, by omega⟩) ∧
        (∀ i : Fin (remJ + 1), i.val < remJ →
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (j + i.val))).toNat =
            bgsUnrankRec (remJ + 1) rem r i) ∧
        (∀ idx < j, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x7, .x10, .x12, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside bgsUnrankMem s t := by
  intro remJ
  induction remJ with
  | zero => intro j rem r s _ hpos; omega
  | succ remJ ih =>
    intro j rem r s hjr _ hrem hr hdp hpc hx5 hx6 hx7 hx10 hx11 hx13 hx28
    have hj6 : j < 6 := by omega
    have h6j : 6 - j = remJ + 1 := by omega
    -- 1. buBlkJAddr (1 step): x29 = ADDR_CCAP + j
    have hstJAddr := symRun_reloc buSymJAddr buIndepJAddr hsubJAddr s hpc trivial
    set s1 := buSymJAddr.res.st.toState s
      (buSymJAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
    have hregs1 : RegsPreserved [.x29] s s1 := SymState.regsPreserved buPresJAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil buMemNilJAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 10) := by
      simp only [s1, SymState.toState_pc, buSymJAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 4#64
    have hs1_x29 : s1.getReg .x29 = ADDR_CCAP + BitVec.ofNat 64 j := by
      simp only [s1, SymState.toState_getReg, buSymJAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx13, hx28]
    -- 2. lbu x12, 0(x29) (1 step)
    have hfetch_lbu : fetch image s1 = some (.base (.LBU .x12 .x29 0#12)) := by
      rw [CodeAt.fetch_at hcode 10 0x000ec603#32 hlbu_code s1 hs1_pc, decode_lbu_x12_x29_0]
    have hvalid_lbu : accessValid (s1.getReg .x29 + signExtend12 0#12) 1 = true := by
      rw [hs1_x29, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_ccap_byte (by omega)
    have hstLbu := Steps.of_lbu hfetch_lbu hvalid_lbu
    set s2 := (s1.setReg .x12 ((s1.getByte (s1.getReg .x29 + signExtend12 0#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x12, .x29] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x12 ∈ [.x12, .x29]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (by decide) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 11) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    -- 3. buBlkDZero (1 step): x29 = 0
    have hstDZ := symRun_reloc buSymDZero buIndepDZero hsubDZero s2 hs2_pc trivial
    set s3 := buSymDZero.res.st.toState s2
      (buSymDZero.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
    have hregs3 : RegsPreserved [.x12, .x29] s s3 :=
      hregs2.trans (SymState.regsPreserved buPresDZero s2 _) (fun _ h => h) (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil buMemNilDZero s2 _ a).trans (hmem2 a)
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 12) := by
      simp only [s3, SymState.toState_pc, buSymDZero.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 4#64
    -- 4. bu_d_loop (≤ 12*(bgsCap j + 1) ≤ 120 steps)
    have hr_sum : r < ∑ k ∈ Finset.range (bgsCap j + 1),
        if 0 + k ≤ rem then bgsDp (6 - j) (rem - (0 + k)) else 0 := by
      simpa [bgsDp, convSpec, show 6 - (remJ + 1) = j by omega, h6j] using hr
    have hdp3 : BgsDpTableAt s3 := fun m' hm' rem' hrem' => by
      unfold MachineState.getHalfword; rw [hmem3]; exact hdp m' hm' rem' hrem'
    obtain ⟨kd, cd, s4, hkd, hcd, hstD, hs4_pc, hs4_x10, hs4_x29, hregsD, hmemD⟩ :=
      bu_d_loop hcode hsubDAddr hsubDBr hsubDStep hlhu_code j rem hj6 hrem
        (bgsCap j + 1) 0 r s3 (Nat.zero_add _) hr_sum hdp3 hs3_pc
        ((hregs3 .x5 (by decide)).trans hx5) ((hregs3 .x7 (by decide)).trans hx7)
        ((hregs3 .x10 (by decide)).trans hx10) ((hregs3 .x28 (by decide)).trans hx28)
        (by simp [s3, buSymDZero.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
    have hregs4 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s4 :=
      hregs3.trans hregsD (by decide) (by decide)
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => (hmemD a).trans (hmem3 a)
    set p := bgsUnrankStep (6 - j) rem r 0 (bgsCap j + 1)
    have hp_bnds := bgsUnrankStep_bounds (6 - j) rem (bgsCap j) (bgsCap j + 1) 0 r (Nat.zero_add _) hr_sum
    have hp1_le5 : p.1 ≤ 9 := le_trans hp_bnds.2.1 (bgsCap_le_nine j)
    have hp1_le_rem : p.1 ≤ rem := hp_bnds.2.2.1
    have hp2_lt : p.2 < bgsDp (remJ + 1) (rem - p.1) := by simpa [p, h6j] using hp_bnds.2.2.2
    have hcap_le5 : bgsCap j ≤ 9 := bgsCap_le_nine j
    -- 5. buBlkFoundAddr (1 step): x30 = ADDR_DIGITS + j
    have hstFA := symRun_reloc buSymFoundAddr buIndepFoundAddr hsubFoundAddr s4 hs4_pc trivial
    set s5 := buSymFoundAddr.res.st.toState s4
      (buSymFoundAddr.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
    have hregs5 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s5 :=
      hregs4.trans (SymState.regsPreserved buPresFoundAddr s4 _) (fun _ h => h) (by decide)
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil buMemNilFoundAddr s4 _ a).trans (hmem4 a)
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 25) := by
      simp only [s5, SymState.toState_pc, buSymFoundAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) 4#64
    have hs5_x30 : s5.getReg .x30 = ADDR_DIGITS + BitVec.ofNat 64 j := by
      have h4x6 : s4.getReg .x6 = ADDR_DIGITS := (hregs4 .x6 (by decide)).trans hx6
      have h4x28 : s4.getReg .x28 = BitVec.ofNat 64 j := (hregs4 .x28 (by decide)).trans hx28
      simp only [s5, SymState.toState_getReg, buSymFoundAddr.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, h4x6, h4x28]
    have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 p.1 :=
      (SymState.regsPreserved buPresFoundAddr s4 _ .x29 (by decide)).trans hs4_x29
    -- 6. sb x29, 0(x30) (1 step)
    have hfetch_sb : fetch image s5 = some (.base (.SB .x30 .x29 0#12)) := by
      rw [CodeAt.fetch_at hcode 25 0x01df0023#32 hsb_code s5 hs5_pc, decode_sb_x30_x29_0]
    have hvalid_sb : accessValid (s5.getReg .x30 + signExtend12 0#12) 1 = true := by
      rw [hs5_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    set s6 := (s5.setByte (s5.getReg .x30 + signExtend12 0#12) ((s5.getReg .x29).truncate 8)).setPC
      (s5.pc + 4#64)
    have hregs6 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s6 :=
      hregs5.trans ((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem6_out : MemEqOutside bgsUnrankMem s s6 := fun a ha => by
      have h1 := setByte_digits_unrankMem s5 (n := j) (by omega) ((s5.getReg .x29).truncate 8) a ha
      simp only [s6, MachineState.getMem_setPC, hs5_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem5 a)
    have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 26) := by
      simp only [s6, pc_setPC, hs5_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs6_byte_eq : (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j)).toNat = p.1 := by
      simp only [s6, getByte_setPC, hs5_x30, hs5_x29,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
    have hs6_byte_ne : ∀ idx < 24, idx ≠ j →
        s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [s6, getByte_setPC, hs5_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem5]
    -- 7. buBlkJNext (3 steps): x7 := rem - p.1, x28 := j + 1, blt x28, 6, bu_j
    have hstNext := symRun_reloc buSymJNext buIndepJNext hsubJNext s6 hs6_pc trivial
    set s7 := buSymJNext.res.st.toState s6
      (buSymJNext.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
    have hregs7 : RegsPreserved [.x7, .x10, .x12, .x28, .x29, .x30, .x31] s s7 :=
      hregs6.trans (SymState.regsPreserved buPresJNext s6 _) (by decide) (by decide)
    have hmem7_eq : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil buMemNilJNext s6 _
    have hmem7_out : MemEqOutside bgsUnrankMem s s7 := fun a ha => (hmem7_eq a).trans (hmem6_out a ha)
    have hs6_x7 : s6.getReg .x7 = BitVec.ofNat 64 rem := (hregs6 .x7 (by decide)).trans hx7
    have hs6_x11 : s6.getReg .x11 = 6#64 := (hregs6 .x11 (by decide)).trans hx11
    have hs6_x28 : s6.getReg .x28 = BitVec.ofNat 64 j := (hregs6 .x28 (by decide)).trans hx28
    have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 p.1 :=
      ((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        .x29 (by decide)).trans hs5_x29
    have hs7_x7 : s7.getReg .x7 = BitVec.ofNat 64 (rem - p.1) := by
      simp only [s7, SymState.toState_getReg, buSymJNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs6_x7, hs6_x29]
      exact bv_ofNat_sub hp1_le_rem (by unfold BGS_E at hrem; omega)
    have hj_add : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs7_x28 : s7.getReg .x28 = BitVec.ofNat 64 (j + 1) := by
      simp only [s7, SymState.toState_getReg, buSymJNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hj_add]
    have hbrJ : BitVec.slt (BitVec.ofNat 64 (j + 1)) 6#64 = decide (j + 1 < 6) := by
      rw [show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
      exact bv_ofNat_slt (by omega) (by decide)
    -- Relate bgsUnrankRec (remJ + 2) rem r to p
    have hcap_match : bgsCap (6 - (remJ + 1)) = bgsCap j := by rw [show 6 - (remJ + 1) = j by omega]
    have hp_match : bgsUnrankStep (remJ + 1) rem r 0 (bgsCap (6 - (remJ + 1)) + 1) = p := by
      simp only [p, h6j, hcap_match]
    have hrec0 : bgsUnrankRec (remJ + 2) rem r ⟨0, by omega⟩ = p.1 := by
      simp only [bgsUnrankRec, hp_match]; cases p; rfl
    have hrecS : ∀ i : Fin (remJ + 2), 0 < i.val →
        bgsUnrankRec (remJ + 2) rem r i =
          bgsUnrankRec (remJ + 1) (rem - p.1) p.2 ⟨i.val - 1, by omega⟩ := by
      intro i hi
      simp only [bgsUnrankRec, hp_match, show ¬ (i.val = 0) by omega, ↓reduceDIte]
    cases remJ with
    | zero =>
      have hj5 : j = 5 := by omega
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 29) := by
        simp only [s7, SymState.toState_pc, buSymJNext.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hs6_x11, hj_add, hbrJ,
          show ¬ (j + 1 < 6) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0xc#64
      have hrec1 : bgsUnrankRec 2 rem r ⟨1, by omega⟩ = rem - p.1 := by
        rw [hrecS ⟨1, by omega⟩ Nat.zero_lt_one]; rfl
      refine ⟨1 + 1 + 1 + kd + 1 + 1 + 3, 1 + 1 + 1 + cd + 1 + 1 + 3, s7, by omega, by omega,
        Steps.of_eq ((((((hstJAddr.trans hstLbu).trans hstDZ).trans hstD).trans hstFA).trans hstSb).trans hstNext)
          (by simp only [buSymJAddr.res, buSymDZero.res, buSymFoundAddr.res, buSymJNext.res]; try omega) (by simp only [buSymJAddr.res, buSymDZero.res, buSymFoundAddr.res, buSymJNext.res]; try omega),
        hs7_pc, (hregs7 .x6 (by decide)).trans hx6, by rw [hrec1]; exact hs7_x7, ?_, ?_, hregs7, hmem7_out⟩
      · intro i hi
        have hi0 : i = ⟨0, by decide⟩ := Fin.ext (show i.val = 0 by omega)
        rw [hi0]
        simp only [Fin.val_zero, Nat.add_zero, hrec0]
        unfold MachineState.getByte; rw [hmem7_eq]; exact hs6_byte_eq
      · intro idx hidx
        unfold MachineState.getByte; rw [hmem7_eq]
        exact hs6_byte_ne idx (by omega) (by omega)
    | succ remJ' =>
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 9) := by
        simp only [s7, SymState.toState_pc, buSymJNext.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hs6_x11, hj_add, hbrJ,
          show j + 1 < 6 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0xffffffffffffffbc#64
      have hdp7 : BgsDpTableAt s7 := fun m' hm' rem' hrem' => by
        rw [hmem7_out.getHalfword (by decide) (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem')) (by
          intro rng hrng; simp only [bgsUnrankMem, List.mem_singleton] at hrng; subst hrng
          rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem'; omega)]
          right; omega)]
        exact hdp m' hm' rem' hrem'
      have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 p.2 :=
        (SymState.regsPreserved buPresJNext s6 _ .x10 (by decide)).trans
          (((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _)
              (fun _ h => h) (by simp) .x10 (by decide)).trans
            ((SymState.regsPreserved buPresFoundAddr s4 _ .x10 (by decide)).trans hs4_x10))
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx6, htx7, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (j + 1) (rem - p.1) p.2 s7 (by omega) (by omega) (by omega) hp2_lt hdp7 hs7_pc
          ((hregs7 .x5 (by decide)).trans hx5) ((hregs7 .x6 (by decide)).trans hx6)
          hs7_x7 hs7_x10 ((hregs7 .x11 (by decide)).trans hx11) ((hregs7 .x13 (by decide)).trans hx13)
          hs7_x28
      refine ⟨1 + 1 + 1 + kd + 1 + 1 + 3 + kt, 1 + 1 + 1 + cd + 1 + 1 + 3 + ct, t,
        by omega, by omega,
        Steps.of_eq (((((((hstJAddr.trans hstLbu).trans hstDZ).trans hstD).trans hstFA).trans hstSb).trans hstNext).trans hstTail)
          (by simp only [buSymJAddr.res, buSymDZero.res, buSymFoundAddr.res, buSymJNext.res]; try omega) (by simp only [buSymJAddr.res, buSymDZero.res, buSymFoundAddr.res, buSymJNext.res]; try omega),
        htpc, htx6, ?_, ?_, ?_,
        hregs7.trans hrtail (fun _ h => h) (fun _ h => h),
        hmem7_out.trans hmtail⟩
      · rw [hrecS ⟨remJ' + 2, by omega⟩ (Nat.zero_lt_succ _)]; exact htx7
      · intro i hi
        by_cases hi0 : i.val = 0
        · have heq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
          rw [heq]
          simp only [Fin.val_zero, Nat.add_zero, hrec0]
          rw [htprev j (by omega)]
          unfold MachineState.getByte; rw [hmem7_eq]; exact hs6_byte_eq
        · rw [hrecS i (by omega)]
          have h1 := htbytes ⟨i.val - 1, by omega⟩ (by dsimp; omega)
          rwa [show j + 1 + (i.val - 1) = j + i.val by omega] at h1
      · intro idx hidx
        rw [htprev idx (by omega)]
        unfold MachineState.getByte; rw [hmem7_eq]
        exact hs6_byte_ne idx (by omega) (by omega)

/-- Verified relocatable RV64IM specification for `bgs_unrank` (`31` insns, `≤ 800` cycles). -/
theorem bgsUnrank_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsUnrankCode)
    (rank : Fin BGS_N) (s : MachineState) (hpc : s.pc = base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 rank.val)
    (hdp : BgsDpTableAt s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 800 ∧ c ≤ 800 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ j : Fin 7, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (bgsUnrank rank j).val) ∧
      RegsPreserved bgsUnrankClob s t ∧
      MemEqOutside bgsUnrankMem s t := by
  have hlbu_code : bgsUnrankCode[10]? = some 0x000ec603#32 := rfl
  have hlhu_code : bgsUnrankCode[19]? = some 0x000f5f03#32 := rfl
  have hsb_code  : bgsUnrankCode[25]? = some 0x01df0023#32 := rfl
  have hsb6_code : bgsUnrankCode[29]? = some 0x00730323#32 := rfl
  have hret_code : bgsUnrankCode[30]? = some 0x00008067#32 := rfl
  have hsubInit      : CodeAt image base buBlkInit := by simpa [buBlkInit] using CodeAt.sub hcode 0 9 (by decide)
  have hsubJAddr     : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) buBlkJAddr := CodeAt.sub hcode 9 1 (by decide)
  have hsubDZero     : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) buBlkDZero := CodeAt.sub hcode 11 1 (by decide)
  have hsubDAddr     : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) buBlkDAddr := CodeAt.sub hcode 12 7 (by decide)
  have hsubDBr       : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) buBlkDBr := CodeAt.sub hcode 20 1 (by decide)
  have hsubDStep     : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) buBlkDStep := CodeAt.sub hcode 21 3 (by decide)
  have hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) buBlkFoundAddr := CodeAt.sub hcode 24 1 (by decide)
  have hsubJNext     : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) buBlkJNext := CodeAt.sub hcode 26 3 (by decide)
  -- 1. Init (9 steps)
  have hstInit := symRun_reloc buSymInit buIndepInit hsubInit s hpc trivial
  set s1 := buSymInit.res.st.toState s (buSymInit.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x11, .x13, .x28] s s1 := SymState.regsPreserved buPresInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil buMemNilInit s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 9) := by
    simp only [s1, SymState.toState_pc, buSymInit.res, E.eval, BinOp.eval, CmpOp.eval]; exact bv_reloc_pc0 base 0x24#64
  have hdp1 : BgsDpTableAt s1 := fun m' hm' rem' hrem' => by
    unfold MachineState.getHalfword; rw [hmem1]; exact hdp m' hm' rem' hrem'
  -- 2. Outer loop bu_j (≤ 768 steps)
  have hr_lt : rank.val < bgsDp 7 BGS_E := by rw [bgsDp_7_E]; exact rank.isLt
  obtain ⟨kj, cj, s2, hkj, hcj, hstJ, hs2_pc, hs2_x6, hs2_x7, hbytes2, _, hregsJ, hmemJ⟩ :=
    bu_j_loop hcode hsubJAddr hsubDZero hsubDAddr hsubDBr hsubDStep hsubFoundAddr hsubJNext
      hlbu_code hlhu_code hsb_code 6 0 BGS_E rank.val s1 rfl (by decide) le_rfl hr_lt hdp1 hs1_pc
      (by simp [s1, buSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_DP])
      (by simp [s1, buSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_DIGITS])
      (by simp [s1, buSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, BGS_E])
      ((hregs1 .x10 (by decide)).trans hx10)
      (by simp [s1, buSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s1, buSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_CCAP])
      (by simp [s1, buSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hregs2 : RegsPreserved bgsUnrankClob s s2 :=
    hregs1.trans hregsJ (by decide) (by decide)
  have hmem2 : MemEqOutside bgsUnrankMem s s2 := fun a ha => (hmemJ a ha).trans (hmem1 a)
  -- 3. sb x7, 6(x6) (1 step): DIGITS[6] = rem
  have hfetch_sb6 : fetch image s2 = some (.base (.SB .x6 .x7 6#12)) := by
    rw [CodeAt.fetch_at hcode 29 0x00730323#32 hsb6_code s2 hs2_pc, decode_sb_x6_x7_6]
  have hvalid_sb6 : accessValid (s2.getReg .x6 + signExtend12 6#12) 1 = true := by
    rw [hs2_x6, show signExtend12 6#12 = BitVec.ofNat 64 6 by rfl]
    exact accessValid_digits_byte (by decide)
  have hstSb6 := Steps.of_sb hfetch_sb6 hvalid_sb6
  set s3 := (s2.setByte (s2.getReg .x6 + signExtend12 6#12) ((s2.getReg .x7).truncate 8)).setPC
    (s2.pc + 4#64)
  have hregs3 : RegsPreserved bgsUnrankClob s s3 :=
    hregs2.trans ((setByte_regsPreserved [] s2 _ _).trans (setPC_regsPreserved [] _ _)
      (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
  have hmem3 : MemEqOutside bgsUnrankMem s s3 := fun a ha => by
    have h1 := setByte_digits_unrankMem s2 (n := 6) (by decide) ((s2.getReg .x7).truncate 8) a ha
    simp only [s3, MachineState.getMem_setPC, hs2_x6, show signExtend12 6#12 = BitVec.ofNat 64 6 by rfl]
    exact h1.trans (hmem2 a ha)
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 30) := by
    simp only [s3, pc_setPC, hs2_pc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
  -- 4. ret (1 step)
  have hstRet := Steps.of_ret hcode 30 hret_code s3 hs3_pc
  set t := s3.setPC (s3.getReg .x1 &&& ~~~1#64)
  refine ⟨9 + kj + 1 + 1, 9 + cj + 1 + 1, t, by omega, by omega,
    Steps.of_eq (((hstInit.trans hstJ).trans hstSb6).trans hstRet) (by simp only [buSymInit.res]; try omega) (by simp only [buSymInit.res]; try omega),
    by change s3.getReg .x1 &&& ~~~1#64 = _; rw [hregs3 .x1 (by decide)],
    ?_,
    hregs3.trans (setPC_regsPreserved [] s3 _) (fun _ h => h) (by simp),
    hmem3.trans (setPC_memEqOutside bgsUnrankMem s3 _)⟩
  intro j
  have hval_lt : (bgsUnrank rank j).val < 256 := lt_trans (bgsUnrank rank j).isLt (by decide)
  simp only [t, getByte_setPC]
  by_cases hj6 : j.val < 6
  · simp only [s3, getByte_setPC, hs2_x6, show signExtend12 6#12 = BitVec.ofNat 64 6 by rfl]
    rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) (by decide) (by omega))]
    simpa [bgsUnrank] using hbytes2 j hj6
  · have hj_lt : j.val < 7 := j.isLt
    have hj_eq : j = ⟨6, by decide⟩ := Fin.ext (show j.val = 6 by omega)
    subst hj_eq
    simp only [s3, getByte_setPC, hs2_x6, hs2_x7,
      show signExtend12 6#12 = BitVec.ofNat 64 6 by rfl]
    rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by simpa [bgsUnrank] using hval_lt)]
    rfl

def compactUnrankCode : List (BitVec 32) := AutoLayout.VR_CODE_bgs_unrank

private def compactBuBlkInit : List (BitVec 32) := (compactUnrankCode.drop 0).take 4
shrincs_block compactBuSymInit := symRun {} compactBuBlkInit 0x1000#64 8
private theorem compactBuIndepInit : allPcIndep compactBuBlkInit = true := rfl
private theorem compactBuPresInit : regFilePreserved [.x5, .x6, .x7, .x11, .x13, .x28] compactBuSymInit.res.st.regs = true := rfl
private theorem compactBuMemNilInit : compactBuSymInit.res.st.mem = [] := rfl

private def compactBuBlkFoundAddr : List (BitVec 32) := (compactUnrankCode.drop 17).take 1
shrincs_block compactBuSymFoundAddr := symRun {} compactBuBlkFoundAddr 0x1000#64 4
private theorem compactBuIndepFoundAddr : allPcIndep compactBuBlkFoundAddr = true := rfl
private theorem compactBuPresFoundAddr : regFilePreserved [.x30] compactBuSymFoundAddr.res.st.regs = true := rfl
private theorem compactBuMemNilFoundAddr : compactBuSymFoundAddr.res.st.mem = [] := rfl

private def compactBuBlkJNext : List (BitVec 32) := (compactUnrankCode.drop 19).take 3
shrincs_block compactBuSymJNext := symRun {} compactBuBlkJNext 0x1000#64 6
private theorem compactBuIndepJNext : allPcIndep compactBuBlkJNext = true := rfl
private theorem compactBuPresJNext : regFilePreserved [.x7, .x28] compactBuSymJNext.res.st.regs = true := rfl
private theorem compactBuMemNilJNext : compactBuSymJNext.res.st.mem = [] := rfl

private theorem compactBu_j_loop {image : Image} {base : Word}
    (hcode : CodeAt image base compactUnrankCode)
    (hsubDZero : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) buBlkDZero)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) buBlkDAddr)
    (hsubDBr : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) buBlkDBr)
    (hsubDStep : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) buBlkDStep)
    (hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) compactBuBlkFoundAddr)
    (hsubJNext : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) compactBuBlkJNext)
    (hsb_code  : compactUnrankCode[18]? = some 0x31df0023#32) :
    ∀ (remJ j rem r : Nat) (s : MachineState),
      j + remJ = 6 → 1 ≤ remJ → rem ≤ BGS_E → r < bgsDp (remJ + 1) rem →
      BgsDpTableAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 4) →
      s.getReg .x5 = 0x1000#64 →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x10 = BitVec.ofNat 64 r →
      s.getReg .x11 = 6#64 →
      s.getReg .x28 = BitVec.ofNat 64 j →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 126 * remJ ∧ c ≤ 126 * remJ ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 22) ∧
        t.getReg .x5 = 0x1000#64 ∧
        t.getReg .x7 = BitVec.ofNat 64 (bgsUnrankRec (remJ + 1) rem r ⟨remJ, by omega⟩) ∧
        (∀ i : Fin (remJ + 1), i.val < remJ →
          (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (j + i.val))).toNat =
            bgsUnrankRec (remJ + 1) rem r i) ∧
        (∀ idx < j, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x7, .x10, .x12, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside bgsUnrankMem s t := by
  intro remJ
  induction remJ with
  | zero => intro j rem r s _ hpos; omega
  | succ remJ ih =>
    intro j rem r s hjr _ hrem hr hdp hpc hx5 hx7 hx10 hx11 hx28
    have hj6 : j < 6 := by omega
    have h6j : 6 - j = remJ + 1 := by omega
    have hstDZ := symRun_reloc buSymDZero buIndepDZero hsubDZero s hpc trivial
    set s3 := buSymDZero.res.st.toState s
      (buSymDZero.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 4) - 0x1000#64))
    have hregs3 : RegsPreserved [.x12, .x29] s s3 :=
      (SymState.regsPreserved buPresDZero s _).mono (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := SymState.memEq_of_nil buMemNilDZero s _
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 5) := by
      simp only [s3, SymState.toState_pc, buSymDZero.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 4)) 4#64
    -- 4. bu_d_loop (≤ 12*(bgsCap j + 1) ≤ 120 steps)
    have hr_sum : r < ∑ k ∈ Finset.range (bgsCap j + 1),
        if 0 + k ≤ rem then bgsDp (6 - j) (rem - (0 + k)) else 0 := by
      simpa [bgsDp, convSpec, show 6 - (remJ + 1) = j by omega, h6j] using hr
    have hdp3 : BgsDpTableAt s3 := fun m' hm' rem' hrem' => by
      unfold MachineState.getHalfword; rw [hmem3]; exact hdp m' hm' rem' hrem'
    have relocate (old new : Nat) (he : (-28#64 : Word) + BitVec.ofNat 64 (4 * old) =
        BitVec.ofNat 64 (4 * new)) : base - 28#64 + BitVec.ofNat 64 (4 * old) =
        base + BitVec.ofNat 64 (4 * new) := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, he]
    have hload : ∀ u : MachineState, u.pc = base - 28#64 + BitVec.ofNat 64 (4 * 19) →
        fetch image u = some (.base (.LHU .x30 .x30 1024#12)) := by
      intro u hu
      rw [relocate 19 12 rfl] at hu
      rw [CodeAt.fetch_at hcode 12 _ (by rfl) u hu]
      rfl
    obtain ⟨kd, cd, s4, hkd, hcd, hstD, hs4_pc, hs4_x10, hs4_x29, hregsD, hmemD⟩ :=
      compactBu_d_loop (base := base - 28#64)
        (by rwa [relocate 12 5 rfl]) (by rwa [relocate 20 13 rfl]) (by rwa [relocate 21 14 rfl])
        hload 0x1000#64 (by decide) j rem hj6 hrem
        (bgsCap j + 1) 0 r s3 (Nat.zero_add _) hr_sum hdp3 (by rwa [relocate 12 5 rfl])
        ((hregs3 .x5 (by decide)).trans hx5) ((hregs3 .x7 (by decide)).trans hx7)
        ((hregs3 .x10 (by decide)).trans hx10) ((hregs3 .x28 (by decide)).trans hx28)
        (by simp [s3, buSymDZero.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
    rw [relocate 24 17 rfl] at hs4_pc
    have hregs4 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s4 :=
      hregs3.trans hregsD (by decide) (by decide)
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a => (hmemD a).trans (hmem3 a)
    set p := bgsUnrankStep (6 - j) rem r 0 (bgsCap j + 1)
    have hp_bnds := bgsUnrankStep_bounds (6 - j) rem (bgsCap j) (bgsCap j + 1) 0 r (Nat.zero_add _) hr_sum
    have hp1_le5 : p.1 ≤ 9 := le_trans hp_bnds.2.1 (bgsCap_le_nine j)
    have hp1_le_rem : p.1 ≤ rem := hp_bnds.2.2.1
    have hp2_lt : p.2 < bgsDp (remJ + 1) (rem - p.1) := by simpa [p, h6j] using hp_bnds.2.2.2
    have hcap_le5 : bgsCap j ≤ 9 := bgsCap_le_nine j
    -- 5. compactBuBlkFoundAddr (1 step): x30 = ADDR_DIGITS + j
    have hstFA := symRun_reloc compactBuSymFoundAddr compactBuIndepFoundAddr hsubFoundAddr s4 hs4_pc trivial
    set s5 := compactBuSymFoundAddr.res.st.toState s4
      (compactBuSymFoundAddr.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
    have hregs5 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s5 :=
      hregs4.trans (SymState.regsPreserved compactBuPresFoundAddr s4 _) (fun _ h => h) (by decide)
    have hmem5 : ∀ a, s5.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil compactBuMemNilFoundAddr s4 _ a).trans (hmem4 a)
    have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [s5, SymState.toState_pc, compactBuSymFoundAddr.res, E.eval, BinOp.eval, CmpOp.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 4#64
    have hs5_addr : s5.getReg .x30 + signExtend12 768#12 = ADDR_DIGITS + BitVec.ofNat 64 j := by
      have h4x5 : s4.getReg .x5 = 0x1000#64 := (hregs4 .x5 (by decide)).trans hx5
      have h4x28 : s4.getReg .x28 = BitVec.ofNat 64 j := (hregs4 .x28 (by decide)).trans hx28
      simp only [s5, SymState.toState_getReg, compactBuSymFoundAddr.res, RegFile.get, E.eval, BinOp.eval, h4x5, h4x28]
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 j), ← BitVec.add_assoc]
      rfl
    have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 p.1 :=
      (SymState.regsPreserved compactBuPresFoundAddr s4 _ .x29 (by decide)).trans hs4_x29
    -- 6. sb x29, 0(x30) (1 step)
    have hfetch_sb : fetch image s5 = some (.base (.SB .x30 .x29 768#12)) := by
      rw [CodeAt.fetch_at hcode 18 0x31df0023#32 hsb_code s5 hs5_pc]; rfl
    have hvalid_sb : accessValid (s5.getReg .x30 + signExtend12 768#12) 1 = true := by
      rw [hs5_addr]
      exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    set s6 := (s5.setByte (s5.getReg .x30 + signExtend12 768#12) ((s5.getReg .x29).truncate 8)).setPC
      (s5.pc + 4#64)
    have hregs6 : RegsPreserved [.x10, .x12, .x29, .x30, .x31] s s6 :=
      hregs5.trans ((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem6_out : MemEqOutside bgsUnrankMem s s6 := fun a ha => by
      have h1 := setByte_digits_unrankMem s5 (n := j) (by omega) ((s5.getReg .x29).truncate 8) a ha
      simp only [s6, MachineState.getMem_setPC, hs5_addr]
      exact h1.trans (hmem5 a)
    have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [s6, pc_setPC, hs5_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs6_byte_eq : (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j)).toNat = p.1 := by
      simp only [s6, getByte_setPC, hs5_addr, hs5_x29]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
    have hs6_byte_ne : ∀ idx < 24, idx ≠ j →
        s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [s6, getByte_setPC, hs5_addr]
      rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem5]
    -- 7. compactBuBlkJNext (3 steps): x7 := rem - p.1, x28 := j + 1, blt x28, 6, bu_j
    have hstNext := symRun_reloc compactBuSymJNext compactBuIndepJNext hsubJNext s6 hs6_pc trivial
    set s7 := compactBuSymJNext.res.st.toState s6
      (compactBuSymJNext.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
    have hregs7 : RegsPreserved [.x7, .x10, .x12, .x28, .x29, .x30, .x31] s s7 :=
      hregs6.trans (SymState.regsPreserved compactBuPresJNext s6 _) (by decide) (by decide)
    have hmem7_eq : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil compactBuMemNilJNext s6 _
    have hmem7_out : MemEqOutside bgsUnrankMem s s7 := fun a ha => (hmem7_eq a).trans (hmem6_out a ha)
    have hs6_x7 : s6.getReg .x7 = BitVec.ofNat 64 rem := (hregs6 .x7 (by decide)).trans hx7
    have hs6_x11 : s6.getReg .x11 = 6#64 := (hregs6 .x11 (by decide)).trans hx11
    have hs6_x28 : s6.getReg .x28 = BitVec.ofNat 64 j := (hregs6 .x28 (by decide)).trans hx28
    have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 p.1 :=
      ((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        .x29 (by decide)).trans hs5_x29
    have hs7_x7 : s7.getReg .x7 = BitVec.ofNat 64 (rem - p.1) := by
      simp only [s7, SymState.toState_getReg, compactBuSymJNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs6_x7, hs6_x29]
      exact bv_ofNat_sub hp1_le_rem (by unfold BGS_E at hrem; omega)
    have hj_add : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs7_x28 : s7.getReg .x28 = BitVec.ofNat 64 (j + 1) := by
      simp only [s7, SymState.toState_getReg, compactBuSymJNext.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hj_add]
    have hbrJ : BitVec.slt (BitVec.ofNat 64 (j + 1)) 6#64 = decide (j + 1 < 6) := by
      rw [show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
      exact bv_ofNat_slt (by omega) (by decide)
    -- Relate bgsUnrankRec (remJ + 2) rem r to p
    have hcap_match : bgsCap (6 - (remJ + 1)) = bgsCap j := by rw [show 6 - (remJ + 1) = j by omega]
    have hp_match : bgsUnrankStep (remJ + 1) rem r 0 (bgsCap (6 - (remJ + 1)) + 1) = p := by
      simp only [p, h6j, hcap_match]
    have hrec0 : bgsUnrankRec (remJ + 2) rem r ⟨0, by omega⟩ = p.1 := by
      simp only [bgsUnrankRec, hp_match]; cases p; rfl
    have hrecS : ∀ i : Fin (remJ + 2), 0 < i.val →
        bgsUnrankRec (remJ + 2) rem r i =
          bgsUnrankRec (remJ + 1) (rem - p.1) p.2 ⟨i.val - 1, by omega⟩ := by
      intro i hi
      simp only [bgsUnrankRec, hp_match, show ¬ (i.val = 0) by omega, ↓reduceDIte]
    cases remJ with
    | zero =>
      have hj5 : j = 5 := by omega
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 22) := by
        simp only [s7, SymState.toState_pc, compactBuSymJNext.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hs6_x11, hj_add, hbrJ,
          show ¬ (j + 1 < 6) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 0xc#64
      have hrec1 : bgsUnrankRec 2 rem r ⟨1, by omega⟩ = rem - p.1 := by
        rw [hrecS ⟨1, by omega⟩ Nat.zero_lt_one]; rfl
      refine ⟨1 + kd + 1 + 1 + 3, 1 + cd + 1 + 1 + 3, s7, by omega, by omega,
        Steps.of_eq (((((hstDZ).trans hstD).trans hstFA).trans hstSb).trans hstNext)
          (by simp only [buSymDZero.res, compactBuSymFoundAddr.res, compactBuSymJNext.res]; try omega) (by simp only [buSymDZero.res, compactBuSymFoundAddr.res, compactBuSymJNext.res]; try omega),
        hs7_pc, (hregs7 .x5 (by decide)).trans hx5, by rw [hrec1]; exact hs7_x7, ?_, ?_, hregs7, hmem7_out⟩
      · intro i hi
        have hi0 : i = ⟨0, by decide⟩ := Fin.ext (show i.val = 0 by omega)
        rw [hi0]
        simp only [Fin.val_zero, Nat.add_zero, hrec0]
        unfold MachineState.getByte; rw [hmem7_eq]; exact hs6_byte_eq
      · intro idx hidx
        unfold MachineState.getByte; rw [hmem7_eq]
        exact hs6_byte_ne idx (by omega) (by omega)
    | succ remJ' =>
      have hs7_pc : s7.pc = base + BitVec.ofNat 64 (4 * 4) := by
        simp only [s7, SymState.toState_pc, compactBuSymJNext.res, E.eval, BinOp.eval, CmpOp.eval, hs6_x28, hs6_x11, hj_add, hbrJ,
          show j + 1 < 6 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 0xffffffffffffffc4#64
      have hdp7 : BgsDpTableAt s7 := fun m' hm' rem' hrem' => by
        rw [hmem7_out.getHalfword (by decide) (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem')) (by
          intro rng hrng; simp only [bgsUnrankMem, List.mem_singleton] at hrng; subst hrng
          rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem'; omega)]
          right; omega)]
        exact hdp m' hm' rem' hrem'
      have hs7_x10 : s7.getReg .x10 = BitVec.ofNat 64 p.2 :=
        (SymState.regsPreserved compactBuPresJNext s6 _ .x10 (by decide)).trans
          (((setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _)
              (fun _ h => h) (by simp) .x10 (by decide)).trans
            ((SymState.regsPreserved compactBuPresFoundAddr s4 _ .x10 (by decide)).trans hs4_x10))
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx6, htx7, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (j + 1) (rem - p.1) p.2 s7 (by omega) (by omega) (by omega) hp2_lt hdp7 hs7_pc
          ((hregs7 .x5 (by decide)).trans hx5)
          hs7_x7 hs7_x10 ((hregs7 .x11 (by decide)).trans hx11)
          hs7_x28
      refine ⟨1 + kd + 1 + 1 + 3 + kt, 1 + cd + 1 + 1 + 3 + ct, t,
        by omega, by omega,
        Steps.of_eq ((((((hstDZ).trans hstD).trans hstFA).trans hstSb).trans hstNext).trans hstTail)
          (by simp only [buSymDZero.res, compactBuSymFoundAddr.res, compactBuSymJNext.res]; try omega) (by simp only [buSymDZero.res, compactBuSymFoundAddr.res, compactBuSymJNext.res]; try omega),
        htpc, htx6, ?_, ?_, ?_,
        hregs7.trans hrtail (fun _ h => h) (fun _ h => h),
        hmem7_out.trans hmtail⟩
      · rw [hrecS ⟨remJ' + 2, by omega⟩ (Nat.zero_lt_succ _)]; exact htx7
      · intro i hi
        by_cases hi0 : i.val = 0
        · have heq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
          rw [heq]
          simp only [Fin.val_zero, Nat.add_zero, hrec0]
          rw [htprev j (by omega)]
          unfold MachineState.getByte; rw [hmem7_eq]; exact hs6_byte_eq
        · rw [hrecS i (by omega)]
          have h1 := htbytes ⟨i.val - 1, by omega⟩ (by dsimp; omega)
          rwa [show j + 1 + (i.val - 1) = j + i.val by omega] at h1
      · intro idx hidx
        rw [htprev idx (by omega)]
        unfold MachineState.getByte; rw [hmem7_eq]
        exact hs6_byte_ne idx (by omega) (by omega)

/-- Verified relocatable RV64IM specification for `bgs_unrank` (`24` insns, `≤ 783` cycles). -/
theorem compactBgsUnrank_spec {image : Image} {base : Word}
    (hcode : CodeAt image base compactUnrankCode)
    (rank : Fin BGS_N) (s : MachineState) (hpc : s.pc = base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 rank.val)
    (hdp : BgsDpTableAt s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 783 ∧ c ≤ 783 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ j : Fin 7, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (bgsUnrank rank j).val) ∧
      RegsPreserved bgsUnrankClob s t ∧
      MemEqOutside bgsUnrankMem s t := by
  have hsb_code  : compactUnrankCode[18]? = some 0x31df0023#32 := rfl
  have hsb6_code : compactUnrankCode[22]? = some 0x30728323#32 := rfl
  have hret_code : compactUnrankCode[23]? = some 0x00008067#32 := rfl
  have hsubInit      : CodeAt image base compactBuBlkInit := by simpa [compactBuBlkInit] using CodeAt.sub hcode 0 4 (by decide)
  have hsubDZero     : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) buBlkDZero := CodeAt.sub hcode 4 1 (by decide)
  have hsubDAddr     : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) buBlkDAddr := CodeAt.sub hcode 5 7 (by decide)
  have hsubDBr       : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) buBlkDBr := CodeAt.sub hcode 13 1 (by decide)
  have hsubDStep     : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) buBlkDStep := CodeAt.sub hcode 14 3 (by decide)
  have hsubFoundAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) compactBuBlkFoundAddr := CodeAt.sub hcode 17 1 (by decide)
  have hsubJNext     : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) compactBuBlkJNext := CodeAt.sub hcode 19 3 (by decide)
  -- 1. Init (9 steps)
  have hstInit := symRun_reloc compactBuSymInit compactBuIndepInit hsubInit s hpc trivial
  set s1 := compactBuSymInit.res.st.toState s (compactBuSymInit.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x11, .x13, .x28] s s1 := SymState.regsPreserved compactBuPresInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil compactBuMemNilInit s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 4) := by
    simp only [s1, SymState.toState_pc, compactBuSymInit.res, E.eval, BinOp.eval, CmpOp.eval]; exact bv_reloc_pc0 base 0x10#64
  have hdp1 : BgsDpTableAt s1 := fun m' hm' rem' hrem' => by
    unfold MachineState.getHalfword; rw [hmem1]; exact hdp m' hm' rem' hrem'
  -- 2. Outer loop bu_j (≤ 768 steps)
  have hr_lt : rank.val < bgsDp 7 BGS_E := by rw [bgsDp_7_E]; exact rank.isLt
  obtain ⟨kj, cj, s2, hkj, hcj, hstJ, hs2_pc, hs2_x5, hs2_x7, hbytes2, _, hregsJ, hmemJ⟩ :=
    compactBu_j_loop hcode hsubDZero hsubDAddr hsubDBr hsubDStep hsubFoundAddr hsubJNext
      hsb_code 6 0 BGS_E rank.val s1 rfl (by decide) le_rfl hr_lt hdp1 hs1_pc
      (by simp [s1, compactBuSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s1, compactBuSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, BGS_E])
      ((hregs1 .x10 (by decide)).trans hx10)
      (by simp [s1, compactBuSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s1, compactBuSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hregs2 : RegsPreserved bgsUnrankClob s s2 :=
    hregs1.trans hregsJ (by decide) (by decide)
  have hmem2 : MemEqOutside bgsUnrankMem s s2 := fun a ha => (hmemJ a ha).trans (hmem1 a)
  -- 3. sb x7, 6(x6) (1 step): DIGITS[6] = rem
  have last_addr : s2.getReg .x5 + signExtend12 774#12 = ADDR_DIGITS + BitVec.ofNat 64 6 := by
    rw [hs2_x5]; rfl
  have hfetch_sb6 : fetch image s2 = some (.base (.SB .x5 .x7 774#12)) := by
    rw [CodeAt.fetch_at hcode 22 0x30728323#32 hsb6_code s2 hs2_pc]; rfl
  have hvalid_sb6 : accessValid (s2.getReg .x5 + signExtend12 774#12) 1 = true := by
    rw [last_addr]
    exact accessValid_digits_byte (by decide)
  have hstSb6 := Steps.of_sb hfetch_sb6 hvalid_sb6
  set s3 := (s2.setByte (s2.getReg .x5 + signExtend12 774#12) ((s2.getReg .x7).truncate 8)).setPC
    (s2.pc + 4#64)
  have hregs3 : RegsPreserved bgsUnrankClob s s3 :=
    hregs2.trans ((setByte_regsPreserved [] s2 _ _).trans (setPC_regsPreserved [] _ _)
      (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
  have hmem3 : MemEqOutside bgsUnrankMem s s3 := fun a ha => by
    have h1 := setByte_digits_unrankMem s2 (n := 6) (by decide) ((s2.getReg .x7).truncate 8) a ha
    simp only [s3, MachineState.getMem_setPC, last_addr]
    exact h1.trans (hmem2 a ha)
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 23) := by
    simp only [s3, pc_setPC, hs2_pc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
  -- 4. ret (1 step)
  have hstRet := Steps.of_ret hcode 23 hret_code s3 hs3_pc
  set t := s3.setPC (s3.getReg .x1 &&& ~~~1#64)
  refine ⟨4 + kj + 1 + 1, 4 + cj + 1 + 1, t, by omega, by omega,
    Steps.of_eq (((hstInit.trans hstJ).trans hstSb6).trans hstRet) (by simp only [compactBuSymInit.res]; try omega) (by simp only [compactBuSymInit.res]; try omega),
    by change s3.getReg .x1 &&& ~~~1#64 = _; rw [hregs3 .x1 (by decide)],
    ?_,
    hregs3.trans (setPC_regsPreserved [] s3 _) (fun _ h => h) (by simp),
    hmem3.trans (setPC_memEqOutside bgsUnrankMem s3 _)⟩
  intro j
  have hval_lt : (bgsUnrank rank j).val < 256 := lt_trans (bgsUnrank rank j).isLt (by decide)
  simp only [t, getByte_setPC]
  by_cases hj6 : j.val < 6
  · simp only [s3, getByte_setPC, last_addr]
    rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne (by omega) (by decide) (by omega))]
    simpa [bgsUnrank] using hbytes2 j hj6
  · have hj_lt : j.val < 7 := j.isLt
    have hj_eq : j = ⟨6, by decide⟩ := Fin.ext (show j.val = 6 by omega)
    subst hj_eq
    simp only [s3, getByte_setPC, last_addr, hs2_x7]
    rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by simpa [bgsUnrank] using hval_lt)]
    rfl

end U92

set_option maxRecDepth 100000 in
theorem bgsUnrankCode_eq_compact : bgsUnrankCode = U92.compactUnrankCode := by decide

theorem bgsUnrank_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsUnrankCode)
    (rank : Fin BGS_N) (s : MachineState) (hpc : s.pc = base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 rank.val)
    (hdp : BgsDpTableAt s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 800 ∧ c ≤ 800 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ j : Fin 7, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (bgsUnrank rank j).val) ∧
      RegsPreserved bgsUnrankClob s t ∧
      MemEqOutside bgsUnrankMem s t := by
  rw [bgsUnrankCode_eq_compact] at hcode
  obtain ⟨k, c, t, hk, hc, rest⟩ := U92.compactBgsUnrank_spec hcode rank s hpc hx10 hdp
  exact ⟨k, c, t, by omega, by omega, rest⟩

section NewBuildDpSec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open scoped BigOperators

set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false

/-! ### 0. Helper lemmas (copies of the private `CodebookHelpers` helpers, prefix `nbd_`) -/

private theorem nbd_pc_setPC (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
private theorem nbd_getHalfword_setPC (s : MachineState) (p a : Word) :
    (s.setPC p).getHalfword a = s.getHalfword a := rfl

private theorem nbd_accessValid_dp_hw {off : Nat} (hoff : off + 2 ≤ 512) (hal : off % 2 = 0) :
    accessValid (ADDR_DP + BitVec.ofNat 64 off) 2 = true := by
  rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 2
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem nbd_accessValid_ccap_byte {j : Nat} (hj : j < 8) :
    accessValid (ADDR_CCAP + BitVec.ofNat 64 j) 1 = true := by
  rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by omega)

private theorem nbd_dp_addr_ne {a b : Nat} (ha : a < 512) (hb : b < 512) (hne : a ≠ b) :
    ADDR_DP + BitVec.ofNat 64 a ≠ ADDR_DP + BitVec.ofNat 64 b := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem nbd_getHalfword_of_zero_mem {s : MachineState} {a : Word}
    (hz : s.getMem (alignToDword a) = 0#64) :
    s.getHalfword a = 0#16 := by
  unfold MachineState.getHalfword
  rw [hz]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [extractHalfword_getLsbD]

private theorem nbd_bgsDp_le_N : ∀ m ≤ 7, ∀ rem ≤ BGS_E, bgsDp m rem ≤ BGS_N := by
  have hfast : ∀ m < 8, ∀ rem < 18, (bgsDpFast m).getD rem 0 ≤ BGS_N := by decide
  intro m hm rem hrem
  rw [bgsDp_eq_fast m rem hrem]
  exact hfast m (by omega) rem (by unfold BGS_E at hrem; omega)

private theorem nbd_bv_ofNat_shl6_eq {k : Nat} (_hk : 64 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((6#64 : Word).toNat % 64)) = BitVec.ofNat 64 (64 * k) := by
  simpa [show (6#64 : Word).toNat % 64 = 6 by rfl, show 2 ^ 6 = 64 by decide, Nat.mul_comm] using bv_ofNat_shl k 6

private theorem nbd_bv_ofNat_shl1_eq {k : Nat} (_hk : 2 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (2 * k) := by
  simpa [show (1#64 : Word).toNat % 64 = 1 by rfl, show 2 ^ 1 = 2 by decide, Nat.mul_comm] using bv_ofNat_shl k 1

private theorem nbd_bgsCap_val_lt_256 (j : Nat) : bgsCap j < 256 := by
  have h := bgsCap_le_nine j; omega

private theorem nbd_steps_of_sd {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SD rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    Steps image s 1 1 ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SD rs1 rs2 off)) =
      some ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem nbd_setHalfword_dp_mem (s : MachineState) {off : Nat} (hoff : off + 2 ≤ 512) (h : BitVec 16) :
    MemEqOutside bgsBuildDpMem s (s.setHalfword (ADDR_DP + BitVec.ofNat 64 off) h) := by
  apply setHalfword_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1400, 0x1600) (by simp [bgsBuildDpMem])
  rw [heq, alignToDword_toNat, show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem nbd_sum_min_eq_bgsDp (m sIdx : Nat) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    (∑ k ∈ Finset.range (min (bgsCap (7 - m)) sIdx + 1), bgsDp (m - 1) (sIdx - k)) =
      bgsDp m sIdx := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show 7 - (m' + 1) = 6 - m' by omega, bgsDp, convSpec]
  set cap := bgsCap (6 - m')
  by_cases hle : cap ≤ sIdx
  · rw [min_eq_left hle]
    apply Finset.sum_congr rfl; intro k hk
    have hk' : k ≤ sIdx := by have := Finset.mem_range.mp hk; omega
    simp [hk']
  · rw [min_eq_right (by omega : sIdx ≤ cap)]
    have hsplit : cap + 1 = (sIdx + 1) + (cap - sIdx) := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    have htail : (∑ x ∈ Finset.range (cap - sIdx),
        if sIdx + 1 + x ≤ sIdx then bgsDp m' (sIdx - (sIdx + 1 + x)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [show ¬ (sIdx + 1 + x ≤ sIdx) by omega]
    rw [htail, Nat.add_zero]
    apply Finset.sum_congr rfl; intro k hk
    have hk' : k ≤ sIdx := by have := Finset.mem_range.mp hk; omega
    simp [hk']

/-- `ADDR_DP + j - 224 = ADDR_CCAP + j` (the `lbu a2, -224(t2)` address). -/
private theorem nbd_ccap_addr (j : Nat) :
    ADDR_DP + BitVec.ofNat 64 j + signExtend12 0xf20#12 = ADDR_CCAP + BitVec.ofNat 64 j := by
  have h : ADDR_DP + signExtend12 0xf20#12 = ADDR_CCAP := by decide
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 j), ← BitVec.add_assoc, h]

/-- One step of the zeroing pointer: `DP + 8*(k+1) - 8 = DP + 8*k`. -/
private theorem nbd_dp_sub8 (k : Nat) (hk : k < 64) :
    ADDR_DP + BitVec.ofNat 64 (8 * (k + 1)) + 0xfffffffffffffff8#64 =
      ADDR_DP + BitVec.ofNat 64 (8 * k) := by
  rw [BitVec.add_assoc, bv_ofNat_add_neg8 (by omega) (by omega),
    show 8 * (k + 1) - 8 = 8 * k by omega]

/-- The `bne t2, t0, bdp_z` test: the pointer `DP + 8*k` differs from `DP` iff `k ≠ 0`. -/
private theorem nbd_bne_dp (k : Nat) (hk : k < 64) :
    (ADDR_DP + BitVec.ofNat 64 (8 * k) != ADDR_DP) = !decide (k = 0) := by
  by_cases hk0 : k = 0
  · subst hk0; decide
  · have hne : ADDR_DP + BitVec.ofNat 64 (8 * k) ≠ ADDR_DP := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
      omega
    have h1 : (ADDR_DP + BitVec.ofNat 64 (8 * k) != ADDR_DP) = true := bne_iff_ne.mpr hne
    have h2 : decide (k = 0) = false := decide_eq_false hk0
    rw [h1, h2]; rfl

/-! ============================================================================
    SECTION 1: `bgs_build_dp` rewrite (`35` insns)
    ============================================================================ -/

/-- The `35`-word `bgs_build_dp` rewrite (word `0` first). -/
def newBuildDpCode : List (BitVec 32) := [
  0x000012b7#32, 0x40028293#32, 0x20028393#32, 0xff838393#32, 0x0003b023#32, 0xfe539ce3#32,
  0x00100313#32, 0x00629023#32, 0x00700513#32, 0x01100593#32, 0x406503b3#32, 0x007283b3#32,
  0xf203c603#32, 0xfff30693#32, 0x00669693#32, 0x005686b3#32, 0x00000393#32, 0x00000e13#32,
  0x00000e93#32, 0x41d38fb3#32, 0x001f9f93#32, 0x01f68f33#32, 0x000f5f03#32, 0x01ee0e33#32,
  0x001e8e93#32, 0x01d64463#32, 0xffd3d2e3#32, 0x00139f93#32, 0x01f68f33#32, 0x05cf1023#32,
  0x00138393#32, 0xfcb3c4e3#32, 0x00130313#32, 0xfa6552e3#32, 0x00008067#32]

-- Memory instructions (words 4, 7, 12, 22, 29) and `ret` (word 34) are stepped by hand.
private def nbdBlkInit      : List (BitVec 32) := (newBuildDpCode.drop 0).take 3
private def nbdBlkZeroA     : List (BitVec 32) := (newBuildDpCode.drop 3).take 1
private def nbdBlkZeroB     : List (BitVec 32) := (newBuildDpCode.drop 5).take 1
private def nbdBlkOneInit   : List (BitVec 32) := (newBuildDpCode.drop 6).take 1
private def nbdBlkLoopInit  : List (BitVec 32) := (newBuildDpCode.drop 8).take 2
private def nbdBlkMAddr     : List (BitVec 32) := (newBuildDpCode.drop 10).take 2
private def nbdBlkRowBase   : List (BitVec 32) := (newBuildDpCode.drop 13).take 4
private def nbdBlkSInit     : List (BitVec 32) := (newBuildDpCode.drop 17).take 2
private def nbdBlkDAddr     : List (BitVec 32) := (newBuildDpCode.drop 19).take 3
private def nbdBlkDStep1    : List (BitVec 32) := (newBuildDpCode.drop 23).take 3
private def nbdBlkDStep2    : List (BitVec 32) := (newBuildDpCode.drop 26).take 1
private def nbdBlkStoreAddr : List (BitVec 32) := (newBuildDpCode.drop 27).take 2
private def nbdBlkSNext     : List (BitVec 32) := (newBuildDpCode.drop 30).take 2
private def nbdBlkMNext     : List (BitVec 32) := (newBuildDpCode.drop 32).take 2

shrincs_block nbdSymInit      := symRun {} nbdBlkInit 0x1000#64 6
shrincs_block nbdSymZeroA     := symRun {} nbdBlkZeroA 0x1000#64 4
shrincs_block nbdSymZeroB     := symRun {} nbdBlkZeroB 0x1000#64 4
shrincs_block nbdSymOneInit   := symRun {} nbdBlkOneInit 0x1000#64 4
shrincs_block nbdSymLoopInit  := symRun {} nbdBlkLoopInit 0x1000#64 4
shrincs_block nbdSymMAddr     := symRun {} nbdBlkMAddr 0x1000#64 4
shrincs_block nbdSymRowBase   := symRun {} nbdBlkRowBase 0x1000#64 6
shrincs_block nbdSymSInit     := symRun {} nbdBlkSInit 0x1000#64 4
shrincs_block nbdSymDAddr     := symRun {} nbdBlkDAddr 0x1000#64 6
shrincs_block nbdSymDStep1    := symRun {} nbdBlkDStep1 0x1000#64 6
shrincs_block nbdSymDStep2    := symRun {} nbdBlkDStep2 0x1000#64 4
shrincs_block nbdSymStoreAddr := symRun {} nbdBlkStoreAddr 0x1000#64 4
shrincs_block nbdSymSNext     := symRun {} nbdBlkSNext 0x1000#64 4
shrincs_block nbdSymMNext     := symRun {} nbdBlkMNext 0x1000#64 4

private theorem nbdIndepInit      : allPcIndep nbdBlkInit = true := rfl
private theorem nbdIndepZeroA     : allPcIndep nbdBlkZeroA = true := rfl
private theorem nbdIndepZeroB     : allPcIndep nbdBlkZeroB = true := rfl
private theorem nbdIndepOneInit   : allPcIndep nbdBlkOneInit = true := rfl
private theorem nbdIndepLoopInit  : allPcIndep nbdBlkLoopInit = true := rfl
private theorem nbdIndepMAddr     : allPcIndep nbdBlkMAddr = true := rfl
private theorem nbdIndepRowBase   : allPcIndep nbdBlkRowBase = true := rfl
private theorem nbdIndepSInit     : allPcIndep nbdBlkSInit = true := rfl
private theorem nbdIndepDAddr     : allPcIndep nbdBlkDAddr = true := rfl
private theorem nbdIndepDStep1    : allPcIndep nbdBlkDStep1 = true := rfl
private theorem nbdIndepDStep2    : allPcIndep nbdBlkDStep2 = true := rfl
private theorem nbdIndepStoreAddr : allPcIndep nbdBlkStoreAddr = true := rfl
private theorem nbdIndepSNext     : allPcIndep nbdBlkSNext = true := rfl
private theorem nbdIndepMNext     : allPcIndep nbdBlkMNext = true := rfl

private theorem nbdPresInit      : regFilePreserved [.x5, .x7] nbdSymInit.res.st.regs = true := rfl
private theorem nbdPresZeroA     : regFilePreserved [.x7] nbdSymZeroA.res.st.regs = true := rfl
private theorem nbdPresZeroB     : regFilePreserved [] nbdSymZeroB.res.st.regs = true := rfl
private theorem nbdPresOneInit   : regFilePreserved [.x6] nbdSymOneInit.res.st.regs = true := rfl
private theorem nbdPresLoopInit  : regFilePreserved [.x10, .x11] nbdSymLoopInit.res.st.regs = true := rfl
private theorem nbdPresMAddr     : regFilePreserved [.x7] nbdSymMAddr.res.st.regs = true := rfl
private theorem nbdPresRowBase   : regFilePreserved [.x7, .x13] nbdSymRowBase.res.st.regs = true := rfl
private theorem nbdPresSInit     : regFilePreserved [.x28, .x29] nbdSymSInit.res.st.regs = true := rfl
private theorem nbdPresDAddr     : regFilePreserved [.x30, .x31] nbdSymDAddr.res.st.regs = true := rfl
private theorem nbdPresDStep1    : regFilePreserved [.x28, .x29] nbdSymDStep1.res.st.regs = true := rfl
private theorem nbdPresDStep2    : regFilePreserved [] nbdSymDStep2.res.st.regs = true := rfl
private theorem nbdPresStoreAddr : regFilePreserved [.x30, .x31] nbdSymStoreAddr.res.st.regs = true := rfl
private theorem nbdPresSNext     : regFilePreserved [.x7] nbdSymSNext.res.st.regs = true := rfl
private theorem nbdPresMNext     : regFilePreserved [.x6] nbdSymMNext.res.st.regs = true := rfl

private theorem nbdMemNilInit      : nbdSymInit.res.st.mem = [] := rfl
private theorem nbdMemNilZeroA     : nbdSymZeroA.res.st.mem = [] := rfl
private theorem nbdMemNilZeroB     : nbdSymZeroB.res.st.mem = [] := rfl
private theorem nbdMemNilOneInit   : nbdSymOneInit.res.st.mem = [] := rfl
private theorem nbdMemNilLoopInit  : nbdSymLoopInit.res.st.mem = [] := rfl
private theorem nbdMemNilMAddr     : nbdSymMAddr.res.st.mem = [] := rfl
private theorem nbdMemNilRowBase   : nbdSymRowBase.res.st.mem = [] := rfl
private theorem nbdMemNilSInit     : nbdSymSInit.res.st.mem = [] := rfl
private theorem nbdMemNilDAddr     : nbdSymDAddr.res.st.mem = [] := rfl
private theorem nbdMemNilDStep1    : nbdSymDStep1.res.st.mem = [] := rfl
private theorem nbdMemNilDStep2    : nbdSymDStep2.res.st.mem = [] := rfl
private theorem nbdMemNilStoreAddr : nbdSymStoreAddr.res.st.mem = [] := rfl
private theorem nbdMemNilSNext     : nbdSymSNext.res.st.mem = [] := rfl
private theorem nbdMemNilMNext     : nbdSymMNext.res.st.mem = [] := rfl

private theorem nbd_decode_sd_x7_x0_0      : decodeInstruction 0x0003b023#32 = some (.base (.SD .x7 .x0 0#12)) := rfl
private theorem nbd_decode_sh_x5_x6_0      : decodeInstruction 0x00629023#32 = some (.base (.SH .x5 .x6 0#12)) := rfl
private theorem nbd_decode_lbu_x12_x7_m224 : decodeInstruction 0xf203c603#32 = some (.base (.LBU .x12 .x7 0xf20#12)) := rfl
private theorem nbd_decode_lhu_x30_x30_0   : decodeInstruction 0x000f5f03#32 = some (.base (.LHU .x30 .x30 0#12)) := rfl
private theorem nbd_decode_sh_x30_x28_64   : decodeInstruction 0x05cf1023#32 = some (.base (.SH .x30 .x28 0x40#12)) := rfl

/-- One iteration of the zeroing loop `bdp_z` (`words 3..5`): `t2 -= 8; sd zero, 0(t2); bne t2, t0`. -/
private theorem nbd_zero_iter {image : Image} {base : Word}
    (hcode : CodeAt image base newBuildDpCode)
    (hsubZeroA : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) nbdBlkZeroA)
    (hsubZeroB : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) nbdBlkZeroB)
    (hsd_code : newBuildDpCode[4]? = some 0x0003b023#32)
    (k : Nat) (hk : k < 64) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 3))
    (hx5 : s.getReg .x5 = ADDR_DP)
    (hx7 : s.getReg .x7 = ADDR_DP + BitVec.ofNat 64 (8 * (k + 1))) :
    ∃ t : MachineState,
      Steps image s 3 3 t ∧
      (k = 0 → t.pc = base + BitVec.ofNat 64 (4 * 6)) ∧
      (k ≠ 0 → t.pc = base + BitVec.ofNat 64 (4 * 3)) ∧
      t.getReg .x5 = ADDR_DP ∧
      t.getReg .x7 = ADDR_DP + BitVec.ofNat 64 (8 * k) ∧
      t.getMem (ADDR_DP + BitVec.ofNat 64 (8 * k)) = 0#64 ∧
      RegsPreserved [.x7] s t ∧
      (∀ a : Word, a ≠ ADDR_DP + BitVec.ofNat 64 (8 * k) → t.getMem a = s.getMem a) := by
  -- 1. ZeroA (1 step): `addi t2, t2, -8`
  have hstA := symRun_reloc nbdSymZeroA nbdIndepZeroA hsubZeroA s hpc trivial
  set s1 := nbdSymZeroA.res.st.toState s
    (nbdSymZeroA.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
  have hregs1 : RegsPreserved [.x7] s s1 := SymState.regsPreserved nbdPresZeroA s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil nbdMemNilZeroA s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 4) := by
    simp only [s1, SymState.toState_pc, nbdSymZeroA.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 3)) 4#64
  have hs1_x5 : s1.getReg .x5 = ADDR_DP := (hregs1 .x5 (by decide)).trans hx5
  have hs1_x7 : s1.getReg .x7 = ADDR_DP + BitVec.ofNat 64 (8 * k) := by
    simp only [s1, SymState.toState_getReg, nbdSymZeroA.res, RegFile.get, E.eval, BinOp.eval, hx7]
    exact nbd_dp_sub8 k hk
  -- 2. `sd zero, 0(t2)` (1 step)
  have hfetch_sd : fetch image s1 = some (.base (.SD .x7 .x0 0#12)) := by
    rw [CodeAt.fetch_at hcode 4 0x0003b023#32 hsd_code s1 hs1_pc, nbd_decode_sd_x7_x0_0]
  have hvalid_sd : accessValid (s1.getReg .x7 + signExtend12 0#12) 8 = true := by
    rw [hs1_x7, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero,
      show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add]
    exact accessValid_of_nat _ 8
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hstSd := nbd_steps_of_sd hfetch_sd hvalid_sd
  set s2 := (s1.setMem (s1.getReg .x7 + signExtend12 0#12) (s1.getReg .x0)).setPC (s1.pc + 4#64)
  have hregs2 : RegsPreserved [.x7] s s2 := fun r hr => hregs1 r hr
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 5) := by
    simp only [s2, nbd_pc_setPC, hs1_pc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
  have hs2_x5 : s2.getReg .x5 = ADDR_DP := hs1_x5
  have hs2_x7 : s2.getReg .x7 = ADDR_DP + BitVec.ofNat 64 (8 * k) := hs1_x7
  have hs2_mz : s2.getMem (ADDR_DP + BitVec.ofNat 64 (8 * k)) = 0#64 := by
    simp only [s2, MachineState.getMem_setPC, hs1_x7, show signExtend12 0#12 = 0#64 by rfl,
      BitVec.add_zero]
    rw [MachineState.getMem_setMem_eq]
    simp [MachineState.getReg]
  have hs2_mne : ∀ a : Word, a ≠ ADDR_DP + BitVec.ofNat 64 (8 * k) → s2.getMem a = s.getMem a := by
    intro a hne
    simp only [s2, MachineState.getMem_setPC, hs1_x7, show signExtend12 0#12 = 0#64 by rfl,
      BitVec.add_zero]
    rw [MachineState.getMem_setMem_ne hne, hmem1]
  -- 3. ZeroB (1 step): `bne t2, t0, bdp_z`
  have hstB := symRun_reloc nbdSymZeroB nbdIndepZeroB hsubZeroB s2 hs2_pc trivial
  set t := nbdSymZeroB.res.st.toState s2
    (nbdSymZeroB.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 5) - 0x1000#64))
  have hregs3 : RegsPreserved [.x7] s t :=
    hregs2.trans (SymState.regsPreserved nbdPresZeroB s2 _) (fun _ h => h) (by simp)
  have hmem3 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil nbdMemNilZeroB s2 _
  have hbr : nbdSymZeroB.res.pc.eval s2 = if k = 0 then 4100#64 else 4088#64 := by
    have h : nbdSymZeroB.res.pc.eval s2 =
        if (s2.getReg .x7 != s2.getReg .x5) = true then 4088#64 else 4100#64 := rfl
    rw [h, hs2_x7, hs2_x5, nbd_bne_dp k hk]
    by_cases hk0 : k = 0 <;> simp [hk0]
  have ht_pc_eq : t.pc = nbdSymZeroB.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 5) - 0x1000#64) :=
    rfl
  have ht_pc0 : k = 0 → t.pc = base + BitVec.ofNat 64 (4 * 6) := by
    intro hk0
    rw [ht_pc_eq, hbr, if_pos hk0]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 5)) 4#64
  have ht_pc1 : k ≠ 0 → t.pc = base + BitVec.ofNat 64 (4 * 3) := by
    intro hk0
    rw [ht_pc_eq, hbr, if_neg hk0]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 5)) 0xfffffffffffffff8#64
    rwa [show BitVec.ofNat 64 (4 * 5) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (4 * 3) by decide] at hrel
  refine ⟨t, Steps.of_eq ((hstA.trans hstSd).trans hstB) rfl rfl, ht_pc0, ht_pc1,
    (hregs3 .x5 (by decide)).trans hx5,
    (SymState.regsPreserved nbdPresZeroB s2 _ .x7 (by decide)).trans hs2_x7,
    (hmem3 _).trans hs2_mz, hregs3, fun a ha => (hmem3 a).trans (hs2_mne a ha)⟩

/-- Zeroing loop `bdp_z`: zeroes the `k + 1` dwords `[0x1400, 0x1400 + 8*(k+1))` (top down). -/
private theorem nbd_zero_loop {image : Image} {base : Word}
    (hcode : CodeAt image base newBuildDpCode)
    (hsubZeroA : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) nbdBlkZeroA)
    (hsubZeroB : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) nbdBlkZeroB)
    (hsd_code : newBuildDpCode[4]? = some 0x0003b023#32) :
    ∀ (k : Nat) (s : MachineState), k < 64 →
      s.pc = base + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x7 = ADDR_DP + BitVec.ofNat 64 (8 * (k + 1)) →
      ∃ t : MachineState,
        Steps image s (3 * (k + 1)) (3 * (k + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 6) ∧
        t.getReg .x5 = ADDR_DP ∧
        (∀ j ≤ k, t.getMem (ADDR_DP + BitVec.ofNat 64 (8 * j)) = 0#64) ∧
        RegsPreserved [.x7] s t ∧
        (∀ a : Word, (a.toNat < 0x1400 ∨ 0x1400 + 8 * (k + 1) ≤ a.toNat) →
          t.getMem a = s.getMem a) := by
  intro k
  induction k with
  | zero =>
    intro s hk hpc hx5 hx7
    obtain ⟨t, hst, htpc0, _, htx5, _, htz, hregs, hmne⟩ :=
      nbd_zero_iter hcode hsubZeroA hsubZeroB hsd_code 0 hk s hpc hx5 hx7
    refine ⟨t, hst, htpc0 rfl, htx5, fun j hj => ?_, hregs, fun a ha => hmne a ?_⟩
    · have hj0 : j = 0 := by omega
      subst hj0; exact htz
    · intro heq
      rw [heq, show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)] at ha
      omega
  | succ k ih =>
    intro s hk hpc hx5 hx7
    obtain ⟨s1, hst1, _, hs1pc, hs1x5, hs1x7, hs1z, hregs1, hmne1⟩ :=
      nbd_zero_iter hcode hsubZeroA hsubZeroB hsd_code (k + 1) hk s hpc hx5 hx7
    obtain ⟨t, hst2, htpc, htx5, htz, hregs2, hmout⟩ :=
      ih s1 (by omega) (hs1pc (by omega)) hs1x5 hs1x7
    refine ⟨t, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), htpc, htx5, ?_,
      hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), ?_⟩
    · intro j hj
      by_cases hjk : j ≤ k
      · exact htz j hjk
      · have hjeq : j = k + 1 := by omega
        subst hjeq
        have hgt : 0x1400 + 8 * (k + 1) ≤ (ADDR_DP + BitVec.ofNat 64 (8 * (k + 1))).toNat := by
          rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
            bv_ofNat_toNat_of_lt (by omega)]
        exact (hmout _ (Or.inr hgt)).trans hs1z
    · intro a ha
      have hne : a ≠ ADDR_DP + BitVec.ofNat 64 (8 * (k + 1)) := by
        intro heq
        rw [heq, show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega)] at ha
        omega
      exact (hmout a (by omega)).trans (hmne1 a hne)

/-- Inner `d` summation loop `bdp_d` (`words 19..26`, exits at `word 27`). -/
private theorem nbd_d_loop {image : Image} {base : Word}
    (hcode : CodeAt image base newBuildDpCode)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) nbdBlkDAddr)
    (hsubDStep1 : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) nbdBlkDStep1)
    (hsubDStep2 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) nbdBlkDStep2)
    (hlhu_code : newBuildDpCode[22]? = some 0x000f5f03#32)
    (m sIdx cap : Nat) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) (hsIdx : sIdx ≤ BGS_E) (hcap : cap ≤ 9) :
    ∀ (fuel d acc : Nat) (s : MachineState),
      d + fuel = min cap sIdx + 1 →
      1 ≤ fuel →
      acc + (∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + k))) < 2 ^ 16 →
      (∀ rem ≤ BGS_E, (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * (m - 1) + 2 * rem))).toNat =
        bgsDp (m - 1) rem) →
      s.pc = base + BitVec.ofNat 64 (4 * 19) →
      s.getReg .x7 = BitVec.ofNat 64 sIdx →
      s.getReg .x12 = BitVec.ofNat 64 cap →
      s.getReg .x13 = ADDR_DP + BitVec.ofNat 64 (64 * (m - 1)) →
      s.getReg .x28 = BitVec.ofNat 64 acc →
      s.getReg .x29 = BitVec.ofNat 64 d →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 8 * fuel ∧ c ≤ 8 * fuel ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 27) ∧
        t.getReg .x28 = BitVec.ofNat 64 (acc + ∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + k))) ∧
        RegsPreserved [.x28, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro fuel
  induction fuel with
  | zero => intro d acc s _ hpos; omega
  | succ fuel ih =>
    intro d acc s hdf _ hlt hrow hpc hx7 hx12 hx13 hx28 hx29
    have hd_le_cap : d ≤ cap := by omega
    have hd_le_s : d ≤ sIdx := by omega
    have hsd_le : sIdx - d ≤ BGS_E := by omega
    have hoff_lt : 64 * (m - 1) + 2 * (sIdx - d) + 2 ≤ 512 := by unfold BGS_E at hsIdx; omega
    -- 1. DAddr (3 steps): x30 = x13 + 2*(sIdx - d) = ADDR_DP + 64*(m-1) + 2*(sIdx - d)
    have hstAddr := symRun_reloc nbdSymDAddr nbdIndepDAddr hsubDAddr s hpc trivial
    set s1 := nbdSymDAddr.res.st.toState s
      (nbdSymDAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
    have hregs1 : RegsPreserved [.x30, .x31] s s1 := SymState.regsPreserved nbdPresDAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil nbdMemNilDAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 22) := by
      simp only [s1, SymState.toState_pc, nbdSymDAddr.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 0xc#64
    have hs_sub : BitVec.ofNat 64 sIdx - BitVec.ofNat 64 d = BitVec.ofNat 64 (sIdx - d) :=
      bv_ofNat_sub hd_le_s (by unfold BGS_E at hsIdx; omega)
    have hs1_x30 : s1.getReg .x30 = ADDR_DP + BitVec.ofNat 64 (64 * (m - 1) + 2 * (sIdx - d)) := by
      simp only [s1, SymState.toState_getReg, nbdSymDAddr.res, RegFile.get, E.eval, BinOp.eval,
        hx7, hx13, hx29, hs_sub]
      rw [nbd_bv_ofNat_shl1_eq (by unfold BGS_E at hsIdx; omega), BitVec.add_assoc, bv_ofNat_add]
    -- 2. `lhu t5, 0(t5)` (1 step)
    have hfetch_lhu : fetch image s1 = some (.base (.LHU .x30 .x30 0#12)) := by
      rw [CodeAt.fetch_at hcode 22 0x000f5f03#32 hlhu_code s1 hs1_pc, nbd_decode_lhu_x30_x30_0]
    have hvalid_lhu : accessValid (s1.getReg .x30 + signExtend12 0#12) 2 = true := by
      rw [hs1_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact nbd_accessValid_dp_hw hoff_lt (by omega)
    have hstLhu := Steps.of_lhu hfetch_lhu hvalid_lhu
    set s2 := (s1.setReg .x30 ((s1.getHalfword (s1.getReg .x30 + signExtend12 0#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x30, .x31] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x30 ∈ [.x30, .x31]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (fun _ h => h) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 23) := by
      simp only [s2, nbd_pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 (bgsDp (m - 1) (sIdx - d)) := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x30) (by decide),
        hs1_x30, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend16_toNat, show s1.getHalfword _ = s.getHalfword _ by
        unfold MachineState.getHalfword; rw [hmem1]]
      rw [hrow (sIdx - d) hsd_le]
      have hdp_le : bgsDp (m - 1) (sIdx - d) ≤ BGS_N :=
        nbd_bgsDp_le_N (m - 1) (by omega) (sIdx - d) hsd_le
      rw [bv_ofNat_toNat_of_lt (by unfold BGS_N at hdp_le; omega)]
    -- 3. DStep1 (3 steps): `add t3, t3, t5; addi t4, t4, 1; blt a2, t4, bdp_d_end`
    have hstStep1 := symRun_reloc nbdSymDStep1 nbdIndepDStep1 hsubDStep1 s2 hs2_pc trivial
    set s3 := nbdSymDStep1.res.st.toState s2
      (nbdSymDStep1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
    have hregs3 : RegsPreserved [.x28, .x29, .x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved nbdPresDStep1 s2 _) (by decide) (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil nbdMemNilDStep1 s2 _ a).trans (hmem2 a)
    have hs2_x12 : s2.getReg .x12 = BitVec.ofNat 64 cap := (hregs2 .x12 (by decide)).trans hx12
    have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 acc := (hregs2 .x28 (by decide)).trans hx28
    have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 d := (hregs2 .x29 (by decide)).trans hx29
    have hacc_add : BitVec.ofNat 64 acc + BitVec.ofNat 64 (bgsDp (m - 1) (sIdx - d)) =
        BitVec.ofNat 64 (acc + bgsDp (m - 1) (sIdx - d)) := bv_ofNat_add _ _
    have hd_add : BitVec.ofNat 64 d + 1#64 = BitVec.ofNat 64 (d + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (acc + bgsDp (m - 1) (sIdx - d)) := by
      simp only [s3, SymState.toState_getReg, nbdSymDStep1.res, RegFile.get, E.eval, BinOp.eval,
        hs2_x28, hs2_x30, hacc_add]
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
      simp only [s3, SymState.toState_getReg, nbdSymDStep1.res, RegFile.get, E.eval, BinOp.eval,
        hs2_x29, hd_add]
    have hbr1 : BitVec.slt (BitVec.ofNat 64 cap) (BitVec.ofNat 64 (d + 1)) = decide (cap < d + 1) :=
      bv_ofNat_slt (by omega) (by omega)
    have hsum_split :
        acc + (∑ k ∈ Finset.range (fuel + 1), bgsDp (m - 1) (sIdx - (d + k))) =
        (acc + bgsDp (m - 1) (sIdx - d)) +
          ∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + 1 + k)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsh : (∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + (k + 1)))) =
          ∑ k ∈ Finset.range fuel, bgsDp (m - 1) (sIdx - (d + 1 + k)) :=
        Finset.sum_congr rfl fun k _ => by rw [show d + (k + 1) = d + 1 + k by omega]
      rw [hsh]; omega
    by_cases hcap_end : cap < d + 1
    · have hfuel0 : fuel = 0 := by omega
      subst hfuel0
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 27) := by
        simp only [s3, SymState.toState_pc, nbdSymDStep1.res, E.eval, BinOp.eval, CmpOp.eval,
          hs2_x12, hs2_x29, hd_add, hbr1, hcap_end, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 23)) 0x10#64
      refine ⟨7, 7, s3, by omega, by omega,
        Steps.of_eq ((hstAddr.trans hstLhu).trans hstStep1) rfl rfl,
        hs3_pc, by rw [hsum_split]; simp [hs3_x28], hregs3, hmem3⟩
    · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 26) := by
        simp only [s3, SymState.toState_pc, nbdSymDStep1.res, E.eval, BinOp.eval, CmpOp.eval,
          hs2_x12, hs2_x29, hd_add, hbr1, hcap_end, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 23)) 0xc#64
      -- 4. DStep2 (1 step): `bge t2, t4, bdp_d`
      have hstStep2 := symRun_reloc nbdSymDStep2 nbdIndepDStep2 hsubDStep2 s3 hs3_pc trivial
      set s4 := nbdSymDStep2.res.st.toState s3
        (nbdSymDStep2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
      have hregs4 : RegsPreserved [.x28, .x29, .x30, .x31] s s4 :=
        hregs3.trans (SymState.regsPreserved nbdPresDStep2 s3 _) (fun _ h => h) (by simp)
      have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil nbdMemNilDStep2 s3 _ a).trans (hmem3 a)
      have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 sIdx := (hregs3 .x7 (by decide)).trans hx7
      have hbr2 : (!BitVec.slt (BitVec.ofNat 64 sIdx) (BitVec.ofNat 64 (d + 1))) =
          decide (d + 1 ≤ sIdx) := by
        rw [bv_ofNat_slt (by unfold BGS_E at hsIdx; omega) (by omega)]
        by_cases h : d + 1 ≤ sIdx
        · simp [h, show ¬ (sIdx < d + 1) by omega]
        · simp [h, show sIdx < d + 1 by omega]
      by_cases hs_cont : d + 1 ≤ sIdx
      · have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 19) := by
          simp only [s4, SymState.toState_pc, nbdSymDStep2.res, E.eval, BinOp.eval, CmpOp.eval,
            hs3_x7, hs3_x29, hbr2, hs_cont, decide_true, ↓reduceIte]
          simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0xffffffffffffffe4#64
        obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htx28, hrtail, htmem⟩ :=
          ih (d + 1) (acc + bgsDp (m - 1) (sIdx - d)) s4 (by omega) (by omega)
            (by omega)
            (fun rem hrem => by unfold MachineState.getHalfword; rw [hmem4]; exact hrow rem hrem)
            hs4_pc ((hregs4 .x7 (by decide)).trans hx7) ((hregs4 .x12 (by decide)).trans hx12)
            ((hregs4 .x13 (by decide)).trans hx13)
            ((SymState.regsPreserved nbdPresDStep2 s3 _ .x28 (by decide)).trans hs3_x28)
            ((SymState.regsPreserved nbdPresDStep2 s3 _ .x29 (by decide)).trans hs3_x29)
        refine ⟨8 + kt, 8 + ct, t, by omega, by omega,
          Steps.of_eq (((hstAddr.trans hstLhu).trans hstStep1).trans hstStep2 |>.trans hstTail)
            (by simp only [nbdSymDAddr.res, nbdSymDStep1.res, nbdSymDStep2.res]; try omega)
            (by simp only [nbdSymDAddr.res, nbdSymDStep1.res, nbdSymDStep2.res]; try omega),
          htpc, by rw [hsum_split]; exact htx28,
          hregs4.trans hrtail (fun _ h => h) (fun _ h => h),
          fun a => (htmem a).trans (hmem4 a)⟩
      · have hfuel0 : fuel = 0 := by omega
        subst hfuel0
        have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 27) := by
          simp only [s4, SymState.toState_pc, nbdSymDStep2.res, E.eval, BinOp.eval, CmpOp.eval,
            hs3_x7, hs3_x29, hbr2, hs_cont, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 4#64
        refine ⟨8, 8, s4, by omega, by omega,
          Steps.of_eq (((hstAddr.trans hstLhu).trans hstStep1).trans hstStep2) rfl rfl,
          hs4_pc,
          by rw [(SymState.regsPreserved nbdPresDStep2 s3 _ .x28 (by decide)).trans hs3_x28,
            hsum_split]; simp,
          hregs4, hmem4⟩

/-- Middle `s` loop `bdp_s` (`words 17..31`, fills row `m` for columns `sIdx..16`). -/
private theorem nbd_s_loop {image : Image} {base : Word}
    (hcode : CodeAt image base newBuildDpCode)
    (hsubSInit : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) nbdBlkSInit)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) nbdBlkDAddr)
    (hsubDStep1 : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) nbdBlkDStep1)
    (hsubDStep2 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) nbdBlkDStep2)
    (hsubStoreAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) nbdBlkStoreAddr)
    (hsubSNext : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) nbdBlkSNext)
    (hlhu_code : newBuildDpCode[22]? = some 0x000f5f03#32)
    (hsh_code : newBuildDpCode[29]? = some 0x05cf1023#32)
    (m : Nat) (hm1 : 1 ≤ m) (hm7 : m ≤ 7) :
    ∀ (remS sIdx : Nat) (s : MachineState),
      sIdx + remS = 17 → 1 ≤ remS →
      (∀ m' < m, ∀ rem ≤ BGS_E,
        (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem) →
      (∀ rem < sIdx,
        (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem))).toNat = bgsDp m rem) →
      s.pc = base + BitVec.ofNat 64 (4 * 17) →
      s.getReg .x7 = BitVec.ofNat 64 sIdx →
      s.getReg .x11 = 17#64 →
      s.getReg .x12 = BitVec.ofNat 64 (bgsCap (7 - m)) →
      s.getReg .x13 = ADDR_DP + BitVec.ofNat 64 (64 * (m - 1)) →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 90 * remS ∧ c ≤ 90 * remS ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 32) ∧
        (∀ m' ≤ m, ∀ rem ≤ BGS_E,
          (t.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem) ∧
        RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside bgsBuildDpMem s t := by
  intro remS
  induction remS with
  | zero => intro sIdx s _ hpos; omega
  | succ remS ih =>
    intro sIdx s hsr _ hprev hcur hpc hx7 hx11 hx12 hx13
    have hsIdx_le : sIdx ≤ BGS_E := by unfold BGS_E; omega
    -- 1. SInit (2 steps): x28 = 0, x29 = 0
    have hstSInit := symRun_reloc nbdSymSInit nbdIndepSInit hsubSInit s hpc trivial
    set s1 := nbdSymSInit.res.st.toState s
      (nbdSymSInit.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
    have hregs1 : RegsPreserved [.x28, .x29] s s1 := SymState.regsPreserved nbdPresSInit s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil nbdMemNilSInit s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [s1, SymState.toState_pc, nbdSymSInit.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 8#64
    -- 2. d loop (≤ 80 steps): computes x28 = bgsDp m sIdx
    have hsum_eq := nbd_sum_min_eq_bgsDp m sIdx hm1 hm7
    have hdp_lt : bgsDp m sIdx < 2 ^ 16 := by
      have hle := nbd_bgsDp_le_N m hm7 sIdx hsIdx_le; unfold BGS_N at hle; omega
    have hfuel_le : min (bgsCap (7 - m)) sIdx + 1 ≤ 10 := by
      have hc := bgsCap_le_nine (7 - m); omega
    obtain ⟨kd, cd, s2, hkd, hcd, hstD, hs2_pc, hs2_x28, hregsD, hmemD⟩ :=
      nbd_d_loop hcode hsubDAddr hsubDStep1 hsubDStep2 hlhu_code m sIdx (bgsCap (7 - m))
        hm1 hm7 hsIdx_le (bgsCap_le_nine _) (min (bgsCap (7 - m)) sIdx + 1) 0 0 s1
        (by omega) (by omega)
        (by simpa [hsum_eq] using hdp_lt)
        (fun rem hrem => by
          unfold MachineState.getHalfword; rw [hmem1]; exact hprev (m - 1) (by omega) rem hrem)
        hs1_pc ((hregs1 .x7 (by decide)).trans hx7) ((hregs1 .x12 (by decide)).trans hx12)
        ((hregs1 .x13 (by decide)).trans hx13)
        (by simp [s1, nbdSymSInit.res, RegFile.get, E.eval])
        (by simp [s1, nbdSymSInit.res, RegFile.get, E.eval])
    have hs2_x28' : s2.getReg .x28 = BitVec.ofNat 64 (bgsDp m sIdx) := by
      simpa [hsum_eq] using hs2_x28
    have hregs2 : RegsPreserved [.x28, .x29, .x30, .x31] s s2 :=
      hregs1.trans hregsD (by decide) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => (hmemD a).trans (hmem1 a)
    -- 3. StoreAddr (2 steps): x30 = x13 + 2*sIdx
    have hstAddr := symRun_reloc nbdSymStoreAddr nbdIndepStoreAddr hsubStoreAddr s2 hs2_pc trivial
    set s3 := nbdSymStoreAddr.res.st.toState s2
      (nbdSymStoreAddr.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
    have hregs3 : RegsPreserved [.x28, .x29, .x30, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved nbdPresStoreAddr s2 _) (fun _ h => h) (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil nbdMemNilStoreAddr s2 _ a).trans (hmem2 a)
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 29) := by
      simp only [s3, SymState.toState_pc, nbdSymStoreAddr.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 8#64
    have hs3_addr : s3.getReg .x30 + signExtend12 0x40#12 =
        ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * sIdx) := by
      have h2x7 : s2.getReg .x7 = BitVec.ofNat 64 sIdx := (hregs2 .x7 (by decide)).trans hx7
      have h2x13 : s2.getReg .x13 = ADDR_DP + BitVec.ofNat 64 (64 * (m - 1)) :=
        (hregs2 .x13 (by decide)).trans hx13
      simp only [s3, SymState.toState_getReg, nbdSymStoreAddr.res, RegFile.get, E.eval, BinOp.eval,
        h2x7, h2x13]
      rw [nbd_bv_ofNat_shl1_eq (by omega), show signExtend12 0x40#12 = BitVec.ofNat 64 64 by rfl,
        BitVec.add_assoc, BitVec.add_assoc, bv_ofNat_add, bv_ofNat_add,
        show 64 * (m - 1) + (2 * sIdx + 64) = 64 * m + 2 * sIdx by omega]
    have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (bgsDp m sIdx) :=
      (SymState.regsPreserved nbdPresStoreAddr s2 _ .x28 (by decide)).trans hs2_x28'
    -- 4. `sh t3, 64(t5)` (1 step): DP[m][sIdx] = bgsDp m sIdx
    have hfetch_sh : fetch image s3 = some (.base (.SH .x30 .x28 0x40#12)) := by
      rw [CodeAt.fetch_at hcode 29 0x05cf1023#32 hsh_code s3 hs3_pc, nbd_decode_sh_x30_x28_64]
    have hvalid_sh : accessValid (s3.getReg .x30 + signExtend12 0x40#12) 2 = true := by
      rw [hs3_addr]
      exact nbd_accessValid_dp_hw (by omega) (by omega)
    have hstSh := Steps.of_sh hfetch_sh hvalid_sh
    set s4 := (s3.setHalfword (s3.getReg .x30 + signExtend12 0x40#12) ((s3.getReg .x28).truncate 16)).setPC
      (s3.pc + 4#64)
    have hregs4 : RegsPreserved [.x28, .x29, .x30, .x31] s s4 :=
      hregs3.trans ((setHalfword_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem4_out : MemEqOutside bgsBuildDpMem s s4 := by
      intro a ha
      have h1 := nbd_setHalfword_dp_mem s3 (off := 64 * m + 2 * sIdx) (by omega)
        ((s3.getReg .x28).truncate 16) a ha
      simp only [s4, MachineState.getMem_setPC, hs3_addr]
      exact h1.trans (hmem3 a)
    have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 30) := by
      simp only [s4, nbd_pc_setPC, hs3_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs4_hw_eq : (s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * sIdx))).toNat =
        bgsDp m sIdx := by
      simp only [s4, nbd_getHalfword_setPC, hs3_addr, hs3_x28]
      rw [getHalfword_setHalfword_eq, bv_truncate16_ofNat_toNat hdp_lt]
    have hs4_hw_ne : ∀ off < 512, off % 2 = 0 → off ≠ 64 * m + 2 * sIdx →
        s4.getHalfword (ADDR_DP + BitVec.ofNat 64 off) = s.getHalfword (ADDR_DP + BitVec.ofNat 64 off) := by
      intro off hoff hal hne
      simp only [s4, nbd_getHalfword_setPC, hs3_addr]
      rw [getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by omega)]; omega)
        (nbd_dp_addr_ne (by omega) (by omega) hne)]
      unfold MachineState.getHalfword; rw [hmem3]
    -- 5. SNext (2 steps): `addi t2, t2, 1; blt t2, a1, bdp_s`
    have hstNext := symRun_reloc nbdSymSNext nbdIndepSNext hsubSNext s4 hs4_pc trivial
    set s5 := nbdSymSNext.res.st.toState s4
      (nbdSymSNext.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
    have hregs5 : RegsPreserved [.x7, .x28, .x29, .x30, .x31] s s5 :=
      hregs4.trans (SymState.regsPreserved nbdPresSNext s4 _) (by decide) (by decide)
    have hmem5_eq : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil nbdMemNilSNext s4 _
    have hmem5_out : MemEqOutside bgsBuildDpMem s s5 :=
      fun a ha => (hmem5_eq a).trans (hmem4_out a ha)
    have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 sIdx := (hregs4 .x7 (by decide)).trans hx7
    have hs4_x11 : s4.getReg .x11 = 17#64 := (hregs4 .x11 (by decide)).trans hx11
    have hs_add : BitVec.ofNat 64 sIdx + 1#64 = BitVec.ofNat 64 (sIdx + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hbrS : BitVec.slt (BitVec.ofNat 64 (sIdx + 1)) 17#64 = decide (sIdx + 1 < 17) := by
      rw [show (17#64 : Word) = BitVec.ofNat 64 17 by rfl]
      exact bv_ofNat_slt (by omega) (by decide)
    have hprev5 : ∀ m' < m, ∀ rem ≤ BGS_E,
        (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem := by
      intro m' hm' rem hrem
      have : s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem)) =
          s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem)) := by
        unfold MachineState.getHalfword; rw [hmem5_eq]
      rw [this, hs4_hw_ne _ (by unfold BGS_E at hrem; omega) (by omega)
        (by unfold BGS_E at hrem; omega)]
      exact hprev m' hm' rem hrem
    have hcur5 : ∀ rem < sIdx + 1,
        (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem))).toNat = bgsDp m rem := by
      intro rem hrem
      have : s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)) =
          s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)) := by
        unfold MachineState.getHalfword; rw [hmem5_eq]
      rw [this]
      by_cases hlt : rem < sIdx
      · rw [hs4_hw_ne _ (by omega) (by omega) (by omega)]; exact hcur rem hlt
      · have heq : rem = sIdx := by omega
        subst heq; exact hs4_hw_eq
    cases remS with
    | zero =>
      have hsIdx16 : sIdx = 16 := by omega
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 32) := by
        simp only [s5, SymState.toState_pc, nbdSymSNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_x7, hs4_x11, hs_add, hbrS, show ¬ (sIdx + 1 < 17) by omega, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 8#64
      refine ⟨2 + kd + 2 + 1 + 2, 2 + cd + 2 + 1 + 2, s5, by omega, by omega,
        Steps.of_eq ((((hstSInit.trans hstD).trans hstAddr).trans hstSh).trans hstNext)
          (by simp only [nbdSymSInit.res, nbdSymStoreAddr.res, nbdSymSNext.res]; try omega)
          (by simp only [nbdSymSInit.res, nbdSymStoreAddr.res, nbdSymSNext.res]; try omega),
        hs5_pc, ?_, hregs5, hmem5_out⟩
      intro m' hm' rem hrem
      by_cases hlt : m' < m
      · exact hprev5 m' hlt rem hrem
      · have heq : m' = m := by omega
        subst heq; exact hcur5 rem (by unfold BGS_E at hrem; omega)
    | succ remS' =>
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 17) := by
        simp only [s5, SymState.toState_pc, nbdSymSNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_x7, hs4_x11, hs_add, hbrS, show sIdx + 1 < 17 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 0xffffffffffffffcc#64
      have hs5_x7 : s5.getReg .x7 = BitVec.ofNat 64 (sIdx + 1) := by
        simp only [s5, SymState.toState_getReg, nbdSymSNext.res, RegFile.get, E.eval, BinOp.eval,
          hs4_x7, hs_add]
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htrow, hrtail, hmtail⟩ :=
        ih (sIdx + 1) s5 (by omega) (by omega) hprev5 hcur5 hs5_pc
          hs5_x7 ((hregs5 .x11 (by decide)).trans hx11) ((hregs5 .x12 (by decide)).trans hx12)
          ((hregs5 .x13 (by decide)).trans hx13)
      refine ⟨2 + kd + 2 + 1 + 2 + kt, 2 + cd + 2 + 1 + 2 + ct, t, by omega, by omega,
        Steps.of_eq (((((hstSInit.trans hstD).trans hstAddr).trans hstSh).trans hstNext).trans hstTail)
          (by simp only [nbdSymSInit.res, nbdSymStoreAddr.res, nbdSymSNext.res]; try omega)
          (by simp only [nbdSymSInit.res, nbdSymStoreAddr.res, nbdSymSNext.res]; try omega),
        htpc, htrow,
        hregs5.trans hrtail (fun _ h => h) (fun _ h => h),
        hmem5_out.trans hmtail⟩

/-- Outer `m` loop `bdp_m` (`words 10..33`, fills rows `m..7`). -/
private theorem nbd_m_loop {image : Image} {base : Word}
    (hcode : CodeAt image base newBuildDpCode)
    (hsubMAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) nbdBlkMAddr)
    (hsubRowBase : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) nbdBlkRowBase)
    (hsubSInit : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) nbdBlkSInit)
    (hsubDAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) nbdBlkDAddr)
    (hsubDStep1 : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) nbdBlkDStep1)
    (hsubDStep2 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) nbdBlkDStep2)
    (hsubStoreAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) nbdBlkStoreAddr)
    (hsubSNext : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) nbdBlkSNext)
    (hsubMNext : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) nbdBlkMNext)
    (hlbu_code : newBuildDpCode[12]? = some 0xf203c603#32)
    (hlhu_code : newBuildDpCode[22]? = some 0x000f5f03#32)
    (hsh_code : newBuildDpCode[29]? = some 0x05cf1023#32) :
    ∀ (remM m : Nat) (s : MachineState),
      1 ≤ m → m + remM = 8 → 1 ≤ remM →
      CCapTableAt s →
      (∀ m' < m, ∀ rem ≤ BGS_E,
        (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem) →
      s.pc = base + BitVec.ofNat 64 (4 * 10) →
      s.getReg .x5 = ADDR_DP →
      s.getReg .x6 = BitVec.ofNat 64 m →
      s.getReg .x10 = 7#64 →
      s.getReg .x11 = 17#64 →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 1600 * remM ∧ c ≤ 1600 * remM ∧
        Steps image s k c t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 34) ∧
        BgsDpTableAt t ∧
        RegsPreserved [.x6, .x7, .x12, .x13, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside bgsBuildDpMem s t := by
  intro remM
  induction remM with
  | zero => intro m s _ _ hpos; omega
  | succ remM ih =>
    intro m s hm1 hmr _ hccap hprev hpc hx5 hx6 hx10 hx11
    have hm7 : m ≤ 7 := by omega
    -- 1. MAddr (2 steps): x7 = ADDR_DP + (7 - m)
    have hstMAddr := symRun_reloc nbdSymMAddr nbdIndepMAddr hsubMAddr s hpc trivial
    set s1 := nbdSymMAddr.res.st.toState s
      (nbdSymMAddr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
    have hregs1 : RegsPreserved [.x7] s s1 := SymState.regsPreserved nbdPresMAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil nbdMemNilMAddr s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 12) := by
      simp only [s1, SymState.toState_pc, nbdSymMAddr.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 10)) 8#64
    have h7m_sub : 7#64 - BitVec.ofNat 64 m = BitVec.ofNat 64 (7 - m) := by
      rw [show (7#64 : Word) = BitVec.ofNat 64 7 by rfl]
      exact bv_ofNat_sub hm7 (by decide)
    have hs1_x7 : s1.getReg .x7 = ADDR_DP + BitVec.ofNat 64 (7 - m) := by
      simp only [s1, SymState.toState_getReg, nbdSymMAddr.res, RegFile.get, E.eval, BinOp.eval,
        hx10, hx6, hx5, h7m_sub]
    -- 2. `lbu a2, -224(t2)` (1 step): x12 = C_CAP[7 - m]
    have hfetch_lbu : fetch image s1 = some (.base (.LBU .x12 .x7 0xf20#12)) := by
      rw [CodeAt.fetch_at hcode 12 0xf203c603#32 hlbu_code s1 hs1_pc, nbd_decode_lbu_x12_x7_m224]
    have hs1_addr : s1.getReg .x7 + signExtend12 0xf20#12 = ADDR_CCAP + BitVec.ofNat 64 (7 - m) := by
      rw [hs1_x7]; exact nbd_ccap_addr (7 - m)
    have hvalid_lbu : accessValid (s1.getReg .x7 + signExtend12 0xf20#12) 1 = true := by
      rw [hs1_addr]
      exact nbd_accessValid_ccap_byte (by omega)
    have hstLbu := Steps.of_lbu hfetch_lbu hvalid_lbu
    set s2 := (s1.setReg .x12 ((s1.getByte (s1.getReg .x7 + signExtend12 0xf20#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x7, .x12] s s2 :=
      hregs1.trans ((setReg_regsPreserved (by decide : .x12 ∈ [.x7, .x12]) s1 _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (by decide) (fun _ h => h)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 13) := by
      simp only [s2, nbd_pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_x12 : s2.getReg .x12 = BitVec.ofNat 64 (bgsCap (7 - m)) := by
      simp only [s2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x12) (by decide),
        hs1_addr]
      have hb : s1.getByte (ADDR_CCAP + BitVec.ofNat 64 (7 - m)) = BitVec.ofNat 8 (bgsCap (7 - m)) := by
        unfold MachineState.getByte; rw [hmem1]; exact hccap (7 - m) (by omega)
      rw [hb]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend8_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nbd_bgsCap_val_lt_256 _),
          bv_ofNat_toNat_of_lt (lt_trans (nbd_bgsCap_val_lt_256 _) (by decide))]
    -- 3. RowBase (4 steps): x13 = ADDR_DP + 64*(m-1), x7 = 0
    have hstRB := symRun_reloc nbdSymRowBase nbdIndepRowBase hsubRowBase s2 hs2_pc trivial
    set s3 := nbdSymRowBase.res.st.toState s2
      (nbdSymRowBase.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
    have hregs3 : RegsPreserved [.x7, .x12, .x13] s s3 :=
      hregs2.trans (SymState.regsPreserved nbdPresRowBase s2 _) (by decide) (by decide)
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil nbdMemNilRowBase s2 _ a).trans (hmem2 a)
    have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 17) := by
      simp only [s3, SymState.toState_pc, nbdSymRowBase.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 13)) 0x10#64
    have hm_sub : BitVec.ofNat 64 m + 0xffffffffffffffff#64 = BitVec.ofNat 64 (m - 1) := by
      have := bv_ofNat_add_neg1 (n := m - 1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at this
    have hs3_x13 : s3.getReg .x13 = ADDR_DP + BitVec.ofNat 64 (64 * (m - 1)) := by
      have h2x5 : s2.getReg .x5 = ADDR_DP := (hregs2 .x5 (by decide)).trans hx5
      have h2x6 : s2.getReg .x6 = BitVec.ofNat 64 m := (hregs2 .x6 (by decide)).trans hx6
      simp only [s3, SymState.toState_getReg, nbdSymRowBase.res, RegFile.get, E.eval, BinOp.eval,
        h2x5, h2x6, hm_sub]
      rw [nbd_bv_ofNat_shl6_eq (by omega), BitVec.add_comm]
    have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 0 := by
      simp only [s3, SymState.toState_getReg, nbdSymRowBase.res, RegFile.get, E.eval]
    have hs3_x12 : s3.getReg .x12 = BitVec.ofNat 64 (bgsCap (7 - m)) :=
      (SymState.regsPreserved nbdPresRowBase s2 _ .x12 (by decide)).trans hs2_x12
    -- 4. s loop (≤ 90 * 17 steps)
    obtain ⟨ks, cs, s4, hks, hcs, hstS, hs4_pc, hrow4, hregsS, hmem4⟩ :=
      nbd_s_loop hcode hsubSInit hsubDAddr hsubDStep1 hsubDStep2 hsubStoreAddr hsubSNext
        hlhu_code hsh_code m hm1 hm7 17 0 s3 rfl (by decide)
        (fun m' hm' rem hrem => by
          unfold MachineState.getHalfword; rw [hmem3]; exact hprev m' hm' rem hrem)
        (fun rem hrem => by omega)
        hs3_pc hs3_x7 ((hregs3 .x11 (by decide)).trans hx11) hs3_x12 hs3_x13
    have hregs4 : RegsPreserved [.x7, .x12, .x13, .x28, .x29, .x30, .x31] s s4 :=
      hregs3.trans hregsS (by decide) (by decide)
    have hmem4' : MemEqOutside bgsBuildDpMem s s4 :=
      fun a ha => (hmem4 a ha).trans (hmem3 a)
    -- 5. MNext (2 steps): `addi t1, t1, 1; bge a0, t1, bdp_m`
    have hstNext := symRun_reloc nbdSymMNext nbdIndepMNext hsubMNext s4 hs4_pc trivial
    set s5 := nbdSymMNext.res.st.toState s4
      (nbdSymMNext.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 32) - 0x1000#64))
    have hregs5 : RegsPreserved [.x6, .x7, .x12, .x13, .x28, .x29, .x30, .x31] s s5 :=
      hregs4.trans (SymState.regsPreserved nbdPresMNext s4 _) (by decide) (by decide)
    have hmem5_eq : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil nbdMemNilMNext s4 _
    have hmem5 : MemEqOutside bgsBuildDpMem s s5 := fun a ha => (hmem5_eq a).trans (hmem4' a ha)
    have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 m := (hregs4 .x6 (by decide)).trans hx6
    have hs4_x10 : s4.getReg .x10 = 7#64 := (hregs4 .x10 (by decide)).trans hx10
    have hm_add : BitVec.ofNat 64 m + 1#64 = BitVec.ofNat 64 (m + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hbrM : (!BitVec.slt 7#64 (BitVec.ofNat 64 (m + 1))) = decide (m + 1 ≤ 7) := by
      rw [show (7#64 : Word) = BitVec.ofNat 64 7 by rfl, bv_ofNat_slt (by decide) (by omega)]
      by_cases h : m + 1 ≤ 7
      · simp [h, show ¬ (7 < m + 1) by omega]
      · simp [h, show 7 < m + 1 by omega]
    have hrow5 : ∀ m' ≤ m, ∀ rem ≤ BGS_E,
        (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem := by
      intro m' hm' rem hrem
      unfold MachineState.getHalfword; rw [hmem5_eq]; exact hrow4 m' hm' rem hrem
    cases remM with
    | zero =>
      have hm_eq : m = 7 := by omega
      subst hm_eq
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 34) := by
        simp only [s5, SymState.toState_pc, nbdSymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_x6, hs4_x10, hm_add, hbrM]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 32)) 8#64
      refine ⟨2 + 1 + 4 + ks + 2, 2 + 1 + 4 + cs + 2, s5, by omega, by omega,
        Steps.of_eq ((((hstMAddr.trans hstLbu).trans hstRB).trans hstS).trans hstNext)
          (by simp only [nbdSymMAddr.res, nbdSymRowBase.res, nbdSymMNext.res]; try omega)
          (by simp only [nbdSymMAddr.res, nbdSymRowBase.res, nbdSymMNext.res]; try omega),
        hs5_pc, hrow5, hregs5, hmem5⟩
    | succ remM' =>
      have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 10) := by
        simp only [s5, SymState.toState_pc, nbdSymMNext.res, E.eval, BinOp.eval, CmpOp.eval,
          hs4_x6, hs4_x10, hm_add, hbrM, show m + 1 ≤ 7 by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 32)) 0xffffffffffffffa8#64
      have hs5_x6 : s5.getReg .x6 = BitVec.ofNat 64 (m + 1) := by
        simp only [s5, SymState.toState_getReg, nbdSymMNext.res, RegFile.get, E.eval, BinOp.eval,
          hs4_x6, hm_add]
      have hccap5 : CCapTableAt s5 := by
        intro j hj
        rw [hmem5.getByte (by decide) (ADDR_CCAP + BitVec.ofNat 64 j) (by
          intro r hr; simp only [bgsBuildDpMem, List.mem_singleton] at hr; subst hr
          rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by omega)]
          left; omega)]
        exact hccap j hj
      obtain ⟨kt, ct, t, hkt, hct, hstTail, htpc, htDp, hrtail, hmtail⟩ :=
        ih (m + 1) s5 (by omega) (by omega) (by omega) hccap5
          (fun m' hm' rem hrem => hrow5 m' (by omega) rem hrem)
          hs5_pc ((hregs5 .x5 (by decide)).trans hx5) hs5_x6
          ((hregs5 .x10 (by decide)).trans hx10) ((hregs5 .x11 (by decide)).trans hx11)
      refine ⟨2 + 1 + 4 + ks + 2 + kt, 2 + 1 + 4 + cs + 2 + ct, t, by omega, by omega,
        Steps.of_eq (((((hstMAddr.trans hstLbu).trans hstRB).trans hstS).trans hstNext).trans hstTail)
          (by simp only [nbdSymMAddr.res, nbdSymRowBase.res, nbdSymMNext.res]; try omega)
          (by simp only [nbdSymMAddr.res, nbdSymRowBase.res, nbdSymMNext.res]; try omega),
        htpc, htDp,
        hregs5.trans hrtail (fun _ h => h) (fun _ h => h),
        hmem5.trans hmtail⟩

/-- Verified relocatable RV64IM specification for the `35`-word `bgs_build_dp` rewrite
    (same statement as `CodebookHelpers.bgsBuildDp_spec`, `≤ 15429` cycles). -/
theorem newBuildDp_spec {image : Image} {base : Word}
    (hcode : CodeAt image base newBuildDpCode)
    (s : MachineState) (hpc : s.pc = base) (hccap : CCapTableAt s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 11400 ∧ c ≤ 11400 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      BgsDpTableAt t ∧
      RegsPreserved bgsBuildDpClob s t ∧
      MemEqOutside bgsBuildDpMem s t := by
  have hsd_code   : newBuildDpCode[4]?  = some 0x0003b023#32 := rfl
  have hsh0_code  : newBuildDpCode[7]?  = some 0x00629023#32 := rfl
  have hlbu_code  : newBuildDpCode[12]? = some 0xf203c603#32 := rfl
  have hlhu_code  : newBuildDpCode[22]? = some 0x000f5f03#32 := rfl
  have hsh_code   : newBuildDpCode[29]? = some 0x05cf1023#32 := rfl
  have hret_code  : newBuildDpCode[34]? = some 0x00008067#32 := rfl
  have hsubInit      : CodeAt image base nbdBlkInit := by
    simpa [nbdBlkInit] using CodeAt.sub hcode 0 3 (by decide)
  have hsubZeroA     : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) nbdBlkZeroA :=
    CodeAt.sub hcode 3 1 (by decide)
  have hsubZeroB     : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) nbdBlkZeroB :=
    CodeAt.sub hcode 5 1 (by decide)
  have hsubOneInit   : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) nbdBlkOneInit :=
    CodeAt.sub hcode 6 1 (by decide)
  have hsubLoopInit  : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) nbdBlkLoopInit :=
    CodeAt.sub hcode 8 2 (by decide)
  have hsubMAddr     : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) nbdBlkMAddr :=
    CodeAt.sub hcode 10 2 (by decide)
  have hsubRowBase   : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) nbdBlkRowBase :=
    CodeAt.sub hcode 13 4 (by decide)
  have hsubSInit     : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) nbdBlkSInit :=
    CodeAt.sub hcode 17 2 (by decide)
  have hsubDAddr     : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) nbdBlkDAddr :=
    CodeAt.sub hcode 19 3 (by decide)
  have hsubDStep1    : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) nbdBlkDStep1 :=
    CodeAt.sub hcode 23 3 (by decide)
  have hsubDStep2    : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) nbdBlkDStep2 :=
    CodeAt.sub hcode 26 1 (by decide)
  have hsubStoreAddr : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) nbdBlkStoreAddr :=
    CodeAt.sub hcode 27 2 (by decide)
  have hsubSNext     : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) nbdBlkSNext :=
    CodeAt.sub hcode 30 2 (by decide)
  have hsubMNext     : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) nbdBlkMNext :=
    CodeAt.sub hcode 32 2 (by decide)
  -- 1. Init (3 steps): x5 = ADDR_DP, x7 = ADDR_DP + 512
  have hstInit := symRun_reloc nbdSymInit nbdIndepInit hsubInit s hpc trivial
  set s1 := nbdSymInit.res.st.toState s (nbdSymInit.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x7] s s1 := SymState.regsPreserved nbdPresInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil nbdMemNilInit s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 3) := by
    simp only [s1, SymState.toState_pc, nbdSymInit.res, E.eval]; exact bv_reloc_pc0 base 0xc#64
  have hs1_x5 : s1.getReg .x5 = ADDR_DP := by
    simp [s1, nbdSymInit.res, RegFile.get, E.eval, ADDR_DP]
  have hs1_x7 : s1.getReg .x7 = ADDR_DP + BitVec.ofNat 64 (8 * (63 + 1)) := by
    simp [s1, nbdSymInit.res, RegFile.get, E.eval, ADDR_DP]
  -- 2. Zero loop (192 steps)
  obtain ⟨s2, hstZ, hs2_pc, hs2_x5, hz2, hregsZ, hmoutZ⟩ :=
    nbd_zero_loop hcode hsubZeroA hsubZeroB hsd_code 63 s1 (by decide) hs1_pc hs1_x5 hs1_x7
  have hregs2 : RegsPreserved [.x5, .x7] s s2 :=
    hregs1.trans hregsZ (fun _ h => h) (by decide)
  have hmem2 : MemEqOutside bgsBuildDpMem s s2 := fun a ha => by
    have h1 := ha (0x1400, 0x1600) (by simp [bgsBuildDpMem])
    exact (hmoutZ a (by omega)).trans (hmem1 a)
  -- 3. OneInit (1 step): x6 = 1
  have hstOne := symRun_reloc nbdSymOneInit nbdIndepOneInit hsubOneInit s2 hs2_pc trivial
  set s3 := nbdSymOneInit.res.st.toState s2
    (nbdSymOneInit.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
  have hregs3 : RegsPreserved [.x5, .x6, .x7] s s3 :=
    hregs2.trans (SymState.regsPreserved nbdPresOneInit s2 _) (by decide) (by decide)
  have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil nbdMemNilOneInit s2 _
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 7) := by
    simp only [s3, SymState.toState_pc, nbdSymOneInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 6)) 4#64
  have hs3_x5 : s3.getReg .x5 = ADDR_DP :=
    (SymState.regsPreserved nbdPresOneInit s2 _ .x5 (by decide)).trans hs2_x5
  have hs3_x6 : s3.getReg .x6 = 1#64 := by simp [s3, nbdSymOneInit.res, RegFile.get, E.eval]
  -- 4. `sh t1, 0(t0)` (1 step): DP[0][0] = 1
  have hfetch_sh0 : fetch image s3 = some (.base (.SH .x5 .x6 0#12)) := by
    rw [CodeAt.fetch_at hcode 7 0x00629023#32 hsh0_code s3 hs3_pc, nbd_decode_sh_x5_x6_0]
  have hvalid_sh0 : accessValid (s3.getReg .x5 + signExtend12 0#12) 2 = true := by
    rw [hs3_x5, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    exact nbd_accessValid_dp_hw (off := 0) (by decide) (by decide)
  have hstSh0 := Steps.of_sh hfetch_sh0 hvalid_sh0
  set s4 := (s3.setHalfword (s3.getReg .x5 + signExtend12 0#12) ((s3.getReg .x6).truncate 16)).setPC
    (s3.pc + 4#64)
  have hregs4 : RegsPreserved [.x5, .x6, .x7] s s4 :=
    hregs3.trans ((setHalfword_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _)
      (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
  have hmem4 : MemEqOutside bgsBuildDpMem s s4 := fun a ha => by
    have h1 := nbd_setHalfword_dp_mem s3 (off := 0) (by decide) ((s3.getReg .x6).truncate 16) a ha
    simp only [s4, MachineState.getMem_setPC, hs3_x5, show signExtend12 0#12 = 0#64 by rfl]
    rw [show ADDR_DP + 0#64 = ADDR_DP + BitVec.ofNat 64 0 from rfl]
    exact h1.trans ((hmem3_eq a).trans (hmem2 a ha))
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 8) := by
    simp only [s4, nbd_pc_setPC, hs3_pc]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
  have hs4_x5 : s4.getReg .x5 = ADDR_DP := hs3_x5
  have hs4_x6 : s4.getReg .x6 = 1#64 := hs3_x6
  -- 5. LoopInit (2 steps): x10 = 7, x11 = 17
  have hstLI := symRun_reloc nbdSymLoopInit nbdIndepLoopInit hsubLoopInit s4 hs4_pc trivial
  set s5 := nbdSymLoopInit.res.st.toState s4
    (nbdSymLoopInit.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
  have hregs5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11] s s5 :=
    hregs4.trans (SymState.regsPreserved nbdPresLoopInit s4 _) (by decide) (by decide)
  have hmem5_eq : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil nbdMemNilLoopInit s4 _
  have hmem5 : MemEqOutside bgsBuildDpMem s s5 := fun a ha => (hmem5_eq a).trans (hmem4 a ha)
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 10) := by
    simp only [s5, SymState.toState_pc, nbdSymLoopInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 8)) 8#64
  have hs5_x5 : s5.getReg .x5 = ADDR_DP :=
    (SymState.regsPreserved nbdPresLoopInit s4 _ .x5 (by decide)).trans hs4_x5
  have hs5_x6 : s5.getReg .x6 = BitVec.ofNat 64 1 :=
    (SymState.regsPreserved nbdPresLoopInit s4 _ .x6 (by decide)).trans hs4_x6
  have hrow0 : ∀ m' < 1, ∀ rem ≤ BGS_E,
      (s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m' + 2 * rem))).toNat = bgsDp m' rem := by
    intro m' hm' rem hrem
    have hm0 : m' = 0 := by omega
    subst hm0
    have hsame : s5.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * 0 + 2 * rem)) =
        s4.getHalfword (ADDR_DP + BitVec.ofNat 64 (2 * rem)) := by
      unfold MachineState.getHalfword; rw [hmem5_eq]; simp
    rw [hsame]
    cases rem with
    | zero =>
      simp only [s4, nbd_getHalfword_setPC, hs3_x5, hs3_x6,
        show signExtend12 0#12 = 0#64 by rfl, Nat.mul_zero]
      rw [getHalfword_setHalfword_eq]; rfl
    | succ rem' =>
      simp only [s4, nbd_getHalfword_setPC, hs3_x5,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_ne _ _ _ _
        (by decide)
        (by rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem; omega)]; omega)
        (by intro heq
            have := congrArg BitVec.toNat heq
            rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem; omega)] at this
            simp only [BitVec.toNat_ofNat] at this; omega)]
      have hz_al : s3.getMem (alignToDword (ADDR_DP + BitVec.ofNat 64 (2 * (rem' + 1)))) = 0#64 := by
        rw [hmem3_eq]
        have ha : alignToDword (ADDR_DP + BitVec.ofNat 64 (2 * (rem' + 1))) =
            ADDR_DP + BitVec.ofNat 64 (8 * ((2 * (rem' + 1)) / 8)) := by
          apply BitVec.eq_of_toNat_eq
          rw [alignToDword_toNat, show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl,
              bv_ofNat_add, bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem; omega),
              bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem; omega)]
          omega
        rw [ha]
        exact hz2 ((2 * (rem' + 1)) / 8) (by unfold BGS_E at hrem; omega)
      rw [nbd_getHalfword_of_zero_mem hz_al]; rfl
  have hccap5 : CCapTableAt s5 := fun j hj => by
    rw [hmem5.getByte (by decide) (ADDR_CCAP + BitVec.ofNat 64 j) (by
      intro r hr; simp only [bgsBuildDpMem, List.mem_singleton] at hr; subst hr
      rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega)]
      left; omega)]
    exact hccap j hj
  -- 6. Outer m loop (≤ 1600 * 7 steps)
  obtain ⟨km, cm, s6, hkm, hcm, hstM, hs6_pc, hdp6, hregsM, hmemM⟩ :=
    nbd_m_loop hcode hsubMAddr hsubRowBase hsubSInit hsubDAddr hsubDStep1 hsubDStep2
      hsubStoreAddr hsubSNext hsubMNext hlbu_code hlhu_code hsh_code
      7 1 s5 le_rfl rfl (by decide) hccap5 hrow0 hs5_pc hs5_x5 hs5_x6
      (by simp [s5, nbdSymLoopInit.res, RegFile.get, E.eval])
      (by simp [s5, nbdSymLoopInit.res, RegFile.get, E.eval])
  have hregs6 : RegsPreserved bgsBuildDpClob s s6 :=
    hregs5.trans hregsM (by decide) (by decide)
  have hmem6 : MemEqOutside bgsBuildDpMem s s6 := hmem5.trans hmemM
  -- 7. ret (1 step)
  have hstRet := Steps.of_ret hcode 34 hret_code s6 hs6_pc
  set t := s6.setPC (s6.getReg .x1 &&& ~~~1#64)
  refine ⟨3 + 192 + 1 + 1 + 2 + km + 1, 3 + 192 + 1 + 1 + 2 + cm + 1, t,
    by omega, by omega,
    Steps.of_eq ((((((hstInit.trans hstZ).trans hstOne).trans hstSh0).trans hstLI).trans hstM).trans hstRet)
      (by simp only [nbdSymInit.res, nbdSymOneInit.res, nbdSymLoopInit.res]; try omega)
      (by simp only [nbdSymInit.res, nbdSymOneInit.res, nbdSymLoopInit.res]; try omega),
    by change s6.getReg .x1 &&& ~~~1#64 = _; rw [hregs6 .x1 (by decide)],
    fun m hm rem hrem => by
      simp only [t, nbd_getHalfword_setPC]; exact hdp6 m hm rem hrem,
    hregs6.trans (setPC_regsPreserved [] s6 _) (fun _ h => h) (by simp),
    hmem6.trans (setPC_memEqOutside bgsBuildDpMem s6 _)⟩

end NewBuildDpSec

set_option maxRecDepth 100000 in
theorem bgsBuildDpCode_eq_new : bgsBuildDpCode = newBuildDpCode := by decide

/-- Verified relocatable RV64IM specification for `bgs_build_dp` (`35` insns, `≤ 15429` cycles). -/
theorem bgsBuildDp_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsBuildDpCode)
    (s : MachineState) (hpc : s.pc = base) (hccap : CCapTableAt s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 11400 ∧ c ≤ 11400 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      BgsDpTableAt t ∧
      RegsPreserved bgsBuildDpClob s t ∧
      MemEqOutside bgsBuildDpMem s t := by
  rw [bgsBuildDpCode_eq_new] at hcode
  exact newBuildDp_spec hcode s hpc hccap



/-! ============================================================================
    SECTION 3: `bgs_check_hmsg` (`48` insns, `≤ 46` steps, `≤ 55` cycles, writes `ADDR_POS`)
    ============================================================================ -/

/-- Exact set of registers clobbered by `bgs_check_hmsg`. -/
def bgsCheckHMsgClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30]

/-- Memory range written by `bgs_check_hmsg`: `ADDR_POS[0..8)` (`[0x1388, 0x1390)`). -/
def bgsCheckHMsgMem : List (Nat × Nat) := [(0x1388, 0x1390)]

private def bchBlk0    : List (BitVec 32) := (bgsCheckHMsgCode.drop 0).take 14
private def bchBlk1    : List (BitVec 32) := (bgsCheckHMsgCode.drop 14).take 8
private def bchBlk2    : List (BitVec 32) := (bgsCheckHMsgCode.drop 22).take 2
private def bchBlkOk   : List (BitVec 32) := (bgsCheckHMsgCode.drop 24).take 10
private def bchBlkFail : List (BitVec 32) := (bgsCheckHMsgCode.drop 35).take 1

shrincs_block bchSym0    := symRun {} bchBlk0 0x1000#64 20
shrincs_block bchSym1    := symRun {} bchBlk1 0x1000#64 16
shrincs_block bchSym2    := symRun {} bchBlk2 0x1000#64 6
shrincs_block bchSymOk   := symRun {} bchBlkOk 0x1000#64 20
shrincs_block bchSymFail := symRun {} bchBlkFail 0x1000#64 4

private theorem bchIndep0    : allPcIndep bchBlk0 = true := rfl
private theorem bchIndep1    : allPcIndep bchBlk1 = true := rfl
private theorem bchIndep2    : allPcIndep bchBlk2 = true := rfl
private theorem bchIndepOk   : allPcIndep bchBlkOk = true := rfl
private theorem bchIndepFail : allPcIndep bchBlkFail = true := rfl

private theorem bchPres0    : regFilePreserved [.x5, .x6, .x7, .x11, .x28, .x29] bchSym0.res.st.regs = true := rfl
private theorem bchPres1    : regFilePreserved [.x7, .x12, .x29, .x30] bchSym1.res.st.regs = true := rfl
private theorem bchPres2    : regFilePreserved [.x30] bchSym2.res.st.regs = true := rfl
private theorem bchPresOk   : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] bchSymOk.res.st.regs = true := rfl
private theorem bchPresFail : regFilePreserved [.x10] bchSymFail.res.st.regs = true := rfl

private theorem bchMemNil0    : bchSym0.res.st.mem = [] := rfl
private theorem bchMemNil1    : bchSym1.res.st.mem = [] := rfl
private theorem bchMemNil2    : bchSym2.res.st.mem = [] := rfl
private theorem bchMemNilFail : bchSymFail.res.st.mem = [] := rfl

private theorem hmsg_x49_word (ans : BitVec 256) :
    (((hMsgW0 ans) >>> ((28#64 : Word).toNat % 64)) |||
      (((hMsgW1 ans) >>> ((51#64 : Word).toNat % 64)) <<< ((36#64 : Word).toNat % 64))) =
      BitVec.ofNat 64 (hMsgX49 ans) := by
  have hlo := (extractX49Lo36 ans).isLt
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat]
  unfold hMsgX49
  rw [Nat.mul_comm, testBit_add_mul_two_pow hlo]
  simp only [hMsgW0, hMsgW1, extractX49Lo36, extractX49Hi13, BitVec.getLsbD_or,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.testBit_toNat, hi, decide_true, Bool.true_and, Nat.zero_add,
    show (28#64 : Word).toNat % 64 = 28 from rfl,
    show (51#64 : Word).toNat % 64 = 51 from rfl,
    show (36#64 : Word).toNat % 64 = 36 from rfl]
  by_cases h36 : i < 36
  · simp [h36, show 28 + i < 64 by omega]
  · by_cases h49 : i < 49
    · simp [h36, show ¬ (28 + i < 64) by omega,
        show 51 + (i - 36) < 64 by omega, show i - 36 < 13 by omega,
        show 64 + (51 + (i - 36)) = 115 + (i - 36) by omega]
    · simp [h36, show ¬ (28 + i < 64) by omega,
        show ¬ (51 + (i - 36) < 64) by omega, show ¬ (i - 36 < 13) by omega]

private theorem hmsg_pos_word (ans : BitVec 256) (leaf3 : Nat) (hlf : leaf3 < htN 3) :
    ((((hMsgW0 ans) <<< ((36#64 : Word).toNat % 64)) >>> ((36#64 : Word).toNat % 64)) |||
      ((BitVec.ofNat 64 leaf3) <<< ((28#64 : Word).toNat % 64))) =
      BitVec.ofNat 64 ((extractPosLo28 ans).toNat + leaf3 * 2 ^ 28) := by
  have hlo := (extractPosLo28 ans).isLt
  have hlf9 : leaf3 < 2 ^ 9 := lt_trans hlf (by decide)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat, testBit_add_mul_two_pow hlo]
  simp only [hMsgW0, extractPosLo28, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    BitVec.testBit_toNat, hi, decide_true, Bool.true_and, Nat.zero_add,
    show (36#64 : Word).toNat % 64 = 36 from rfl,
    show (28#64 : Word).toNat % 64 = 28 from rfl]
  by_cases h28 : i < 28
  · simp [h28, hi, show 36 + i < 64 by omega, show ¬ (36 + i < 36) by omega, show 36 + i - 36 = i by omega]
  · simp [h28, show ¬ (36 + i < 64) by omega, show i - 28 < 64 by omega]

private theorem hmsg_x49_lim_word :
    (562944096000000#64 : Word) = BitVec.ofNat 64 HMSG_X49_LIM := by decide

private theorem hmsg_lim4_word :
    (0xffffd7b576743000#64 : Word) = BitVec.ofNat 64 BGS_LIM4 := by decide

private theorem hmsg_tgate_word :
    (0x0000000000fbc520#64 : Word) = BitVec.ofNat 64 T_GATE := by decide

private theorem hmsg_htn3_word :
    (416#64 : Word) = BitVec.ofNat 64 (htN 3) := by decide

/-- Acceptance predicate of `bgs_check_hmsg` (Joint `X49`, exact match to `Codebook.decodeHMsgCarry`). -/
def hmsgGateOk (ans : BitVec 256) : Prop :=
  hMsgX49 ans < HMSG_X49_LIM ∧
    (hMsgW2 ans).toNat < BGS_LIM4 ∧
    (hMsgW3 ans).toNat < BGS_LIM4

instance (ans : BitVec 256) : Decidable (hmsgGateOk ans) := by unfold hmsgGateOk; infer_instance

/-- `decodeHMsgCarry` accepts iff `bgs_check_hmsg`'s test passes. -/
theorem decodeHMsgCarry_isSome_iff_gateOk (ans : BitVec 256) :
    (decodeHMsgCarry ans).isSome = true ↔ hmsgGateOk ans := by
  unfold decodeHMsgCarry hmsgGateOk
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun hc => (by cases hc), fun h' => absurd h' h⟩

private theorem bch_fail_finish {image : Image} {base : Word}
    (hcode : CodeAt image base bgsCheckHMsgCode)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 35)) bchBlkFail)
    (hretFail_code : bgsCheckHMsgCode[36]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 35)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hstFail := symRun_reloc bchSymFail bchIndepFail hsubFail s hpc trivial
  set s2 := bchSymFail.res.st.toState s
    (bchSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 35) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved bchPresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil bchMemNilFail s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 36) := by
    simp only [s2, SymState.toState_pc, bchSymFail.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 35)) 4#64
  have hstRet := Steps.of_ret hcode 36 hretFail_code s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstFail.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, bchSymFail.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

/-- Verified relocatable RV64IM specification for `bgs_check_hmsg` (`48` insns, `≤ 46` steps, `≤ 55` cycles,
    writes `ADDR_POS = 0x1388`): matches `Codebook.decodeHMsgCarry ans`.
    On accept (`hmsgGateOk ans`), stores 37-bit `pos` at `ADDR_POS`, returns `a0 = 1`, `a1 = carry_msg`,
    `a2 = leaf3`. On reject, returns `a0 = 0` with zero memory writes. -/
theorem bgsCheckHMsg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsCheckHMsgCode)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 46 ∧ c ≤ 55 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if hmsgGateOk ans then 1#64 else 0#64) ∧
      (hmsgGateOk ans →
        t.getReg .x11 = BitVec.ofNat 64 ((hMsgX49 ans / T_GATE) / htN 3) ∧
        t.getReg .x12 = BitVec.ofNat 64 ((hMsgX49 ans / T_GATE) % htN 3) ∧
        t.getMem ADDR_POS = BitVec.ofNat 64 (mkGoodDigestOfAns ans).pos.toNat) ∧
      (¬ hmsgGateOk ans → ∀ a, t.getMem a = s.getMem a) ∧
      RegsPreserved bgsCheckHMsgClob s t ∧
      MemEqOutside bgsCheckHMsgMem s t := by
  have hretOk_code   : bgsCheckHMsgCode[34]? = some 0x00008067#32 := rfl
  have hretFail_code : bgsCheckHMsgCode[36]? = some 0x00008067#32 := rfl
  have hsub0    : CodeAt image base bchBlk0 := by simpa [bchBlk0] using CodeAt.sub hcode 0 14 (by decide)
  have hsub1    : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) bchBlk1 := CodeAt.sub hcode 14 8 (by decide)
  have hsub2    : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) bchBlk2 := CodeAt.sub hcode 22 2 (by decide)
  have hsubOk   : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) bchBlkOk := CodeAt.sub hcode 24 10 (by decide)
  have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 35)) bchBlkFail := CodeAt.sub hcode 35 1 (by decide)
  have hm0' : s.getMem 0x1240#64 = hMsgW0 ans := hm0
  have hm1' : s.getMem 0x1248#64 = hMsgW1 ans := hm1
  have hm2' : s.getMem 0x1250#64 = hMsgW2 ans := hm2
  have hm3' : s.getMem 0x1258#64 = hMsgW3 ans := hm3
  -- 1. bchBlk0 (17 steps, 17 cyc): check X49 < HMSG_X49_LIM
  have hobl0 : bchSym0.res.obligs s := by simp [Result.obligs, bchSym0.res, Oblig.all]
  have hst0 := symRun_reloc bchSym0 bchIndep0 hsub0 s hpc hobl0
  set s1 := bchSym0.res.st.toState s (bchSym0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x11, .x28, .x29] s s1 := SymState.regsPreserved bchPres0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bchMemNil0 s _
  have hx49_lt64 : hMsgX49 ans < 2 ^ 64 := lt_trans (hMsgX49_lt ans) (by decide)
  have hlim_lt64 : HMSG_X49_LIM < 2 ^ 64 := lt_trans hmsgX49Lim_lt (by decide)
  have hult0 : BitVec.ult
      (((hMsgW0 ans) >>> ((28#64 : Word).toNat % 64)) |||
        (((hMsgW1 ans) >>> ((51#64 : Word).toNat % 64)) <<< ((36#64 : Word).toNat % 64)))
      562944096000000#64 = decide (hMsgX49 ans < HMSG_X49_LIM) := by
    rw [hmsg_x49_word, hmsg_x49_lim_word, bv_ult_eq, bv_ofNat_toNat_of_lt hx49_lt64,
      bv_ofNat_toNat_of_lt hlim_lt64]
  by_cases hx : hMsgX49 ans < HMSG_X49_LIM
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 14) := by
      simp only [s1, SymState.toState_pc, bchSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hm0', hm1', hult0, hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x38#64
    have hs1_x5 : s1.getReg .x5 = 0x1240#64 := by
      simp [s1, bchSym0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
    have hs1_x6 : s1.getReg .x6 = hMsgW0 ans := by
      simp [s1, bchSym0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm0']
    have hs1_x28 : s1.getReg .x28 = BitVec.ofNat 64 (hMsgX49 ans) := by
      simp only [s1, SymState.toState_getReg, bchSym0.res, RegFile.get, E.eval, BinOp.eval,
        CmpOp.eval, Addr.eval, hm0', hm1']
      exact hmsg_x49_word ans
    -- 2. bchBlk1 (12 steps, 12 cyc): check W2 < BGS_LIM4
    have hobl1 : bchSym1.res.obligs s1 := by
      simp [Result.obligs, bchSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_x5]; decide
    have hst1 := symRun_reloc bchSym1 bchIndep1 hsub1 s1 hs1_pc hobl1
    set s2 := bchSym1.res.st.toState s1 (bchSym1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
    have hregs2 : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x28, .x29, .x30] s s2 :=
      hregs1.trans (SymState.regsPreserved bchPres1 s1 _) (by decide) (by decide)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil bchMemNil1 s1 _ a).trans (hmem1 a)
    have hs1_m2 : s1.getMem (0x1240#64 + 16#64) = hMsgW2 ans := by rw [hmem1]; exact hm2'
    have hult1 : BitVec.ult (hMsgW2 ans) 0xffffd7b576743000#64 = decide ((hMsgW2 ans).toNat < BGS_LIM4) := by
      rw [hmsg_lim4_word, bv_ult_eq, bv_ofNat_toNat_of_lt bgsLim4_lt]
    by_cases hw2 : (hMsgW2 ans).toNat < BGS_LIM4
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 22) := by
        simp only [s2, SymState.toState_pc, bchSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hs1_x5, hs1_m2, hult1, hw2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0x20#64
      have hs2_x5 : s2.getReg .x5 = 0x1240#64 :=
        (SymState.regsPreserved bchPres1 s1 _ .x5 (by decide)).trans hs1_x5
      have hs2_x6 : s2.getReg .x6 = hMsgW0 ans :=
        (SymState.regsPreserved bchPres1 s1 _ .x6 (by decide)).trans hs1_x6
      have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 (hMsgX49 ans) :=
        (SymState.regsPreserved bchPres1 s1 _ .x28 (by decide)).trans hs1_x28
      have hs2_x29 : s2.getReg .x29 = 0xffffd7b576743000#64 := by
        simp [s2, bchSym1.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
      -- 3. bchBlk2 (2 steps, 2 cyc): check W3 < BGS_LIM4
      have hobl2 : bchSym2.res.obligs s2 := by
        simp [Result.obligs, bchSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs2_x5]; decide
      have hst2 := symRun_reloc bchSym2 bchIndep2 hsub2 s2 hs2_pc hobl2
      set s3 := bchSym2.res.st.toState s2 (bchSym2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
      have hregs3 : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x28, .x29, .x30] s s3 :=
        hregs2.trans (SymState.regsPreserved bchPres2 s2 _) (fun _ h => h) (by decide)
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil bchMemNil2 s2 _ a).trans (hmem2 a)
      have hs2_m3 : s2.getMem (0x1240#64 + 24#64) = hMsgW3 ans := by rw [hmem2]; exact hm3'
      have hult2 : BitVec.ult (hMsgW3 ans) 0xffffd7b576743000#64 = decide ((hMsgW3 ans).toNat < BGS_LIM4) := by
        rw [hmsg_lim4_word, bv_ult_eq, bv_ofNat_toNat_of_lt bgsLim4_lt]
      by_cases hw3 : (hMsgW3 ans).toNat < BGS_LIM4
      · have hok : hmsgGateOk ans := ⟨hx, hw2, hw3⟩
        have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 24) := by
          simp only [s3, SymState.toState_pc, bchSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
            hs2_x5, hs2_x29, hs2_m3, hult2, hw3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 22)) 0x8#64
        have hs3_x6 : s3.getReg .x6 = hMsgW0 ans :=
          (SymState.regsPreserved bchPres2 s2 _ .x6 (by decide)).trans hs2_x6
        have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (hMsgX49 ans) :=
          (SymState.regsPreserved bchPres2 s2 _ .x28 (by decide)).trans hs2_x28
        -- 4. bchBlkOk (14 steps, 23 cyc): compute leaf3, carry_msg, store pos at ADDR_POS, a0 = 1
        have hs1_x11 : s1.getReg .x11 = 0x0000000000fbc520#64 := by simp [s1, bchSym0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
        have hs2_x11 : s2.getReg .x11 = 0x0000000000fbc520#64 := (SymState.regsPreserved bchPres1 s1 _ .x11 (by decide)).trans hs1_x11
        have hs3_x11 : s3.getReg .x11 = 0x0000000000fbc520#64 := (SymState.regsPreserved bchPres2 s2 _ .x11 (by decide)).trans hs2_x11
        have hs3_x5 : s3.getReg .x5 = 0x1240#64 := (SymState.regsPreserved bchPres2 s2 _ .x5 (by decide)).trans hs2_x5
        have hoblOk : bchSymOk.res.obligs s3 := by
          simp [Result.obligs, bchSymOk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_x5]; decide
        have hstOk := symRun_reloc bchSymOk bchIndepOk hsubOk s3 hs3_pc hoblOk
        set s4 := bchSymOk.res.st.toState s3 (bchSymOk.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
        have hregs4 : RegsPreserved bgsCheckHMsgClob s s4 :=
          hregs3.trans (SymState.regsPreserved bchPresOk s3 _) (by decide) (by decide)
        have hmem4_out : MemEqOutside bgsCheckHMsgMem s s4 := fun a ha => by
          have hne : a ≠ 0x1388#64 := by
            intro heq
            have h1 := ha (0x1388, 0x1390) (by simp [bgsCheckHMsgMem])
            rw [heq] at h1; simp at h1
          have h1 : s4.getMem a = s3.getMem a := by
            simp [s4, SymState.toState_getMem, bchSymOk.res, memEval, Addr.eval, E.eval, BinOp.eval, hs3_x5, hne]
          exact h1.trans (hmem3 a)
        have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 34) := by
          simp only [s4, SymState.toState_pc, bchSymOk.res, E.eval, BinOp.eval, CmpOp.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) 0x28#64
        have hq_eq : rv64_divu (BitVec.ofNat 64 (hMsgX49 ans)) 0x0000000000fbc520#64 =
            BitVec.ofNat 64 (hMsgX49 ans / T_GATE) := by
          rw [hmsg_tgate_word]
          exact rv64_divu_ofNat _ _ hx49_lt64 (by decide) (by decide)
        have hq_lt64 : hMsgX49 ans / T_GATE < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx49_lt64
        have hlf_eq : rv64_remu (BitVec.ofNat 64 (hMsgX49 ans / T_GATE)) 416#64 =
            BitVec.ofNat 64 ((hMsgX49 ans / T_GATE) % htN 3) := by
          rw [hmsg_htn3_word]
          exact rv64_remu_ofNat _ _ hq_lt64 (by decide) (by decide)
        have hcy_eq : rv64_divu (BitVec.ofNat 64 (hMsgX49 ans / T_GATE)) 416#64 =
            BitVec.ofNat 64 ((hMsgX49 ans / T_GATE) / htN 3) := by
          rw [hmsg_htn3_word]
          exact rv64_divu_ofNat _ _ hq_lt64 (by decide) (by decide)
        have hstRet := Steps.of_ret hcode 34 hretOk_code s4 hs4_pc
        set t := s4.setPC (s4.getReg .x1 &&& ~~~1#64)
        have hpos_toNat : (mkGoodDigestOfAns ans).pos.toNat =
            (extractPosLo28 ans).toNat + ((hMsgX49 ans / T_GATE) % htN 3) * 2 ^ 28 := by
          unfold mkGoodDigestOfAns; dsimp only
          have hlo := (extractPosLo28 ans).isLt
          have hlf : (hMsgX49 ans / T_GATE) % htN 3 < htN 3 := Nat.mod_lt _ (by decide)
          have hlt37 : (extractPosLo28 ans).toNat + ((hMsgX49 ans / T_GATE) % htN 3) * 2 ^ 28 < 2 ^ 37 := by
            have : htN 3 = 416 := rfl; omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt37]
        refine ⟨35, 53, t, by decide, by decide,
          Steps.of_eq (((hst0.trans hst1).trans hst2).trans (hstOk.trans hstRet)) rfl rfl,
          by change s4.getReg .x1 &&& ~~~1#64 = _; rw [hregs4 .x1 (by decide)],
          by simp only [t, MachineState.getReg_setPC, hok, ↓reduceIte]; simp [s4, bchSymOk.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval],
          fun _ => ⟨?_, ?_, ?_⟩,
          fun hno => absurd hok hno,
          hregs4.trans (setPC_regsPreserved [] s4 _) (fun _ h => h) (by simp),
          hmem4_out.trans (setPC_memEqOutside bgsCheckHMsgMem s4 _)⟩
        · simp only [t, MachineState.getReg_setPC, s4, SymState.toState_getReg, bchSymOk.res, RegFile.get,
            E.eval, BinOp.eval, CmpOp.eval, hs3_x5, hs3_x11, hs3_x28, hq_eq, hcy_eq]
        · simp only [t, MachineState.getReg_setPC, s4, SymState.toState_getReg, bchSymOk.res, RegFile.get,
            E.eval, BinOp.eval, CmpOp.eval, hs3_x5, hs3_x11, hs3_x28, hq_eq, hlf_eq]
        · simp only [t, MachineState.getMem_setPC, s4, SymState.toState_getMem, bchSymOk.res, memEval,
            Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs3_x6, hs3_x5, hs3_x11, hs3_x28, hq_eq, hlf_eq, ADDR_POS,
            beq_self_eq_true, ↓reduceIte]
          rw [hpos_toNat]
          exact hmsg_pos_word ans _ (Nat.mod_lt _ (by decide))
      · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 35) := by
          simp only [s3, SymState.toState_pc, bchSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
            hs2_x5, hs2_x29, hs2_m3, hult2, hw3, decide_false, Bool.not_false, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 22)) 0x34#64
        obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish hcode hsubFail hretFail_code s3 hs3_pc
        have hno : ¬ hmsgGateOk ans := fun h => hw3 h.2.2
        have hmem_all : ∀ a, t.getMem a = s.getMem a := fun a => (hmf a).trans (hmem3 a)
        refine ⟨26, 35, t, by decide, by decide,
          Steps.of_eq (((hst0.trans hst1).trans hst2).trans hstF) rfl rfl,
          htpc.trans (congrArg (· &&& ~~~1#64) (hregs3 .x1 (by decide))),
          by simp [htx10, hno],
          fun hok => absurd hok hno,
          fun _ => hmem_all,
          hregs3.trans hrf (by decide) (by decide),
          fun a _ => hmem_all a⟩
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 35) := by
        simp only [s2, SymState.toState_pc, bchSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
          hs1_x5, hs1_m2, hult1, hw2, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0x54#64
      obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish hcode hsubFail hretFail_code s2 hs2_pc
      have hno : ¬ hmsgGateOk ans := fun h => hw2 h.2.1
      have hmem_all : ∀ a, t.getMem a = s.getMem a := fun a => (hmf a).trans (hmem2 a)
      refine ⟨24, 33, t, by decide, by decide,
        Steps.of_eq ((hst0.trans hst1).trans hstF) rfl rfl,
        htpc.trans (congrArg (· &&& ~~~1#64) (hregs2 .x1 (by decide))),
        by simp [htx10, hno],
        fun hok => absurd hok hno,
        fun _ => hmem_all,
        hregs2.trans hrf (by decide) (by decide),
        fun a _ => hmem_all a⟩
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 35) := by
      simp only [s1, SymState.toState_pc, bchSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
        hm0', hm1', hult0, hx, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc0 base 0x8c#64
    obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := bch_fail_finish hcode hsubFail hretFail_code s1 hs1_pc
    have hno : ¬ hmsgGateOk ans := fun h => hx h.1
    have hmem_all : ∀ a, t.getMem a = s.getMem a := fun a => (hmf a).trans (hmem1 a)
    refine ⟨16, 19, t, by decide, by decide,
      Steps.of_eq (hst0.trans hstF) rfl rfl,
      htpc.trans (congrArg (· &&& ~~~1#64) (hregs1 .x1 (by decide))),
      by simp [htx10, hno],
      fun hok => absurd hok hno,
      fun _ => hmem_all,
      hregs1.trans hrf (by decide) (by decide),
      fun a _ => hmem_all a⟩

/-! ============================================================================
    SECTION 4: `bgs_extract_ranks` and the D180 gamma-table lookup
    ============================================================================ -/

/-- Exact set of registers clobbered by `bgs_extract_ranks`. -/
def bgsExtractRanksClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31]

/-- Memory range written by `bgs_extract_ranks`: `ADDR_RANKS[0..16)` (`[0x1330, 0x1340)`). -/
def bgsExtractRanksMem : List (Nat × Nat) := [(0x1330, 0x1340)]

/-- Parameterized `bgs_extract_ranks` code (`41` words, verify layout). -/
def bgsExtractRanksCodeFor (call : BitVec 32) : List (BitVec 32) :=
  (bgsExtractRanksVerifyCode.take 30) ++ [call] ++ (bgsExtractRanksVerifyCode.drop 31)

def bgsExtractRanksCode : List (BitVec 32) := bgsExtractRanksCodeFor 0x5e4012ef#32

theorem bgsExtractRanksVerifyCode_eq :
    bgsExtractRanksVerifyCode = bgsExtractRanksCodeFor 0x615002ef#32 := by decide

theorem bgsExtractRanksSignCode_def :
    bgsExtractRanksSignCode =
      bgsExtractRanksCode.take 26 ++
        [0x00000393#32, 0x00000e13#32, 0x00100f13#32, 0x000f8463#32] ++
        bgsExtractRanksCode.drop 30 := by decide


private def berBlkL0A   : List (BitVec 32) := (bgsExtractRanksCode.drop 6).take 3
private def berBlkL0B   : List (BitVec 32) := (bgsExtractRanksCode.drop 10).take 3

shrincs_block berSymL0A   := symRun {} berBlkL0A 0x1000#64 6
shrincs_block berSymL0B   := symRun {} berBlkL0B 0x1000#64 6

private theorem berIndepL0A   : allPcIndep berBlkL0A = true := rfl
private theorem berIndepL0B   : allPcIndep berBlkL0B = true := rfl

private theorem berPresL0A   : regFilePreserved [.x11, .x31] berSymL0A.res.st.regs = true := rfl
private theorem berPresL0B   : regFilePreserved [.x7, .x29] berSymL0B.res.st.regs = true := rfl

private theorem berMemNilL0A   : berSymL0A.res.st.mem = [] := rfl
private theorem berMemNilL0B   : berSymL0B.res.st.mem = [] := rfl

private theorem decode_sh_x11_x31_0 : decodeInstruction 0x01f59023#32 = some (.base (.SH .x11 .x31 0#12)) := rfl

private theorem setHalfword_ranks_mem (s : MachineState) {idx : Nat} (hidx : idx < 8) (h : BitVec 16) :
    MemEqOutside bgsExtractRanksMem s (s.setHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) h) := by
  apply setHalfword_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1330, 0x1340) (by simp [bgsExtractRanksMem])
  rw [heq, alignToDword_toNat, show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem bgs_n4_word : (820473236361216#64 : Word) = BitVec.ofNat 64 BGS_N4 := by decide
private theorem bgs_np_word : (5352#64 : Word) = BitVec.ofNat 64 BGS_NP := by decide

/-- Generic 4-iteration base-`BGS_NP` rank extraction loop (used identically for loops 0 and 1). -/
private theorem ber_radix_loop {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (loopOff : Nat) (hloop : loopOff < 100) (hsh_code : code[loopOff + 3]? = some 0x01f59023#32)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * loopOff)) berBlkL0A)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * (loopOff + 4))) berBlkL0B)
    (idxBase v : Nat) (hv64 : v < 2 ^ 64) (hidxBase : idxBase + 4 ≤ 8) :
    ∀ (rem k : Nat) (s : MachineState),
      k + rem = 4 → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * loopOff) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 BGS_NP →
      s.getReg .x29 = BitVec.ofNat 64 (idxBase + k) →
      s.getReg .x30 = BitVec.ofNat 64 (idxBase + 4) →
      ∃ t : MachineState,
        Steps image s (7 * rem) (13 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (loopOff + 7)) ∧
        t.getReg .x29 = BitVec.ofNat 64 (idxBase + 4) ∧
        (∀ j < rem,
          (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k + j)))).toNat =
            (v / BGS_NP ^ (k + j)) % BGS_NP) ∧
        (∀ idx < idxBase + k,
          t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) =
            s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx))) ∧
        RegsPreserved [.x7, .x11, .x29, .x31] s t ∧
        MemEqOutside bgsExtractRanksMem s t := by
  intro rem
  induction rem with
  | zero => intro k s _ hpos; omega
  | succ rem ih =>
    intro k s hkr _ hpc hx6 hx7 hx10 hx29 hx30
    have hvk64 : v / BGS_NP ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv64
    -- 1. berBlkL0A (3 steps, 6 cyc): x31 = (v / NP^k) % NP, x11 = ADDR_RANKS + 2*(idxBase+k)
    have hstA := symRun_reloc berSymL0A berIndepL0A hsubA s hpc trivial
    set s1 := berSymL0A.res.st.toState s
      (berSymL0A.res.pc.eval s + (base + BitVec.ofNat 64 (4 * loopOff) - 0x1000#64))
    have hregs1 : RegsPreserved [.x11, .x31] s s1 := SymState.regsPreserved berPresL0A s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil berMemNilL0A s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * (loopOff + 3)) := by
      simp only [s1, SymState.toState_pc, berSymL0A.res, E.eval, BinOp.eval, CmpOp.eval]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * loopOff)) 0xc#64
      have hadd : BitVec.ofNat 64 (4 * loopOff) + 0xc#64 = BitVec.ofNat 64 (4 * (loopOff + 3)) := by
        rw [show (0xc#64 : Word) = BitVec.ofNat 64 12 by rfl, bv_ofNat_add,
            show 4 * loopOff + 12 = 4 * (loopOff + 3) by omega]
      rwa [hadd] at hrel
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 ((v / BGS_NP ^ k) % BGS_NP) := by
      simp only [s1, SymState.toState_getReg, berSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx7, hx10]
      exact rv64_remu_ofNat _ _ hvk64 bgsNP_pos (by decide)
    have hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k)) := by
      simp only [s1, SymState.toState_getReg, berSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx6, hx29]
      rw [bv_ofNat_shl1_eq (by omega)]
    -- 2. sh x31, 0(x11) (1 step, 1 cyc)
    have hfetch_sh : fetch image s1 = some (.base (.SH .x11 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode (loopOff + 3) 0x01f59023#32 hsh_code s1 hs1_pc, decode_sh_x11_x31_0]
    have hvalid_sh : accessValid (s1.getReg .x11 + signExtend12 0#12) 2 = true := by
      rw [hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_ranks_hw (by omega)
    have hstSh := Steps.of_sh hfetch_sh hvalid_sh
    set s2 := (s1.setHalfword (s1.getReg .x11 + signExtend12 0#12) ((s1.getReg .x31).truncate 16)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x11, .x31] s s2 :=
      hregs1.trans ((setHalfword_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem2_out : MemEqOutside bgsExtractRanksMem s s2 := fun a ha => by
      have h1 := setHalfword_ranks_mem s1 (idx := idxBase + k) (by omega) ((s1.getReg .x31).truncate 16) a ha
      simp only [s2, MachineState.getMem_setPC, hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem1 a)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * (loopOff + 4)) := by
      simp only [s2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add,
          show 4 * (loopOff + 3) + 4 = 4 * (loopOff + 4) by omega]
    have hs2_hw_eq : (s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k)))).toNat =
        (v / BGS_NP ^ k) % BGS_NP := by
      simp only [s2, getHalfword_setPC, hs1_x11, hs1_x31,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_eq, bv_truncate16_ofNat_toNat
        (lt_trans (Nat.mod_lt _ bgsNP_pos) (by decide))]
    have hs2_hw_ne : ∀ idx < 8, idx ≠ idxBase + k →
        s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) =
          s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) := by
      intro idx hidx hne
      simp only [s2, getHalfword_setPC, hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (ranks_addr_ne hidx (by omega) hne)]
      unfold MachineState.getHalfword; rw [hmem1]
    -- 3. berBlkL0B (3 steps, 6 cyc): x7 := x7 / NP, x29 := x29 + 1, blt x29, x30, loop
    have hstB := symRun_reloc berSymL0B berIndepL0B hsubB s2 hs2_pc trivial
    set s3 := berSymL0B.res.st.toState s2
      (berSymL0B.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (loopOff + 4)) - 0x1000#64))
    have hregs3 : RegsPreserved [.x7, .x11, .x29, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved berPresL0B s2 _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil berMemNilL0B s2 _
    have hmem3_out : MemEqOutside bgsExtractRanksMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ k) := (hregs2 .x7 (by decide)).trans hx7
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 BGS_NP := (hregs2 .x10 (by decide)).trans hx10
    have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 (idxBase + k) := (hregs2 .x29 (by decide)).trans hx29
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 (idxBase + 4) := (hregs2 .x30 (by decide)).trans hx30
    have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ (k + 1)) := by
      simp only [s3, SymState.toState_getReg, berSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x7, hs2_x10]
      rw [rv64_divu_ofNat _ _ hvk64 bgsNP_pos (by decide), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 (idxBase + k) + 1#64 = BitVec.ofNat 64 (idxBase + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add, show idxBase + k + 1 = idxBase + (k + 1) by omega]
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (idxBase + (k + 1)) := by
      simp only [s3, SymState.toState_getReg, berSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hk_add]
    have hbr : BitVec.slt (BitVec.ofNat 64 (idxBase + (k + 1))) (BitVec.ofNat 64 (idxBase + 4)) =
        decide (idxBase + (k + 1) < idxBase + 4) := bv_ofNat_slt (by omega) (by omega)
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * (loopOff + 7)) := by
        simp only [s3, SymState.toState_pc, berSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hs2_x30, hk_add, hbr,
          show ¬ (idxBase + (k + 1) < idxBase + 4) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * (loopOff + 4))) 0xc#64
        have hadd : BitVec.ofNat 64 (4 * (loopOff + 4)) + 0xc#64 = BitVec.ofNat 64 (4 * (loopOff + 7)) := by
          rw [show (0xc#64 : Word) = BitVec.ofNat 64 12 by rfl, bv_ofNat_add,
              show 4 * (loopOff + 4) + 12 = 4 * (loopOff + 7) by omega]
        rwa [hadd] at hrel
      refine ⟨s3, Steps.of_eq ((hstA.trans hstSh).trans hstB) rfl rfl, hs3_pc,
        by simpa [show idxBase + (k + 1) = idxBase + 4 by omega] using hs3_x29, ?_, ?_, hregs3, hmem3_out⟩
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0; simp only [Nat.add_zero]
        unfold MachineState.getHalfword; rw [hmem3_eq]; exact hs2_hw_eq
      · intro idx hidx
        unfold MachineState.getHalfword; rw [hmem3_eq]
        exact hs2_hw_ne idx (by omega) (by omega)
    | succ rem' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * loopOff) := by
        simp only [s3, SymState.toState_pc, berSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hs2_x30, hk_add, hbr,
          show idxBase + (k + 1) < idxBase + 4 by omega, decide_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * (loopOff + 4))) 0xfffffffffffffff0#64
        have hback : BitVec.ofNat 64 (4 * (loopOff + 4)) + 0xfffffffffffffff0#64 =
            BitVec.ofNat 64 (4 * loopOff) := by
          rw [show (0xfffffffffffffff0#64 : Word) = -BitVec.ofNat 64 16 by rfl, ← BitVec.sub_eq_add_neg]
          simpa [show 4 * (loopOff + 4) - 16 = 4 * loopOff by omega] using
            bv_ofNat_sub (a := 4 * (loopOff + 4)) (b := 16) (by omega) (by omega)
        simpa [hback] using hrel
      obtain ⟨t, hstTail, htpc, htx29, hthw, htprev, hrtail, hmtail⟩ :=
        ih (k + 1) s3 (by omega) (by omega) hs3_pc ((hregs3 .x6 (by decide)).trans hx6)
          hs3_x7 ((hregs3 .x10 (by decide)).trans hx10) hs3_x29 ((hregs3 .x30 (by decide)).trans hx30)
      refine ⟨t, Steps.of_eq (((hstA.trans hstSh).trans hstB).trans hstTail) (by simp only [berSymL0A.res, berSymL0B.res]; try omega) (by simp only [berSymL0A.res, berSymL0B.res]; try omega),
        htpc, htx29, ?_, ?_, hregs3.trans hrtail (fun _ h => h) (fun _ h => h), hmem3_out.trans hmtail⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [htprev (idxBase + k) (by omega)]
          unfold MachineState.getHalfword; rw [hmem3_eq]; exact hs2_hw_eq
        | succ j' =>
          have h1 := hthw j' (by omega)
          rwa [show idxBase + (k + 1) + j' = idxBase + k + (j' + 1) by omega,
               show k + 1 + j' = k + (j' + 1) by omega] at h1
      · intro idx hidx
        rw [htprev idx (by omega)]
        unfold MachineState.getHalfword; rw [hmem3_eq]
        exact hs2_hw_ne idx (by omega) (by omega)

/-! ### D180 select-table lookup loop `ber_m` (words `45..53`): `RANKS[i] ← d180Sel RANKS[i]`, `i = 7 .. 0` -/

private theorem d180Sel_lt (k : Nat) : d180Sel k < 2 ^ 16 := by
  unfold d180Sel
  have h1 := (d180SelData.getD (2 * k) 0#8).isLt
  have h2 := (d180SelData.getD (2 * k + 1) 0#8).isLt
  omega

private def berBlkM1 : List (BitVec 32) := (bgsExtractRanksCode.drop 22).take 3
private def berBlkM2 : List (BitVec 32) := (bgsExtractRanksCode.drop 26).take 2
private def berBlkM3 : List (BitVec 32) := (bgsExtractRanksCode.drop 32).take 1
shrincs_block berSymM1 := symRun {} berBlkM1 0x1000#64 4
shrincs_block berSymM2 := symRun {} berBlkM2 0x1000#64 4
shrincs_block berSymM3 := symRun {} berBlkM3 0x1000#64 4

private theorem berIndepM1 : allPcIndep berBlkM1 = true := rfl
private theorem berIndepM2 : allPcIndep berBlkM2 = true := rfl
private theorem berIndepM3 : allPcIndep berBlkM3 = true := rfl
private theorem berPresM1 : regFilePreserved [.x11, .x29] berSymM1.res.st.regs = true := rfl
private theorem berPresM2 : regFilePreserved [.x7] berSymM2.res.st.regs = true := rfl
private theorem berPresM3 : regFilePreserved [] berSymM3.res.st.regs = true := rfl
private theorem berMemNilM1 : berSymM1.res.st.mem = [] := rfl
private theorem berMemNilM2 : berSymM2.res.st.mem = [] := rfl
private theorem berMemNilM3 : berSymM3.res.st.mem = [] := rfl

private theorem decode_lhu_x31_x11_0 : decodeInstruction 0x0005df83#32 = some (.base (.LHU .x31 .x11 0#12)) := rfl
private theorem decode_sh_x11_x7_0 : decodeInstruction 0x00759023#32 = some (.base (.SH .x11 .x7 0#12)) := rfl

private theorem jal_x5 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x5 off))) :
    Steps image s 1 1 ((s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  refine Steps.step hf ?_ (Steps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]

private abbrev selectLookupClob : List Reg := [.x5, .x11, .x29] ++ GammaSelect.Clob

def RANK_LOOKUP_MAX : Nat := 15 + gammaMaxGapCycles

def EXTRACT_STEPS : Nat := 65 + 8 * RANK_LOOKUP_MAX

def EXTRACT_CYCLES : Nat := 113 + 8 * RANK_LOOKUP_MAX

def SIGN_RANK_LOOKUP_MAX : Nat := 12 + gammaSignMaxGapCycles

def SIGN_EXTRACT_STEPS : Nat := 65 + 8 * SIGN_RANK_LOOKUP_MAX

def SIGN_EXTRACT_CYCLES : Nat := 113 + 8 * SIGN_RANK_LOOKUP_MAX

private theorem alignedReturn (base : Word) (hal : base.toNat % 4 = 0) :
    (base + 124#64) &&& ~~~1#64 = base + 124#64 := by
  let x := base + 124#64
  have ha : x.toNat % 2 = 0 := by
    change ((base + 124#64).toNat) % 2 = 0
    rw [BitVec.toNat_add]
    change ((base.toNat + 124) % 2 ^ 64) % 2 = 0
    omega
  have hb : x &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 1).trans ha
  change x &&& ~~~1#64 = x
  calc
    x &&& ~~~1#64 = (x &&& ~~~1#64) ||| (x &&& 1#64) := by rw [hb, BitVec.or_zero]
    _ = x := by rw [← BitVec.and_or_distrib_left, BitVec.not_or_self, BitVec.and_allOnes]

private theorem gammaBlockOffset (k : Nat) (hk : k < 5352) :
    (BitVec.ofNat 64 k >>> 6) <<< 2 = BitVec.ofNat 64 (4 * (k / 64)) := by
  have shift : BitVec.ofNat 64 k >>> 6 = BitVec.ofNat 64 (k / 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : k / 64 < 2 ^ 64)]
  rw [shift, bv_ofNat_shl]
  congr 1
  omega

private theorem rankSlotAddress {image : Image} {base : Word}
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) berBlkM1)
    (n : Nat) (s : MachineState) (hn : n < 8)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 22))
    (hx6 : s.getReg .x6 = ADDR_RANKS) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (n + 1)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 25) ∧
      t.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧ RegsPreserved [.x11, .x29] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  -- 1. M1 (3 steps): x29 := n, x11 := ADDR_RANKS + 2n
  have hst1 := symRun_reloc berSymM1 berIndepM1 hsubM1 s hpc trivial
  set s1 := berSymM1.res.st.toState s (berSymM1.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil berMemNilM1 s s1.pc
  have hregs1 : RegsPreserved [.x11, .x29] s s1 := SymState.regsPreserved berPresM1 s s1.pc
  have hdec : BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := bv_ofNat_add_neg1 (by omega)
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 25) := by
    simp only [s1, SymState.toState_pc, berSymM1.res, E.eval]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 22)) 0xc#64
    rwa [show BitVec.ofNat 64 (4 * 22) + 0xc#64 = BitVec.ofNat 64 (4 * 25) by decide] at hrel
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 n := by
    simp only [s1, SymState.toState_getReg, berSymM1.res, RegFile.get, E.eval, BinOp.eval, hx29, hdec]
  have hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    simp only [s1, SymState.toState_getReg, berSymM1.res, RegFile.get, E.eval, BinOp.eval, hx6, hx29, hdec]
    rw [show (1#64 : Word).toNat % 64 = 1 from rfl, bv_ofNat_shl n 1]
    congr 2; omega
  have hs : Steps image s 3 3 s1 := hst1
  exact ⟨s1, hs, hs1_pc, hs1_x11, hs1_x29, hregs1, hmem1⟩

private theorem rankSlotLoad {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (hlhu1_code : code[25]? = some 0x0005df83#32)
    (n k : Nat) (s1 : MachineState) (hn : n < 8) (hk : k < 5352)
    (hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 25))
    (hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n))
    (hw : (s1.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = k) :
    ∃ t, Steps image s1 1 1 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 26) ∧
      t.getReg .x31 = BitVec.ofNat 64 k ∧ RegsPreserved [.x31] s1 t ∧
      (∀ a, t.getMem a = s1.getMem a) := by
  -- 2. lhu x31, 0(x11) (1 step): x31 := k
  have hf_lhu : fetch image s1 = some (.base (.LHU .x31 .x11 0#12)) := by
    rw [CodeAt.fetch_at hcode 25 _ hlhu1_code s1 hs1_pc, decode_lhu_x31_x11_0]
  have haddr1 : s1.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    rw [hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
  have hst2 := Steps.of_lhu hf_lhu (by rw [haddr1]; exact accessValid_ranks_hw (by omega))
  set s2 := (s1.setReg .x31 ((s1.getHalfword (s1.getReg .x11 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := fun _ => rfl
  have hregs2 : RegsPreserved [.x31] s1 s2 := by
    intro r hr
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x31 r _
        (Ne.symm (by simpa using hr))]
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 26) := by
    change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 (k) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr1]
    apply BitVec.eq_of_toNat_eq
    rw [bv_zeroExtend16_toNat, bv_ofNat_toNat_of_lt (by omega)]
    exact hw
  exact ⟨s2, hst2, hs2_pc, hs2_x31, hregs2, hmem2⟩

private theorem rankSlotShift {image : Image} {base : Word}
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) berBlkM2)
    (k : Nat) (s2 : MachineState) (hk : k < 5352)
    (hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 26))
    (hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 k) :
    ∃ t, Steps image s2 2 2 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 28) ∧
      t.getReg .x7 = BitVec.ofNat 64 (4 * (k / 64)) ∧ RegsPreserved [.x7] s2 t ∧
      (∀ a, t.getMem a = s2.getMem a) := by
  -- 3. M2 computes the byte offset of the anchor.
  have hst3 := symRun_reloc berSymM2 berIndepM2 hsubM2 s2 hs2_pc trivial
  set s3 := berSymM2.res.st.toState s2 (berSymM2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil berMemNilM2 s2 s3.pc
  have hshiftRegs : RegsPreserved [.x7] s2 s3 := SymState.regsPreserved berPresM2 s2 s3.pc
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 28) := by
    simp only [s3, SymState.toState_pc, berSymM2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0x8#64
  have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (4 * (k / 64)) := by
    simp only [s3, SymState.toState_getReg, berSymM2.res, RegFile.get, E.eval, BinOp.eval, hs2_x31]
    exact gammaBlockOffset k hk
  have hs : Steps image s2 2 2 s3 := hst3
  exact ⟨s3, hs, hs3_pc, hs3_x7, hshiftRegs, hmem3⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem loadRankIndex {image : Image} {base : Word} {call : BitVec 32}
    (hcode : CodeAt image base (bgsExtractRanksCodeFor call))
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) berBlkM1)
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) berBlkM2)
    (n k : Nat) (s : MachineState) (hn : n < 8) (hk : k < 5352)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 22))
    (hx6 : s.getReg .x6 = ADDR_RANKS) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (n + 1))
    (hw : (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = k) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 28) ∧
      t.getReg .x7 = BitVec.ofNat 64 (4 * (k / 64)) ∧ t.getReg .x31 = BitVec.ofNat 64 k ∧
      t.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧ RegsPreserved selectLookupClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨u, run1, pc1, hu11, hu29, hregs1, hmem1⟩ := rankSlotAddress hsubM1 n s hn hpc hx6 hx29
  have hu : (u.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = k := by
    unfold MachineState.getHalfword at hw ⊢
    rw [hmem1]
    exact hw
  obtain ⟨v, run2, pc2, hv31, hregs2, hmem2⟩ := rankSlotLoad hcode rfl n k u hn hk pc1 hu11 hu
  obtain ⟨t, run3, pc3, ht7, hregs3, hmem3⟩ := rankSlotShift hsubM2 k v hk pc2 hv31
  have hregs12 : RegsPreserved [.x11, .x29, .x31] s v := hregs1.trans hregs2 (by decide) (by decide)
  have ht11 := (hregs3 .x11 (by decide)).trans ((hregs2 .x11 (by decide)).trans hu11)
  have ht29 := (hregs3 .x29 (by decide)).trans ((hregs2 .x29 (by decide)).trans hu29)
  have ht31 := (hregs3 .x31 (by decide)).trans hv31
  exact ⟨t, (run1.trans run2).trans run3, pc3, ht7, ht31, ht11, ht29,
    hregs12.trans hregs3 (by decide) (by decide), fun a => (hmem3 a).trans ((hmem2 a).trans (hmem1 a))⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem callSelect {image : Image} {base gammaBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base (bgsExtractRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 30) + signExtend21 off = GammaSelect.offset gammaBase 2)
    (hgamma : CodeAt image (GammaSelect.offset gammaBase 2) (gammaSelectCode.drop 2))
    (hsubAnchor : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) (gammaSelectCode.take 2))
    (k : Nat) (s3 : MachineState) (hk : k < 5352)
    (hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 28))
    (hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (4 * (k / 64)))
    (hs3_x31 : s3.getReg .x31 = BitVec.ofNat 64 k)
    (hsp : s3.getReg .x2 = SEL_BASE) (hsel : SelTableAt s3) :
    ∃ (s4 : MachineState) (cost : Nat), Steps image s3 (3 + cost) (3 + cost) s4 ∧
      cost ≤ 4 + gammaMaxGapCycles ∧ s4.pc = base + BitVec.ofNat 64 (4 * 31) ∧
      s4.getReg .x7 = BitVec.ofNat 64 (d180Sel k) ∧ s4.getReg .x11 = s3.getReg .x11 ∧
      s4.getReg .x29 = s3.getReg .x29 ∧ RegsPreserved selectLookupClob s3 s4 ∧
      (∀ a, s4.getMem a = s3.getMem a) := by
  have hcall_code : (bgsExtractRanksCodeFor call)[30]? = some call := rfl
  obtain ⟨sa, hstA, hpcA', hblockA, hposA, hregsA, hmemA⟩ :=
    GammaSelect.prepareAnchor hsubAnchor k hk hs3_pc hs3_x7 hsp hsel
  have hpcA : sa.pc = base + BitVec.ofNat 64 (4 * 30) := by
    rw [hpcA']
    exact GammaSelect.offset_add base 28 2
  have hf_call : fetch image sa = some (.base (.JAL .x5 off)) := by
    rw [CodeAt.fetch_at hcode 30 _ hcall_code sa hpcA, hcall]
  have hstJ := jal_x5 hf_call
  set sj := (sa.setReg .x5 (sa.pc + 4#64)).setPC (sa.pc + signExtend21 off)
  have hpcJ : sj.pc = GammaSelect.offset gammaBase 2 := by
    change sa.pc + signExtend21 off = _
    rw [hpcA, hdest]
  have hregsJ' : RegsPreserved selectLookupClob sa sj :=
    (setReg_regsPreserved (clob := selectLookupClob) (by decide) sa _).trans
      (setPC_regsPreserved [] _ _) (fun _ x => x) (by simp)
  have hregsJ : RegsPreserved selectLookupClob s3 sj :=
    hregsA.trans hregsJ' (by decide) (fun _ x => x)
  have hmemJ : ∀ a, sj.getMem a = s3.getMem a := hmemA
  have hselJ := hsel.of_getMem_eq fun a _ => hmemJ a
  obtain ⟨s4, cost, hst4, hcost4, hpc4, hrank4, hregs4', hmem4'⟩ :=
    GammaSelect.selectRun hgamma k hk hpcJ
      ((show sj.getReg .x7 = sa.getReg .x7 from rfl).trans hblockA)
      ((show sj.getReg .x28 = sa.getReg .x28 from rfl).trans hposA)
      ((show sj.getReg .x31 = sa.getReg .x31 from rfl).trans ((hregsA .x31 (by decide)).trans hs3_x31))
      ((hregsJ .x2 (by decide)).trans hsp) hselJ
  have hregs4 : RegsPreserved selectLookupClob s3 s4 :=
    hregsJ.trans hregs4' (fun _ x => x) (by decide)
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := fun a => (hmem4' a).trans (hmemJ a)
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 31) := by
    rw [hpc4]
    have hlink : sj.getReg .x5 = sa.pc + 4#64 := rfl
    rw [hlink, hpcA, BitVec.add_assoc]
    exact alignedReturn base hcode.2.1
  have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (d180Sel k) := by
    apply BitVec.eq_of_toNat_eq
    rw [hrank4, bv_ofNat_toNat_of_lt (lt_trans (d180Sel_lt _) (by decide))]
  have hs : Steps image s3 (3 + cost) (3 + cost) s4 := (hstA.trans hstJ).trans hst4
  have hi : s4.getReg .x11 = s3.getReg .x11 :=
    (hregs4' .x11 (by decide)).trans
      ((show sj.getReg .x11 = sa.getReg .x11 from rfl).trans (hregsA .x11 (by decide)))
  have hn : s4.getReg .x29 = s3.getReg .x29 :=
    (hregs4' .x29 (by decide)).trans
      ((show sj.getReg .x29 = sa.getReg .x29 from rfl).trans (hregsA .x29 (by decide)))
  exact ⟨s4, cost, hs, hcost4, hs4_pc, hs4_x7, hi, hn, hregs4, hmem4⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem storeSelectedRank {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (hsh_code : code[31]? = some 0x00759023#32)
    (hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) berBlkM3)
    (n k : Nat) (s4 : MachineState) (hn : n < 8)
    (hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 31))
    (hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (d180Sel k))
    (hs4_x11 : s4.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n))
    (hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 n) :
    ∃ t, Steps image s4 2 2 t ∧
      t.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 33) else base + BitVec.ofNat 64 (4 * 22)) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat) ∧
      RegsPreserved [] s4 t ∧ MemEqOutside bgsExtractRanksMem s4 t := by
  -- 5. Store the selected rank in its original slot.
  have hf_sh : fetch image s4 = some (.base (.SH .x11 .x7 0#12)) := by
    rw [CodeAt.fetch_at hcode 31 _ hsh_code s4 hs4_pc, decode_sh_x11_x7_0]
  have haddr4 : s4.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    rw [hs4_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
  have hst5 := Steps.of_sh hf_sh (by rw [haddr4]; exact accessValid_ranks_hw (by omega))
  set s5 := (s4.setHalfword (s4.getReg .x11 + signExtend12 0#12) ((s4.getReg .x7).truncate 16)).setPC
    (s4.pc + 4#64)
  have hregs5 : RegsPreserved [] s4 s5 :=
    (setHalfword_regsPreserved [] s4 (s4.getReg .x11 + signExtend12 0#12)
      ((s4.getReg .x7).truncate 16)).trans (setPC_regsPreserved [] _ _) (by simp) (by simp)
  have hmem5 : MemEqOutside bgsExtractRanksMem s4 s5 := fun a ha => by
    simp only [s5, MachineState.getMem_setPC, haddr4]
    exact setHalfword_ranks_mem s4 (idx := n) hn ((s4.getReg .x7).truncate 16) a ha
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 32) := by
    change s4.pc + 4#64 = _; rw [hs4_pc, BitVec.add_assoc]; rfl
  have hs5_hw : ∀ i < 8, (s5.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
      if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
    intro i hi
    simp only [s5, getHalfword_setPC, haddr4]
    by_cases hin : i = n
    · subst hin
      rw [if_pos rfl, getHalfword_setHalfword_eq, hs4_x7, bv_truncate16_ofNat_toNat (d180Sel_lt _)]
    · rw [if_neg hin, getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (ranks_addr_ne hi (by omega) hin)]
  have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 n := by
    have := (setHalfword_regsPreserved [] s4 (s4.getReg .x11 + signExtend12 0#12)
      ((s4.getReg .x7).truncate 16)) .x29 (by simp)
    simp only [s5, MachineState.getReg_setPC]; rw [this, hs4_x29]
  -- 6. M3 (1 step): bnez x29, ber_m
  have hst6 : Steps image s5 1 1 _ := symRun_reloc berSymM3 berIndepM3 hsubM3 s5 hs5_pc trivial
  set s6 := berSymM3.res.st.toState s5 (berSymM3.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 32) - 0x1000#64))
  have hmem6_eq : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil berMemNilM3 s5 _
  have hbranchRegs : RegsPreserved [] s5 s6 := SymState.regsPreserved berPresM3 s5 _
  have hregs6 : RegsPreserved [] s4 s6 :=
    hregs5.trans hbranchRegs (fun _ h => h) (by simp)
  have hmem6 : MemEqOutside bgsExtractRanksMem s4 s6 := fun a ha => (hmem6_eq a).trans (hmem5 a ha)
  have hs6_hw : ∀ i < 8, (s6.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
      if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
    intro i hi; unfold MachineState.getHalfword; rw [hmem6_eq]; exact hs5_hw i hi
  have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 n :=
    (hbranchRegs .x29 (by simp)).trans hs5_x29
  have hpc6 : s6.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 33) else base + BitVec.ofNat 64 (4 * 22)) := by
    by_cases hz : n = 0
    · have hzero : (BitVec.ofNat 64 n != 0#64) = false := by rw [hz] <;> decide
      simp only [s6, SymState.toState_pc, berSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29, hzero, hz, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 32)) 0x4#64
    · have hne0 : (BitVec.ofNat 64 n != 0#64) = true := by
        rw [bne_iff_ne]; intro h
        have hh := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at hh
        exact hz hh
      simp only [s6, SymState.toState_pc, berSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29, hz, hne0, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 32)) 0xffffffffffffffd8#64
  have hstep6 : Steps image s5 1 1 s6 := hst6
  have hrun : Steps image s4 2 2 s6 := hst5.trans hstep6
  exact ⟨s6, hrun, hpc6, hs6_x29, hs6_hw, hregs6, hmem6⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem ber_m_one {image : Image} {base gammaBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base (bgsExtractRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 30) + signExtend21 off = GammaSelect.offset gammaBase 2)
    (hgamma : CodeAt image (GammaSelect.offset gammaBase 2) (gammaSelectCode.drop 2))
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) berBlkM1)
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) berBlkM2)
    (hsubAnchor : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) (gammaSelectCode.take 2))
    (hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) berBlkM3)
    (rk : Nat → Nat) (hrk : ∀ i < 8, rk i < BGS_NP)
    (n : Nat) (s : MachineState) (hn : n < 8)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 22))
    (hx6 : s.getReg .x6 = ADDR_RANKS) (hsp : s.getReg .x2 = SEL_BASE)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (n + 1))
    (hlo : ∀ i < n + 1, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i)
    (hsel : SelTableAt s) :
    ∃ (t : MachineState) (cost : Nat),
      Steps image s cost cost t ∧ cost ≤ RANK_LOOKUP_MAX ∧
      t.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 33) else base + BitVec.ofNat 64 (4 * 22)) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel (rk n) else (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat) ∧
      RegsPreserved selectLookupClob s t ∧ MemEqOutside bgsExtractRanksMem s t := by
  have hk : rk n < 5352 := hrk n hn
  obtain ⟨u, hstart, hpcu, hu7, hu31, hu11, hu29, hureg, humem⟩ :=
    loadRankIndex hcode hsubM1 hsubM2 n (rk n) s hn hk hpc hx6 hx29 (hlo n (by omega))
  obtain ⟨v, cost, hmiddle, hcost, hpcv, hv7, hv11, hv29, hvreg, hvmem⟩ :=
    callSelect hcode hcall hdest hgamma hsubAnchor (rk n) u hk hpcu hu7 hu31
      ((hureg .x2 (by decide)).trans hsp) (hsel.of_getMem_eq fun a _ => humem a)
  obtain ⟨t, hfinish, hpc', hcnt, hslots, htreg, htmem⟩ :=
    storeSelectedRank hcode rfl hsubM3 n (rk n) v hn hpcv hv7 (hv11.trans hu11) (hv29.trans hu29)
  have hm : ∀ a, v.getMem a = s.getMem a := fun a => (hvmem a).trans (humem a)
  have hr : RegsPreserved selectLookupClob s t :=
    (hureg.trans hvreg (fun _ h => h) (fun _ h => h)).trans htreg (fun _ h => h) (by simp)
  refine ⟨t, 6 + (3 + cost) + 2, (hstart.trans hmiddle).trans hfinish,
    by unfold RANK_LOOKUP_MAX; omega, hpc', hcnt, ?_, hr, fun a ha => (htmem a ha).trans (hm a)⟩
  intro i hi
  rw [hslots i hi]
  unfold MachineState.getHalfword
  rw [hm]

private def RankIteration (image : Image) (base stack : Word) (Table : MachineState → Prop) (lookupMax : Nat)
    (rk : Nat → Nat) : Prop :=
  ∀ (n : Nat) (s : MachineState), n < 8 →
    s.pc = base + BitVec.ofNat 64 (4 * 22) →
    s.getReg .x6 = ADDR_RANKS → s.getReg .x2 = stack →
    s.getReg .x29 = BitVec.ofNat 64 (n + 1) →
    (∀ i < n + 1, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i) →
    Table s →
    ∃ (t : MachineState) (cost : Nat),
      Steps image s cost cost t ∧ cost ≤ lookupMax ∧
      t.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 33) else base + BitVec.ofNat 64 (4 * 22)) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel (rk n) else (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat) ∧
      RegsPreserved selectLookupClob s t ∧ MemEqOutside bgsExtractRanksMem s t

private def RankLoop (image : Image) (base stack : Word) (Table : MachineState → Prop) (lookupMax : Nat)
    (rk : Nat → Nat) : Prop :=
    ∀ (n : Nat) (s : MachineState), 1 ≤ n → n ≤ 8 →
      s.pc = base + BitVec.ofNat 64 (4 * 22) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x2 = stack →
      s.getReg .x29 = BitVec.ofNat 64 n →
      (∀ i < n, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i) →
      (∀ i, n ≤ i → i < 8 → (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) →
      Table s →
      ∃ (t : MachineState) (cost : Nat),
        Steps image s cost cost t ∧ cost ≤ n * lookupMax ∧
        t.pc = base + BitVec.ofNat 64 (4 * 33) ∧
        (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) ∧
        RegsPreserved selectLookupClob s t ∧
        MemEqOutside bgsExtractRanksMem s t

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem ber_m_loop {image : Image} {base stack : Word} {Table : MachineState → Prop}
    {lookupMax : Nat} {rk : Nat → Nat}
    (one : RankIteration image base stack Table lookupMax rk)
    (tableFrame : ∀ {s t}, Table s → MemEqOutside bgsExtractRanksMem s t → Table t) :
    RankLoop image base stack Table lookupMax rk := by
  intro n
  induction n with
  | zero => intro s h1 _; omega
  | succ n ih =>
    intro s _ hn8 hpc hx6 hsp hx29 hlo hhi hsel
    obtain ⟨u, cost, hs, hc, hpcu, hcnt, hslots, hregs, hmem⟩ :=
      one n s (by omega) hpc hx6 hsp hx29 hlo hsel
    by_cases hz : n = 0
    · subst n
      refine ⟨u, cost, hs, by simpa only [Nat.zero_add, Nat.one_mul] using hc,
        by simpa using hpcu, ?_, hregs, hmem⟩
      intro i hi
      rw [hslots i hi]
      split_ifs with h
      · subst i; rfl
      · exact hhi i (by omega) hi
    · obtain ⟨t, tail, hst, htail, htpc, htw, hregs', hmem'⟩ :=
        ih u (by omega) (by omega) (by simpa only [hz, if_false] using hpcu)
          ((hregs .x6 (by decide)).trans hx6) ((hregs .x2 (by decide)).trans hsp) hcnt
          (fun i hi => by rw [hslots i (by omega), if_neg (by omega)]; exact hlo i (by omega))
          (fun i hi1 hi2 => by
            rw [hslots i hi2]
            split_ifs with hin
            · subst hin; rfl
            · exact hhi i (by omega) hi2)
          (tableFrame hsel hmem)
      exact ⟨t, cost + tail, hs.trans hst, by rw [Nat.succ_mul]; omega, htpc, htw,
        hregs.trans hregs' (fun _ h => h) (fun _ h => h), hmem.trans hmem'⟩


private theorem selFrame {s t : MachineState} (tab : SelTableAt s)
    (mem : MemEqOutside bgsExtractRanksMem s t) : SelTableAt t :=
  tab.of_memEqOutside mem (by
    intro rng hrng
    simp only [bgsExtractRanksMem, List.mem_singleton] at hrng
    subst rng
    decide)

private theorem signSelFrame {s t : MachineState} (tab : SignTableAt s)
    (mem : MemEqOutside bgsExtractRanksMem s t) : SignTableAt t :=
  tab.of_memEqOutside mem (by
    intro rng hrng
    simp only [bgsExtractRanksMem, List.mem_singleton] at hrng
    subst rng
    decide)

private def berBlkSignInit : List (BitVec 32) := (bgsExtractRanksSignCode.drop 26).take 4
shrincs_block berSymSignInit := symRun {} berBlkSignInit 0x1000#64 5

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem callSignSelect {image : Image} {base gammaBase : Word}
    (hcode : CodeAt image base bgsExtractRanksSignCode)
    (hdest : base + BitVec.ofNat 64 (4 * 30) + signExtend21 0x15e4#21 = GammaSelect.offset gammaBase 5)
    (hgamma : CodeAt image (GammaSelect.offset gammaBase 5) (gammaLoopCode 0x00064603#32))
    (hinit : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) berBlkSignInit)
    (k : Nat) (s : MachineState) (hk : k < 5352) (pc : s.pc = base + BitVec.ofNat 64 (4 * 26))
    (idx : s.getReg .x31 = BitVec.ofNat 64 k)
    (sp : s.getReg .x2 = SIGN_SEL_BASE) (tab : SignTableAt s) :
    ∃ t cost, Steps image s cost cost t ∧ cost ≤ 6 + gammaSignMaxGapCycles ∧
      t.pc = base + BitVec.ofNat 64 (4 * 31) ∧ t.getReg .x7 = BitVec.ofNat 64 (d180Sel k) ∧
      RegsPreserved (.x5 :: GammaSelect.Clob) s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have init := symRun_reloc berSymSignInit rfl hinit s pc trivial
  set u := berSymSignInit.res.st.toState s
    (berSymSignInit.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have iu : Steps image s 4 4 u := init
  have ur : RegsPreserved [.x7, .x28, .x30] s u := SymState.regsPreserved (st := berSymSignInit.res.st) rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil (st := berSymSignInit.res.st) rfl s _
  have urank : u.getReg .x7 = 0#64 := rfl
  have upos : u.getReg .x28 = 0#64 := rfl
  have upc : u.pc = (if k = 0 then base + BitVec.ofNat 64 (4 * 31) else base + BitVec.ofNat 64 (4 * 30)) := by
    simp only [u, SymState.toState_pc, berSymSignInit.res, E.eval, BinOp.eval, CmpOp.eval, idx]
    by_cases hz : k = 0
    · subst k
      simp only [show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 20#64
    · have hword : BitVec.ofNat 64 k ≠ 0#64 := by
        intro h
        apply hz
        have hn := congrArg BitVec.toNat h
        rwa [bv_ofNat_toNat_of_lt (by omega)] at hn
      simp only [hz, beq_eq_false_iff_ne.mpr hword, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 16#64
  have ur' : RegsPreserved (.x5 :: GammaSelect.Clob) s u := ur.mono (by decide)
  by_cases hz : k = 0
  · have rankZero : d180Sel 0 = 0 := by
      obtain ⟨out, walk, rankOut, _⟩ := gammaSignLookup_spec 0 (by decide)
      rw [gammaWalk, Option.some.injEq] at walk
      subst out
      exact rankOut.symm
    subst k
    exact ⟨u, 4, iu, by omega, by simpa using upc, by rw [rankZero]; exact urank, ur', um⟩
  have ucall : u.pc = base + BitVec.ofNat 64 (4 * 30) := by simpa only [hz, if_false] using upc
  have hf : fetch image u = some (.base (.JAL .x5 0x15e4#21)) :=
    (CodeAt.fetch_at hcode 30 0x5e4012ef#32 rfl u ucall).trans rfl
  have stepJ := jal_x5 hf
  set j := (u.setReg .x5 (u.pc + 4#64)).setPC (u.pc + signExtend21 0x15e4#21)
  have jr : RegsPreserved [.x5] u j :=
    (setReg_regsPreserved (clob := [.x5]) (by decide) u _).trans
      (setPC_regsPreserved [] _ _) (fun _ x => x) (by simp)
  have jp : j.pc = GammaSelect.offset gammaBase 5 := by
    change u.pc + signExtend21 0x15e4#21 = _
    rw [ucall, hdest]
  obtain ⟨t, cost, step, costBound, tpc, trank, tr, tm⟩ :=
    GammaSelect.signSelectRun hgamma k hk hz jp
      ((jr .x7 (by decide : Reg.x7 ∉ [.x5])).trans urank)
      ((show j.getReg .x28 = u.getReg .x28 from rfl).trans upos)
      ((show j.getReg .x31 = u.getReg .x31 from rfl).trans ((ur .x31 (by decide)).trans idx))
      ((jr .x2 (by decide)).trans ((ur .x2 (by decide)).trans sp))
      (tab.of_getMem_eq fun a _ => um a)
  refine ⟨t, 5 + cost, (iu.trans stepJ).trans step, by omega, ?_, ?_,
    (ur'.trans jr (fun _ x => x) (by decide)).trans tr (fun _ x => x) (by decide),
    fun a => (tm a).trans (um a)⟩
  · rw [tpc]
    have link : j.getReg .x5 = u.pc + 4#64 := rfl
    rw [link, ucall, BitVec.add_assoc]
    exact alignedReturn base hcode.2.1
  · apply BitVec.eq_of_toNat_eq
    rw [trank, bv_ofNat_toNat_of_lt (lt_trans (d180Sel_lt _) (by decide))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem ber_m_sign_one {image : Image} {base gammaBase : Word}
    (hcode : CodeAt image base bgsExtractRanksSignCode)
    (hdest : base + BitVec.ofNat 64 (4 * 30) + signExtend21 0x15e4#21 = GammaSelect.offset gammaBase 5)
    (hgamma : CodeAt image (GammaSelect.offset gammaBase 5) (gammaLoopCode 0x00064603#32))
    (rk : Nat → Nat) (hrk : ∀ i < 8, rk i < BGS_NP) :
    RankIteration image base SIGN_SEL_BASE SignTableAt SIGN_RANK_LOOKUP_MAX rk := by
  intro n s hn hpc hx6 hsp hx29 hlo hsel
  have hk : rk n < 5352 := hrk n hn
  obtain ⟨u, run1, upc, u11, u29, ur, um⟩ :=
    rankSlotAddress (CodeAt.sub hcode 22 3 (by decide)) n s hn hpc hx6 hx29
  have hw : (u.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = rk n := by
    unfold MachineState.getHalfword
    rw [um]
    exact hlo n (by omega)
  obtain ⟨v, run2, vpc, v31, vr, vm⟩ := rankSlotLoad hcode rfl n (rk n) u hn hk upc u11 hw
  have vr' : RegsPreserved selectLookupClob s v := ur.trans vr (by decide) (by decide)
  have vm' : ∀ a, v.getMem a = s.getMem a := fun a => (vm a).trans (um a)
  obtain ⟨w, cost, run3, lookupBound, wpc, w7, wr, wm⟩ :=
    callSignSelect hcode hdest hgamma (CodeAt.sub hcode 26 4 (by decide)) (rk n) v hk vpc v31
      ((vr' .x2 (by decide)).trans hsp) (hsel.of_getMem_eq fun a _ => vm' a)
  obtain ⟨t, run4, tpc, count, slots, tr, tm⟩ :=
    storeSelectedRank hcode rfl (CodeAt.sub hcode 32 1 (by decide)) n (rk n) w hn wpc w7
      ((wr .x11 (by decide)).trans ((vr .x11 (by decide)).trans u11))
      ((wr .x29 (by decide)).trans ((vr .x29 (by decide)).trans u29))
  have mem : ∀ a, w.getMem a = s.getMem a := fun a => (wm a).trans (vm' a)
  refine ⟨t, 4 + cost + 2, ((run1.trans run2).trans run3).trans run4,
    by unfold SIGN_RANK_LOOKUP_MAX; omega, tpc, count, ?_,
    (vr'.trans wr (fun _ x => x) (by decide)).trans tr (fun _ x => x) (by simp),
    fun a ha => (tm a ha).trans (mem a)⟩
  intro i hi
  rw [slots i hi]
  unfold MachineState.getHalfword
  rw [mem]

/-- `rk` view of the `8` extracted rank indices (`0` past index `7`). -/
def extractRankNat (ans : BitVec 256) (i : Nat) : Nat :=
  if h : i < BGS_R then (extractRank ans ⟨i, h⟩).val else 0

private theorem extract_digit_mod (v j : Nat) (hj : j < 4) :
    (v % BGS_N4 / BGS_NP ^ j) % BGS_NP = (v / BGS_NP ^ j) % BGS_NP := by
  have poweq : BGS_N4 = BGS_NP ^ j * BGS_NP ^ (4 - j) := by
    rw [← Nat.pow_add, show j + (4 - j) = 4 by omega]
    rfl
  rw [poweq, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))

private def compactExtractPrefix := bgsExtractRanksCode.take 22
private def compactExtractInit := compactExtractPrefix.take 6
private def compactExtractMiddle := (compactExtractPrefix.drop 13).take 2

shrincs_block compactExtractInitRun := symRun {} compactExtractInit 0x1000#64 7
shrincs_block compactExtractMiddleRun := symRun {} compactExtractMiddle 0x1000#64 3

private theorem compactExtractRadix_spec {image : Image} {base : Word}
    (hcode : CodeAt image base compactExtractPrefix)
    (ans : BitVec 256) (s : MachineState) (pc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans) :
    ∃ t, Steps image s 64 112 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 22) ∧
      t.getReg .x6 = ADDR_RANKS ∧ t.getReg .x29 = BitVec.ofNat 64 8 ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = extractRankNat ans i) ∧
      RegsPreserved bgsExtractRanksClob s t ∧ MemEqOutside bgsExtractRanksMem s t := by
  have hsI : CodeAt image base compactExtractInit := by
    simpa [compactExtractInit] using CodeAt.sub hcode 0 6 (by decide)
  have hsM : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) compactExtractMiddle :=
    CodeAt.sub hcode 13 2 (by decide)
  have hm2' : s.getMem 0x1250#64 = hMsgW2 ans := hm2
  have hm3' : s.getMem 0x1258#64 = hMsgW3 ans := hm3
  have runI := symRun_reloc compactExtractInitRun rfl hsI s pc trivial
  set s1 := compactExtractInitRun.res.st.toState s (compactExtractInitRun.res.pc.eval s + (base - 0x1000#64))
  have p1 : s1.pc = base + BitVec.ofNat 64 (4 * 6) := bv_reloc_pc0 base 24#64
  have r1 : RegsPreserved [.x5, .x6, .x7, .x10, .x29, .x30] s s1 :=
    SymState.regsPreserved (st := compactExtractInitRun.res.st) rfl s _
  have m1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil (st := compactExtractInitRun.res.st) rfl s _
  have val1 : s1.getReg .x7 = BitVec.ofNat 64 ((hMsgW2 ans).toNat / BGS_NP ^ 0) := by
    simp [s1, compactExtractInitRun.res, RegFile.get, E.eval, Addr.eval, hm2']
  have addr1 : s1.getReg .x6 = ADDR_RANKS := rfl
  obtain ⟨s2, run2, p2, n2, slots2, _, r2, m2⟩ :=
    ber_radix_loop hcode 6 (by decide) rfl
      (CodeAt.sub hcode 6 3 (by decide)) (CodeAt.sub hcode 10 3 (by decide))
      0 (hMsgW2 ans).toNat (hMsgW2 ans).isLt (by decide) 4 0 s1 rfl (by decide)
      p1 addr1 val1 rfl rfl rfl
  have addr2 : s2.getReg .x5 = 0x1000#64 := (r2 .x5 (by decide)).trans rfl
  have hm32 : s2.getMem 0x1258#64 = hMsgW3 ans := by
    rw [m2 _ (by
      intro rng hr
      simp only [bgsExtractRanksMem, List.mem_singleton] at hr
      subst rng
      left
      decide), m1, hm3']
  have oblM : compactExtractMiddleRun.res.obligs s2 := by
    simp only [Result.obligs, compactExtractMiddleRun.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, addr2]
    decide
  have runM := symRun_reloc compactExtractMiddleRun rfl hsM s2 p2 oblM
  set s3 := compactExtractMiddleRun.res.st.toState s2
    (compactExtractMiddleRun.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
  have p3 : s3.pc = base + BitVec.ofNat 64 (4 * 15) := bv_reloc_pc base (BitVec.ofNat 64 (4 * 13)) 8#64
  have r3 : RegsPreserved [.x7, .x30] s2 s3 := SymState.regsPreserved (st := compactExtractMiddleRun.res.st) rfl s2 _
  have m3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil (st := compactExtractMiddleRun.res.st) rfl s2 _
  have val3 : s3.getReg .x7 = BitVec.ofNat 64 ((hMsgW3 ans).toNat / BGS_NP ^ 0) := by
    simp only [s3, SymState.toState_getReg, compactExtractMiddleRun.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      addr2, show 0x1000#64 + 600#64 = 0x1258#64 by decide, hm32, pow_zero, Nat.div_one]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have addr3 : s3.getReg .x6 = ADDR_RANKS := (r3 .x6 (by decide)).trans ((r2 .x6 (by decide)).trans addr1)
  obtain ⟨t, run4, p4, n4, slots4, prev4, r4, m4⟩ :=
    ber_radix_loop hcode 15 (by decide) rfl
      (CodeAt.sub hcode 15 3 (by decide)) (CodeAt.sub hcode 19 3 (by decide))
      4 (hMsgW3 ans).toNat (hMsgW3 ans).isLt (by decide) 4 0 s3 rfl (by decide)
      p3 addr3 val3 ((r3 .x10 (by decide)).trans ((r2 .x10 (by decide)).trans rfl))
      ((r3 .x29 (by decide)).trans n2) rfl
  have regs1 : RegsPreserved bgsExtractRanksClob s s1 := r1.mono (by decide)
  have regs : RegsPreserved bgsExtractRanksClob s t :=
    ((regs1.trans r2 (fun _ x => x) (by decide)).trans r3 (fun _ x => x) (by decide)).trans
      r4 (fun _ x => x) (by decide)
  refine ⟨t, Steps.of_eq (((runI.trans run2).trans runM).trans run4) rfl rfl,
    p4, (r4 .x6 (by decide)).trans addr3, n4, ?_, regs,
    fun a ha => (m4 a ha).trans ((m3 a).trans ((m2 a ha).trans (m1 a)))⟩
  intro i hi
  rw [extractRankNat, dif_pos (show i < BGS_R from hi)]
  unfold extractRank
  by_cases h4 : i < 4
  · simp only [h4, ↓reduceIte]
    rw [prev4 i (by omega)]
    unfold MachineState.getHalfword at slots2 ⊢
    rw [m3]
    rw [extract_digit_mod _ _ h4]
    simpa only [Nat.zero_add] using slots2 i h4
  · simp only [h4, ↓reduceIte]
    rw [extract_digit_mod _ _ (by omega : i - 4 < 4)]
    have hs := slots4 (i - 4) (by omega)
    simpa only [Nat.zero_add, show 4 + 0 + (i - 4) = i by omega] using hs

private theorem bgsExtractRanks_run {image : Image} {base stack : Word} {Table : MachineState → Prop}
    {lookupMax : Nat} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (hprefix : CodeAt image base (bgsExtractRanksCode.take 22))
    (hret_code : code[33]? = some 0x00008067#32)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (runRanks : (∀ i < 8, extractRankNat ans i < BGS_NP) →
      RankLoop image base stack Table lookupMax (extractRankNat ans))
    (tableFrame : ∀ {s t}, Table s → MemEqOutside bgsExtractRanksMem s t → Table t)
    (hsel : Table s) (hsp : s.getReg .x2 = stack) :
    ∃ (t : MachineState) (cost : Nat),
      Steps image s (65 + cost) (113 + cost) t ∧ cost ≤ 8 * lookupMax ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ idx : Fin BGS_R,
        (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val) ∧
      RegsPreserved bgsExtractRanksClob s t ∧
      MemEqOutside bgsExtractRanksMem s t := by
  obtain ⟨s4, hstPre, hs4_pc, hs4_x6, hs4_x29, hhw4, hregs4, hmem4⟩ :=
    compactExtractRadix_spec hprefix ans s hpc hm2 hm3
  have hrk : ∀ i < 8, extractRankNat ans i < BGS_NP := fun i hi => by
    unfold extractRankNat; rw [dif_pos (by unfold BGS_R; omega)]; exact (extractRank ans _).isLt
  have hsel4 : Table s4 := tableFrame hsel hmem4
  -- 6. Select-table lookup loop
  obtain ⟨t6, cost, hstM, hcostM, ht6pc, ht6hw, hregsM, hmemM⟩ :=
    runRanks hrk 8 s4
      (by decide) le_rfl hs4_pc hs4_x6
      (hregs4 .x2 (by decide) |>.trans hsp) hs4_x29 hhw4 (fun i h1 h2 => by omega) hsel4
  -- 7. ret
  have hstRet := Steps.of_ret hcode 33 hret_code t6 ht6pc
  refine ⟨t6.setPC (t6.getReg .x1 &&& ~~~1#64), cost,
    Steps.of_eq ((hstPre.trans hstM).trans hstRet) (by omega) (by omega), hcostM,
    by change t6.getReg .x1 &&& ~~~1#64 = _; rw [hregsM .x1 (by decide), hregs4 .x1 (by decide)], ?_,
    (hregs4.trans hregsM (fun _ h => h) (by intro r; cases r <;> decide)).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp),
    fun a ha => by rw [MachineState.getMem_setPC]; exact (hmemM a ha).trans (hmem4 a ha)⟩
  intro idx
  rw [getHalfword_setPC, ht6hw idx.val idx.isLt]
  unfold extractRankNat; rw [dif_pos idx.isLt]
  exact d180SelByte_d180SelFin _


/-- Extract eight radix digits and decode their ranks from the gamma table. -/
theorem bgsExtractRanks_spec {image : Image} {base gammaBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base (bgsExtractRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 30) + signExtend21 off = GammaSelect.offset gammaBase 2)
    (hgamma : CodeAt image (GammaSelect.offset gammaBase 2) (gammaSelectCode.drop 2))
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (hsel : SelTableAt s) (hsp : s.getReg .x2 = SEL_BASE) :
    ∃ (t : MachineState) (cost : Nat),
      Steps image s (65 + cost) (113 + cost) t ∧ cost ≤ 8 * RANK_LOOKUP_MAX ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ idx : Fin BGS_R,
        (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val) ∧
      RegsPreserved bgsExtractRanksClob s t ∧
      MemEqOutside bgsExtractRanksMem s t := by
  have hlen : (bgsExtractRanksCodeFor call).length = 34 := rfl
  have pre := CodeAt.sub hcode 0 22 (by rw [hlen]; decide)
  rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at pre
  refine bgsExtractRanks_run hcode pre rfl ans s hpc hm2 hm3 ?_ selFrame hsel hsp
  intro hrk
  exact ber_m_loop (ber_m_one hcode hcall hdest hgamma
    (CodeAt.sub hcode 22 3 (by rw [hlen]; decide)) (CodeAt.sub hcode 26 2 (by rw [hlen]; decide))
    (CodeAt.sub hcode 28 2 (by rw [hlen]; decide)) (CodeAt.sub hcode 32 1 (by rw [hlen]; decide))
    (extractRankNat ans) hrk) selFrame

/-- Extract ranks for the signer using the anchorless gamma stream. -/
theorem bgsExtractRanksSign_spec {image : Image} {base gammaBase : Word}
    (hcode : CodeAt image base bgsExtractRanksSignCode)
    (hdest : base + BitVec.ofNat 64 (4 * 30) + signExtend21 0x15e4#21 = GammaSelect.offset gammaBase 5)
    (hgamma : CodeAt image (GammaSelect.offset gammaBase 5) (gammaLoopCode 0x00064603#32))
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (hsel : SignTableAt s) (hsp : s.getReg .x2 = SIGN_SEL_BASE) :
    ∃ (t : MachineState) (cost : Nat),
      Steps image s (65 + cost) (113 + cost) t ∧ cost ≤ 8 * SIGN_RANK_LOOKUP_MAX ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ idx : Fin BGS_R,
        (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val) ∧
      RegsPreserved bgsExtractRanksClob s t ∧
      MemEqOutside bgsExtractRanksMem s t := by
  have pre := CodeAt.sub hcode 0 22 (by decide)
  rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at pre
  refine bgsExtractRanks_run hcode pre (by decide) ans s hpc hm2 hm3 ?_ signSelFrame hsel hsp
  intro hrk
  exact ber_m_loop (ber_m_sign_one hcode hdest hgamma (extractRankNat ans) hrk) signSelFrame


theorem bgsExtractRanks_spec_sign
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_bgs_extract_ranks)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (hsel : SignTableAt s) (hsp : s.getReg .x2 = SIGN_SEL_BASE) :
    ∃ (t : MachineState) (cost : Nat),
      Steps signImage s (65 + cost) (113 + cost) t ∧ cost ≤ 8 * SIGN_RANK_LOOKUP_MAX ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ idx : Fin BGS_R,
        (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val) ∧
      RegsPreserved bgsExtractRanksClob s t ∧
      MemEqOutside bgsExtractRanksMem s t :=
  bgsExtractRanksSign_spec (gammaBase := 0x2ee4#64)
    codeAt_bgsExtractRanks_sign (by decide)
    (by rw [show GammaSelect.offset 0x2ee4#64 5 = AutoLayout.SG_PC_gamma_select_body by rfl]; exact codeAt_gammaSelect_sign)
    ans s hpc hm2 hm3 hsel hsp

theorem bgsExtractRanks_spec_verify
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = AutoLayout.VR_PC_bgs_extract_ranks)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (hsel : SelTableAt s) (hsp : s.getReg .x2 = SEL_BASE) :
    ∃ (t : MachineState) (cost : Nat),
      Steps verifyImage s (65 + cost) (113 + cost) t ∧ cost ≤ 8 * RANK_LOOKUP_MAX ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ idx : Fin BGS_R,
        (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val) ∧
      RegsPreserved bgsExtractRanksClob s t ∧
      MemEqOutside bgsExtractRanksMem s t :=
  bgsExtractRanks_spec (gammaBase := 0x2798#64) (call := 0x615002ef#32) (off := 0xe14#21)
    (bgsExtractRanksVerifyCode_eq ▸ codeAt_bgsExtractRanks_verify)
    rfl (by decide)
    (by rw [show GammaSelect.offset 0x2798#64 2 = AutoLayout.VR_PC_gamma_select_body by rfl]; exact codeAt_gammaSelect_verify)
    ans s hpc hm2 hm3 hsel hsp

end ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
