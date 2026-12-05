import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.SchemeCodec
import ShrincsGolfCandidate.Bgs4.Machine.V9Select
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

/-!
# `S = 2,899 B` verified RV64IM specs for the shared codebook subroutines (`CodebookHelpers.lean`)

EXT-7 port of the Wave D `CodebookHelpers.lean` onto the `2,899 B` images. Relocatable RV64IM
specifications shared identically between `signImage` and `verifyImage`:
1. `bgsBuildDp_spec`: `bgs_build_dp` (`35` insns, `≤ 15429` steps = cycles), populates `ADDR_DP`
   (`64`-byte rows, `BgsDpTableAt`) matching `Codebook.bgsDp m rem` for all `m ≤ 7`, `rem ≤ BGS_E = 16`
   (D180 caps `[3,4,5,6,7,7,8]`).
2. `bgsUnrank_spec`: `bgs_unrank` (`26` insns, `≤ 800` cycles), writes `(bgsUnrank rank j).val`
   to `ADDR_DIGITS + j` for `j : Fin 7`.
3. `bgsCheckHMsg_spec`: `bgs_check_hmsg` (`44` insns, `≤ 42` steps = cycles, zero memory writes),
   returns `1` iff `hmsgGateOk ans` (40-bit `gate40 < T_GATE = 15,441,834`, layer-3 leaf `< 416`,
   `W2, W3 < BGS_LIM4`) else `0`; `decodeHMsg_isSome_iff_gateOk` identifies it with `Codebook.decodeHMsg`.
4. `bgsExtractRanks_spec`: `bgs_extract_ranks` extracts eight base-`5352` rank indices and decodes each
   rank from the V9 run/skip table at `SEL_BASE`.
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
    SECTION 1: `bgs_build_dp` (`35` insns, shared between `sign` and `verify`)
    ============================================================================ -/

/-- `ADDR_DP + 64*m + 2*rem` holds `bgsDp m rem` as a 16-bit unsigned halfword (`m ≤ 7, rem ≤ 16`). -/
def BgsDpTableAt (s : MachineState) : Prop :=
  ∀ m ≤ 7, ∀ rem ≤ BGS_E,
    (s.getHalfword (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem))).toNat = bgsDp m rem

/-- Exact set of registers clobbered by `bgs_build_dp`. -/
def bgsBuildDpClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31]

/-- Memory range written by `bgs_build_dp`: `ADDR_DP[0..512)` (`[0x1400, 0x1600)`). -/
def bgsBuildDpMem : List (Nat × Nat) := [(0x1400, 0x1600)]


/-! ============================================================================
    SECTION 2: `bgs_unrank` (`26` insns, shared between `sign` and `verify`)
    ============================================================================ -/

/-- Exact set of registers clobbered by `bgs_unrank`. -/
def bgsUnrankClob : List Reg := bgsBuildDpClob

/-- Memory range written by `bgs_unrank`: `ADDR_DIGITS[0..7)` inside `[0x1300, 0x1308)`. -/
def bgsUnrankMem : List (Nat × Nat) := [(0x1300, 0x1308)]


/-! ============================================================================
    SECTION 3: `bgs_check_hmsg` (`44` insns, `≤ 42` steps = cycles, zero memory writes)
    ============================================================================ -/

/-- Exact set of registers clobbered by `bgs_check_hmsg`. -/
def bgsCheckHMsgClob : List Reg := [.x5, .x6, .x7, .x10]


private theorem hmsg_gate40_word (ans : BitVec 256) :
    ((((hMsgW0 ans) <<< ((37#64 : Word).toNat % 64)) >>> ((37#64 : Word).toNat % 64)) |||
      (((hMsgW1 ans) >>> ((51#64 : Word).toNat % 64)) <<< ((27#64 : Word).toNat % 64))).toNat =
      gate40 ans := by
  have hlo := (ans.extractLsb' 0 27).isLt
  have hhi := (ans.extractLsb' 115 13).isLt
  have hg : gate40 ans < 2 ^ 64 := by unfold gate40 extractGateHi; omega
  suffices h : ((((hMsgW0 ans) <<< 37) >>> 37) ||| (((hMsgW1 ans) >>> 51) <<< 27)) =
      BitVec.ofNat 64 (gate40 ans) by
    change ((((hMsgW0 ans) <<< 37) >>> 37) ||| (((hMsgW1 ans) >>> 51) <<< 27)).toNat = _
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat]
  unfold gate40 extractGateHi
  rw [Nat.mul_comm, testBit_add_mul_two_pow hlo]
  simp only [hMsgW0, hMsgW1, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', BitVec.testBit_toNat, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h27 : i < 27
  · simp [h27, hi, show 37 + i < 64 by omega, show ¬ (37 + i < 37) by omega, show 37 + i - 37 = i by omega,
      show ¬ (27 ≤ i) by omega]
  · by_cases h40 : i < 40
    · simp [h27, h40, hi, show ¬ (37 + i < 64) by omega, show 27 ≤ i by omega, show i - 27 < 64 by omega,
        show 51 + (i - 27) < 64 by omega, show i - 27 < 13 by omega,
        show 64 + (51 + (i - 27)) = 115 + (i - 27) by omega]
    · simp [h27, h40, show ¬ (37 + i < 64) by omega, show 27 ≤ i by omega, show ¬ (51 + (i - 27) < 64) by omega,
        show ¬ (i - 27 < 13) by omega]

/-- The layer-3 leaf test `w0 >> 55 < 416` is the position test `pos < 416·2^28` of `decodeHMsg`. -/
private theorem hmsg_pos_word (ans : BitVec 256) :
    ((hMsgW0 ans >>> ((55#64 : Word).toNat % 64)).toNat < 416) ↔ (extractPos ans).toNat < POS_LIMIT := by
  change (hMsgW0 ans >>> 55).toNat < 416 ↔ _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold hMsgW0 extractPos POS_LIMIT HT_INST
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hA := ans.isLt
  generalize ans.toNat = A at *
  omega

private theorem bgs_tgate_word : (15441834#64 : Word).toNat = T_GATE := by decide
private theorem bgs_lim4_word : (0xffffd7b576743000#64 : Word).toNat = BGS_LIM4 := by decide

/-- `bgs_check_hmsg`'s acceptance test, in `decodeHMsg`'s order: `gate40 < T_GATE`, `W2, W3 < BGS_LIM4`
    and `pos < 416·2^28` (the machine checks gate, position, `W2`, `W3`). There is no rank rejection:
    the ranks are unranked through the D180 select table. -/
def hmsgGateOk (ans : BitVec 256) : Prop :=
  gate40 ans < T_GATE ∧ (hMsgW2 ans).toNat < BGS_LIM4 ∧ (hMsgW3 ans).toNat < BGS_LIM4 ∧
    (extractPos ans).toNat < POS_LIMIT

instance (ans : BitVec 256) : Decidable (hmsgGateOk ans) := by unfold hmsgGateOk; infer_instance

/-- `decodeHMsg` accepts iff `bgs_check_hmsg`'s test passes. -/
theorem decodeHMsg_isSome_iff_gateOk (ans : BitVec 256) :
    (decodeHMsg ans).isSome = true ↔ hmsgGateOk ans := by
  unfold decodeHMsg hmsgGateOk
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun hc => (by cases hc), fun h' => absurd h' h⟩


/-! ============================================================================
    SECTION 4: `bgs_extract_ranks` and the D180 V9 table lookup
    ============================================================================ -/

/-- Exact set of registers clobbered by `bgs_extract_ranks`. -/
def bgsExtractRanksClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31]

/-- Memory range written by `bgs_extract_ranks`: `ADDR_RANKS[0..16)` (`[0x1330, 0x1340)`). -/
def bgsExtractRanksMem : List (Nat × Nat) := [(0x1330, 0x1340)]

def RANK_LOOKUP_MAX : Nat := 15 + v9MaxWalkCycles

/-- Fixed steps of the `38`-word `bgs_extract_ranks` plus the worst-case cost of the eight rank lookups. -/
def EXTRACT_STEPS : Nat := 69 + 8 * RANK_LOOKUP_MAX

/-- Fixed cycles of the `38`-word `bgs_extract_ranks` plus the worst-case cost of the eight rank lookups. -/
def EXTRACT_CYCLES : Nat := 129 + 8 * RANK_LOOKUP_MAX

/-- `rk` view of the `8` extracted rank indices (`0` past index `7`). -/
def extractRankNat (ans : BitVec 256) (i : Nat) : Nat :=
  if h : i < BGS_R then (extractRank ans ⟨i, h⟩).val else 0


/-! ============================================================================
    SECTION 5: `decode_wots` (`72` insns, `decodeHWots`, `489 / 2^136` hit on a 72-bit `w1'`, `≤ 1` step-1 digit)
    ============================================================================ -/

/-! ### 5.1 Pure bookkeeping: digit sums, step-1 counts and the last step-1 index -/

/-- Number of `n` first digits `g j` equal to `t`. -/
def cntHitF (g : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cntHitF g t n + (if g n = t then 1 else 0)

/-- Global index of the last of the first `n` digits `g j` equal to `t` (`off + j`), or `init`. -/
def lastHitOff (g : Nat → Nat) (t off init : Nat) : Nat → Nat
  | 0 => init
  | n + 1 => if g n = t then off + n else lastHitOff g t off init n

/-- Sum of the first `n` digits. -/
def sumDigF (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumDigF g n + g n

theorem cntHitF_eq_sum (g : Nat → Nat) (t : Nat) : ∀ n,
    cntHitF g t n = ∑ i ∈ Finset.range n, (if g i = t then 1 else 0) := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [cntHitF, ih, Finset.sum_range_succ]

theorem sumDigF_eq_sum (g : Nat → Nat) : ∀ n, sumDigF g n = ∑ i ∈ Finset.range n, g i := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [sumDigF, ih, Finset.sum_range_succ]

theorem cntHitF_congr {g g' : Nat → Nat} (t : Nat) : ∀ n, (∀ i < n, g i = g' i) → cntHitF g t n = cntHitF g' t n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; rw [cntHitF, cntHitF, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumDigF_congr {g g' : Nat → Nat} : ∀ n, (∀ i < n, g i = g' i) → sumDigF g n = sumDigF g' n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; rw [sumDigF, sumDigF, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem lastHitOff_congr {g g' : Nat → Nat} (t off init : Nat) : ∀ n, (∀ i < n, g i = g' i) →
    lastHitOff g t off init n = lastHitOff g' t off init n := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; rw [lastHitOff, lastHitOff, ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Concatenating two halves (`g0` on `[0, L0)`, `g1` on `[L0, L0 + L1)`). -/
def catDig (L0 : Nat) (g0 g1 : Nat → Nat) (i : Nat) : Nat := if i < L0 then g0 i else g1 (i - L0)

theorem cntHitF_cat (L0 : Nat) (g0 g1 : Nat → Nat) (t : Nat) : ∀ L1,
    cntHitF (catDig L0 g0 g1) t (L0 + L1) = cntHitF g0 t L0 + cntHitF g1 t L1 := by
  intro L1; induction L1 with
  | zero =>
    simp only [Nat.add_zero, cntHitF]
    exact cntHitF_congr t L0 (fun i hi => by simp [catDig, hi])
  | succ n ih =>
    rw [show L0 + (n + 1) = (L0 + n) + 1 by omega, cntHitF, ih, cntHitF]
    simp [catDig, show ¬ (L0 + n < L0) by omega, show L0 + n - L0 = n by omega, Nat.add_assoc]

theorem sumDigF_cat (L0 : Nat) (g0 g1 : Nat → Nat) : ∀ L1,
    sumDigF (catDig L0 g0 g1) (L0 + L1) = sumDigF g0 L0 + sumDigF g1 L1 := by
  intro L1; induction L1 with
  | zero =>
    simp only [Nat.add_zero, sumDigF]
    exact sumDigF_congr L0 (fun i hi => by simp [catDig, hi])
  | succ n ih =>
    rw [show L0 + (n + 1) = (L0 + n) + 1 by omega, sumDigF, ih, sumDigF]
    simp [catDig, show ¬ (L0 + n < L0) by omega, show L0 + n - L0 = n by omega, Nat.add_assoc]

theorem lastHitOff_cat (L0 : Nat) (g0 g1 : Nat → Nat) (t : Nat) : ∀ L1,
    lastHitOff (catDig L0 g0 g1) t 0 0 (L0 + L1) = lastHitOff g1 t L0 (lastHitOff g0 t 0 0 L0) L1 := by
  intro L1; induction L1 with
  | zero =>
    simp only [Nat.add_zero, lastHitOff]
    exact lastHitOff_congr t 0 0 L0 (fun i hi => by simp [catDig, hi])
  | succ n ih =>
    rw [show L0 + (n + 1) = (L0 + n) + 1 by omega, lastHitOff, ih, lastHitOff]
    simp [catDig, show ¬ (L0 + n < L0) by omega, show L0 + n - L0 = n by omega]

theorem cntHitF_zero_imp {g : Nat → Nat} {t : Nat} : ∀ n, cntHitF g t n = 0 → ∀ i < n, g i ≠ t := by
  intro n; induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    rw [cntHitF] at h
    have h1 : cntHitF g t n = 0 := by omega
    have h2 : g n ≠ t := by intro he; rw [if_pos he] at h; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h1 i hlt
    · subst heq; exact h2

theorem find_range_none {g : Nat → Nat} {t : Nat} (n : Nat) (h : ∀ i < n, g i ≠ t) :
    (List.range n).find? (fun i => g i == t) = none := by
  rw [List.find?_eq_none]
  intro i hi
  simp [h i (List.mem_range.mp hi)]

/-- With at most one hit, the last hit (default `0`) is the first hit (default `0`). -/
theorem lastHitOff_eq_find (g : Nat → Nat) (t : Nat) : ∀ n, cntHitF g t n ≤ 1 →
    lastHitOff g t 0 0 n = ((List.range n).find? (fun i => g i == t)).getD 0 := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [cntHitF] at h
    rw [lastHitOff, List.range_succ, List.find?_append]
    by_cases hn : g n = t
    · rw [if_pos hn] at h
      have h0 : cntHitF g t n = 0 := by omega
      rw [if_pos hn, find_range_none n (cntHitF_zero_imp n h0)]
      simp [hn]
    · rw [if_neg hn] at h
      rw [if_neg hn, ih (by omega)]
      cases hf : (List.range n).find? (fun i => g i == t) with
      | some c => rfl
      | none => simp [hn]

/-! ### 5.2 Bridging the unranked digits to `Codebook` / `SchemeCodec` -/

/-- Global digit function of `unrankWots l x0 x1`. -/
theorem wotsDigitOf_cat (l x0 x1 : Nat) (i : Nat) (hi : i < htL l) :
    wotsDigitOf l x0 x1 i = catDig (htL0 l) (fun j => (x0 / htW l ^ j) % htW l)
      (fun j => (x1 / htW l ^ j) % htW l) i := by
  unfold wotsDigitOf catDig
  split_ifs <;> first | rfl | omega

private theorem sum_fin24_range (L : Nat) (hL : L ≤ 24) (f : Nat → Nat) (h0 : ∀ k, L ≤ k → f k = 0) :
    (∑ i : Fin 24, f i.val) = ∑ i ∈ Finset.range L, f i := by
  rw [Fin.sum_univ_eq_sum_range f 24, show (24 : Nat) = L + (24 - L) by omega, Finset.sum_range_add]
  have : (∑ x ∈ Finset.range (24 - L), f (L + x)) = 0 := Finset.sum_eq_zero fun x _ => h0 _ (by omega)
  rw [this, Nat.add_zero]

theorem wotsSum_unrank (l x0 x1 : Nat) :
    wotsSum (unrankWots l x0 x1) = sumDigF (fun j => (x0 / htW l ^ j) % htW l) (htL0 l) +
      sumDigF (fun j => (x1 / htW l ^ j) % htW l) (htL1 l) := by
  have hL := htL_eq_l0_add_l1 l
  have hL24 := htL_le_24 l
  unfold wotsSum
  rw [show (∑ i : Fin 24, (unrankWots l x0 x1 i).val) = ∑ i : Fin 24, wotsDigitOf l x0 x1 i.val from rfl,
    sum_fin24_range (htL l) hL24 _ (fun k hk => by unfold wotsDigitOf; rw [if_neg (by omega), if_neg (by omega)]),
    ← sumDigF_eq_sum, ← sumDigF_cat, ← hL]
  exact sumDigF_congr _ (fun i hi => wotsDigitOf_cat l x0 x1 i hi)

theorem wotsStep1Count_unrank (l x0 x1 : Nat) :
    wotsStep1Count l (unrankWots l x0 x1) =
      cntHitF (fun j => (x0 / htW l ^ j) % htW l) (htW l - 2) (htL0 l) +
      cntHitF (fun j => (x1 / htW l ^ j) % htW l) (htW l - 2) (htL1 l) := by
  have hL := htL_eq_l0_add_l1 l
  have hL24 := htL_le_24 l
  unfold wotsStep1Count
  rw [show (∑ i : Fin 24, if i.val < htL l ∧ (unrankWots l x0 x1 i).val = htW l - 2 then 1 else 0) =
      ∑ i ∈ Finset.range (htL l), (if i < htL l ∧ wotsDigitOf l x0 x1 i = htW l - 2 then 1 else 0) from
      sum_fin24_range (htL l) hL24 (fun k => if k < htL l ∧ wotsDigitOf l x0 x1 k = htW l - 2 then 1 else 0)
        (fun k hk => by rw [if_neg (by omega)]),
    ← cntHitF_cat, ← hL, cntHitF_eq_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [wotsDigitOf_cat l x0 x1 i hi']
  simp [hi']

theorem step1Idx_unrank (l x0 x1 : Nat) (h : wotsStep1Count l (unrankWots l x0 x1) ≤ 1) :
    Scheme.step1Idx l (unrankWots l x0 x1) =
      lastHitOff (fun j => (x1 / htW l ^ j) % htW l) (htW l - 2) (htL0 l)
        (lastHitOff (fun j => (x0 / htW l ^ j) % htW l) (htW l - 2) 0 0 (htL0 l)) (htL1 l) := by
  have hL := htL_eq_l0_add_l1 l
  have hL24 := htL_le_24 l
  rw [← lastHitOff_cat, ← hL]
  set G := catDig (htL0 l) (fun j => (x0 / htW l ^ j) % htW l) (fun j => (x1 / htW l ^ j) % htW l)
  have hcnt : cntHitF G (htW l - 2) (htL l) ≤ 1 := by
    rw [hL, cntHitF_cat, ← wotsStep1Count_unrank]; exact h
  rw [lastHitOff_eq_find G _ _ hcnt]
  unfold Scheme.step1Idx
  congr 1
  apply List.find?_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  simp only [Scheme.htVf, show i < 24 by omega, ↓reduceDIte]
  show (wotsDigitOf l x0 x1 i == _) = _
  rw [wotsDigitOf_cat l x0 x1 i hi']


/-! ### 5.3 Machine: blocks, frame, and the two digit loops -/

/-- Exact set of registers clobbered by `decode_wots` (`t0..t6`, `a0..a7`). -/
def decodeWotsClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Memory range written by `decode_wots`: `ADDR_DIGITS[0..24)` inside `[0x1300, 0x1318)`. -/
def decodeWotsMem : List (Nat × Nat) := [(0x1300, 0x1318)]

private theorem decode_sb_x14_x31_0 : decodeInstruction 0x01f70023#32 = some (.base (.SB .x14 .x31 0#12)) := rfl

private theorem setByte_digits_wotsMem (s : MachineState) {n : Nat} (hn : n < 24) (b : BitVec 8) :
    MemEqOutside decodeWotsMem s (s.setByte (ADDR_DIGITS + BitVec.ofNat 64 n) b) := by
  apply setByte_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1300, 0x1318) (by simp [decodeWotsMem])
  rw [heq, alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private def dwBlkA0 : List (BitVec 32) := (decodeWotsCode.drop 40).take 3
private def dwBlkB0 : List (BitVec 32) := (decodeWotsCode.drop 44).take 1
private def dwBlkC0 : List (BitVec 32) := (decodeWotsCode.drop 45).take 2
private def dwBlkD0 : List (BitVec 32) := (decodeWotsCode.drop 47).take 3
shrincs_block dwSymA0 := symRun {} dwBlkA0 0x1000#64 6
shrincs_block dwSymB0 := symRun {} dwBlkB0 0x1000#64 4
shrincs_block dwSymC0 := symRun {} dwBlkC0 0x1000#64 4
shrincs_block dwSymD0 := symRun {} dwBlkD0 0x1000#64 6
private theorem dwIndepA0 : allPcIndep dwBlkA0 = true := rfl
private theorem dwIndepB0 : allPcIndep dwBlkB0 = true := rfl
private theorem dwIndepC0 : allPcIndep dwBlkC0 = true := rfl
private theorem dwIndepD0 : allPcIndep dwBlkD0 = true := rfl
private theorem dwPresA0 : regFilePreserved [.x14, .x29, .x31] dwSymA0.res.st.regs = true := rfl
private theorem dwPresB0 : regFilePreserved [] dwSymB0.res.st.regs = true := rfl
private theorem dwPresC0 : regFilePreserved [.x16, .x17] dwSymC0.res.st.regs = true := rfl
private theorem dwPresD0 : regFilePreserved [.x7, .x30] dwSymD0.res.st.regs = true := rfl
private theorem dwMemA0 : dwSymA0.res.st.mem = [] := rfl
private theorem dwMemB0 : dwSymB0.res.st.mem = [] := rfl
private theorem dwMemC0 : dwSymC0.res.st.mem = [] := rfl
private theorem dwMemD0 : dwSymD0.res.st.mem = [] := rfl

/-- Digit loop 0 of `decode_wots` (`words 38..47`, exits at `word 48`): digit `j` of `x` (base `w`) is
    stored at `DIGITS[off + j]`, summed into `t4`, counted into `a6` when `= w - 2`, whose address goes to `a7`. -/
private theorem dw_loop0_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (w Lp off x : Nat) (hw2 : 2 ≤ w) (hw80 : w ≤ 80) (hoff : off + Lp ≤ 24) (hx : x < 2 ^ 64)
    (acc0 cnt0 init : Nat) :
    ∀ (rem k : Nat) (s : MachineState),
      k + rem = Lp → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * 40) →
      s.getReg .x6 = ADDR_DIGITS + BitVec.ofNat 64 off →
      s.getReg .x7 = BitVec.ofNat 64 (x / w ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 w →
      s.getReg .x11 = BitVec.ofNat 64 Lp →
      s.getReg .x15 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF (fun j => (x / w ^ j) % w) k) →
      s.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF (fun j => (x / w ^ j) % w) (w - 2) k) →
      s.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff (fun j => (x / w ^ j) % w) (w - 2) off init k) →
      s.getReg .x30 = BitVec.ofNat 64 k →
      ∃ (t : MachineState) (n : Nat),
        Steps image s n (n + 6 * rem) t ∧ 8 * rem ≤ n ∧ n ≤ 10 * rem ∧
        t.pc = base + BitVec.ofNat 64 (4 * 50) ∧
        t.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF (fun j => (x / w ^ j) % w) Lp) ∧
        t.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF (fun j => (x / w ^ j) % w) (w - 2) Lp) ∧
        t.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff (fun j => (x / w ^ j) % w) (w - 2) off init Lp) ∧
        (∀ j, k ≤ j → j < Lp → (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + j))).toNat = (x / w ^ j) % w) ∧
        (∀ idx < off + k, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x7, .x14, .x16, .x17, .x29, .x30, .x31] s t ∧
        MemEqOutside decodeWotsMem s t := by
  have hw0 : 0 < w := by omega
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) dwBlkA0 := CodeAt.sub hcode 40 3 (by decide)
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 44)) dwBlkB0 := CodeAt.sub hcode 44 1 (by decide)
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 45)) dwBlkC0 := CodeAt.sub hcode 45 2 (by decide)
  have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) dwBlkD0 := CodeAt.sub hcode 47 3 (by decide)
  have hsb_code : decodeWotsCode[43]? = some 0x01f70023#32 := rfl
  intro rem
  induction rem with
  | zero => intro k s _ hpos; omega
  | succ rem ih =>
    intro k s hkr _ hpc hx6 hxr hx10 hxb hx15 hx29 hx16 hx17 hx30
    set g : Nat → Nat := fun j => (x / w ^ j) % w with hg
    have hwk64 : x / w ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    set d := (x / w ^ k) % w with hd
    have hd_lt : d < w := Nat.mod_lt _ hw0
    have hgk : g k = d := rfl
    -- A: remu t6; add t4; add a4
    have hstA := symRun_reloc dwSymA0 dwIndepA0 hsubA s hpc trivial
    set s1 := dwSymA0.res.st.toState s
      (dwSymA0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 40) - 0x1000#64)) with hs1
    have hregs1 : RegsPreserved [.x14, .x29, .x31] s s1 := SymState.regsPreserved dwPresA0 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemA0 s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 43) := by
      simp only [hs1, SymState.toState_pc, dwSymA0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 40)) 0xc#64
    have hrem_bv : rv64_remu (BitVec.ofNat 64 (x / w ^ k)) (BitVec.ofNat 64 w) = BitVec.ofNat 64 d :=
      rv64_remu_ofNat _ _ hwk64 hw0 (by omega)
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 d := by
      simp only [hs1, SymState.toState_getReg, dwSymA0.res, RegFile.get, E.eval, BinOp.eval, hxr, hx10, hrem_bv]
    have hsum1 : acc0 + sumDigF g (k + 1) = (acc0 + sumDigF g k) + d := by
      simp only [sumDigF, hgk]; omega
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF g (k + 1)) := by
      simp only [hs1, SymState.toState_getReg, dwSymA0.res, RegFile.get, E.eval, BinOp.eval, hxr, hx10, hx29,
        hrem_bv, bv_ofNat_add, hsum1]
    have hs1_x14 : s1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) := by
      simp only [hs1, SymState.toState_getReg, dwSymA0.res, RegFile.get, E.eval, BinOp.eval, hx6, hx30]
      rw [BitVec.add_assoc, bv_ofNat_add]
    -- sb t6, 0(a4)
    have hfetch_sb : fetch image s1 = some (.base (.SB .x14 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 43 0x01f70023#32 hsb_code s1 hs1_pc, decode_sb_x14_x31_0]
    have hvalid_sb : accessValid (s1.getReg .x14 + signExtend12 0#12) 1 = true := by
      rw [hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    set s2 := (s1.setByte (s1.getReg .x14 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC
      (s1.pc + 4#64) with hs2
    have hregs2 : RegsPreserved [.x14, .x29, .x31] s s2 :=
      hregs1.trans ((setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem2_out : MemEqOutside decodeWotsMem s s2 := fun a ha => by
      have h1 := setByte_digits_wotsMem s1 (n := off + k) (by omega) ((s1.getReg .x31).truncate 8) a ha
      simp only [hs2, MachineState.getMem_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem1 a)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 44) := by
      simp only [hs2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_byte_eq : (s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + k))).toNat = d := by
      simp only [hs2, getByte_setPC, hs1_x14, hs1_x31, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
    have hs2_byte_ne : ∀ idx < 24, idx ≠ off + k →
        s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [hs2, getByte_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem1]
    have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 d := by
      rw [show s2.getReg .x31 = s1.getReg .x31 from rfl, hs1_x31]
    have hs2_x14 : s2.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) := by
      rw [show s2.getReg .x14 = s1.getReg .x14 from rfl, hs1_x14]
    have hs2_x15 : s2.getReg .x15 = BitVec.ofNat 64 (w - 2) := (hregs2 .x15 (by decide)).trans hx15
    have hs2_x16 : s2.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) k) := (hregs2 .x16 (by decide)).trans hx16
    have hs2_x17 : s2.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init k) :=
      (hregs2 .x17 (by decide)).trans hx17
    -- B (+ C): step-1 bookkeeping
    have hmid : ∃ (u : MachineState) (nBC : Nat), Steps image s2 nBC nBC u ∧ (nBC = 1 ∨ nBC = 3) ∧
        u.pc = base + BitVec.ofNat 64 (4 * 47) ∧
        u.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) (k + 1)) ∧
        u.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init (k + 1)) ∧
        RegsPreserved [.x16, .x17] s2 u ∧ (∀ a, u.getMem a = s2.getMem a) := by
      have hstB := symRun_reloc dwSymB0 dwIndepB0 hsubB s2 hs2_pc trivial
      set u1 := dwSymB0.res.st.toState s2
        (dwSymB0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 44) - 0x1000#64)) with hu1
      have hregsB : RegsPreserved [] s2 u1 := SymState.regsPreserved dwPresB0 s2 _
      have hmemB : ∀ a, u1.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemB0 s2 _
      by_cases hhit : d = w - 2
      · have hcmp : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = false := by rw [hhit]; simp
        have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 45) := by
          simp only [hu1, SymState.toState_pc, dwSymB0.res, E.eval, CmpOp.eval, hs2_x31, hs2_x15, hcmp,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 44)) 4#64
        have hstC := symRun_reloc dwSymC0 dwIndepC0 hsubC u1 hu1_pc trivial
        set u2 := dwSymC0.res.st.toState u1
          (dwSymC0.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 45) - 0x1000#64)) with hu2
        refine ⟨u2, 3, Steps.of_eq (hstB.trans hstC) rfl rfl, Or.inr rfl, ?_, ?_, ?_,
          hregsB.trans (SymState.regsPreserved dwPresC0 u1 _) (by simp) (fun _ h => h),
          fun a => (SymState.memEq_of_nil dwMemC0 u1 _ a).trans (hmemB a)⟩
        · simp only [hu2, SymState.toState_pc, dwSymC0.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 45)) 8#64
        · have h16 : u1.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) k) :=
            (hregsB .x16 (by simp)).trans hs2_x16
          simp only [hu2, SymState.toState_getReg, dwSymC0.res, RegFile.get, E.eval, BinOp.eval, h16]
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          congr 1; simp only [cntHitF, hgk, hhit, ↓reduceIte]; omega
        · have h14 : u1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) :=
            (hregsB .x14 (by simp)).trans hs2_x14
          simp only [hu2, SymState.toState_getReg, dwSymC0.res, RegFile.get, E.eval, BinOp.eval, h14]
          simp only [lastHitOff, hgk, hhit, ↓reduceIte]
      · have hne64 : BitVec.ofNat 64 d ≠ BitVec.ofNat 64 (w - 2) := by
          intro h; apply hhit
          have := congrArg BitVec.toNat h
          rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        have hcmp : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = true := bne_iff_ne.mpr hne64
        refine ⟨u1, 1, hstB, Or.inl rfl, ?_, ?_, ?_, hregsB.mono (by simp), hmemB⟩
        · simp only [hu1, SymState.toState_pc, dwSymB0.res, E.eval, CmpOp.eval, hs2_x31, hs2_x15, hcmp,
            ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 44)) 0xc#64
        · rw [hregsB .x16 (by simp), hs2_x16]; congr 2; simp only [cntHitF, hgk, hhit, ↓reduceIte]; omega
        · rw [hregsB .x17 (by simp), hs2_x17]; simp only [lastHitOff, hgk, hhit, ↓reduceIte]
    obtain ⟨u, nBC, hstBC, hnBC, hu_pc, hu_x16, hu_x17, hregsBC, hmemBC⟩ := hmid
    -- D: divu; addi t5; blt
    have hstD := symRun_reloc dwSymD0 dwIndepD0 hsubD u hu_pc trivial
    set s3 := dwSymD0.res.st.toState u
      (dwSymD0.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 47) - 0x1000#64)) with hs3
    have hregsU : RegsPreserved [.x14, .x16, .x17, .x29, .x31] s u :=
      hregs2.trans hregsBC (by decide) (by decide)
    have hregs3 : RegsPreserved [.x7, .x14, .x16, .x17, .x29, .x30, .x31] s s3 :=
      hregsU.trans (SymState.regsPreserved dwPresD0 u _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := fun a =>
      (SymState.memEq_of_nil dwMemD0 u _ a).trans (hmemBC a)
    have hmem3_out : MemEqOutside decodeWotsMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hu_xr : u.getReg .x7 = BitVec.ofNat 64 (x / w ^ k) := (hregsU .x7 (by decide)).trans hxr
    have hu_x10 : u.getReg .x10 = BitVec.ofNat 64 w := (hregsU .x10 (by decide)).trans hx10
    have hu_xb : u.getReg .x11 = BitVec.ofNat 64 Lp := (hregsU .x11 (by decide)).trans hxb
    have hu_x30 : u.getReg .x30 = BitVec.ofNat 64 k := (hregsU .x30 (by decide)).trans hx30
    have hs3_xr : s3.getReg .x7 = BitVec.ofNat 64 (x / w ^ (k + 1)) := by
      simp only [hs3, SymState.toState_getReg, dwSymD0.res, RegFile.get, E.eval, BinOp.eval, hu_xr, hu_x10]
      rw [rv64_divu_ofNat _ _ hwk64 hw0 (by omega), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 (k + 1) := by
      simp only [hs3, SymState.toState_getReg, dwSymD0.res, RegFile.get, E.eval, BinOp.eval, hu_x30, hk_add]
    have hpD : RegsPreserved [.x7, .x30] u s3 := SymState.regsPreserved dwPresD0 u _
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF g (k + 1)) := by
      rw [hpD .x29 (by decide), hregsBC .x29 (by decide)]; exact hs1_x29
    have hs3_x16 : s3.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) (k + 1)) := by
      rw [hpD .x16 (by decide)]; exact hu_x16
    have hs3_x17 : s3.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init (k + 1)) := by
      rw [hpD .x17 (by decide)]; exact hu_x17
    have hbr : BitVec.slt (BitVec.ofNat 64 (k + 1)) (BitVec.ofNat 64 Lp) = decide (k + 1 < Lp) :=
      bv_ofNat_slt (by omega) (by omega)
    have hst_iter : Steps image s (7 + nBC) (7 + nBC + 6) s3 :=
      Steps.of_eq (((hstA.trans hstSb).trans hstBC).trans hstD) (by simp only [dwSymA0.res, dwSymD0.res] <;> omega)
        (by simp only [dwSymA0.res, dwSymD0.res] <;> omega)
    have hbyte_k : (s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + k))).toNat = d := by
      unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_eq
    have hbyte_ne : ∀ idx < 24, idx ≠ off + k →
        s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_ne idx hidx hne
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 50) := by
        simp only [hs3, SymState.toState_pc, dwSymD0.res, E.eval, BinOp.eval, CmpOp.eval, hu_x30, hu_xb, hk_add,
          hbr, show ¬ (k + 1 < Lp) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) 0xc#64
      have hkL : k + 1 = Lp := by omega
      refine ⟨s3, 7 + nBC, by simpa using hst_iter, by omega, by omega, hs3_pc,
        by rw [hs3_x29, hkL], by rw [hs3_x16, hkL], by rw [hs3_x17, hkL], ?_, ?_, hregs3, hmem3_out⟩
      · intro j hj1 hj2
        have hjk : j = k := by omega
        subst hjk; exact hbyte_k
      · intro idx hidx; exact hbyte_ne idx (by omega) (by omega)
    | succ rem' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 40) := by
        simp only [hs3, SymState.toState_pc, dwSymD0.res, E.eval, BinOp.eval, CmpOp.eval, hu_x30, hu_xb, hk_add,
          hbr, show k + 1 < Lp by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) 0xffffffffffffffe4#64
      obtain ⟨t, n', hstTail, hn1, hn2, htpc, htx29, htx16, htx17, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (k + 1) s3 (by omega) (by omega) hs3_pc
          ((hregs3 .x6 (by decide)).trans hx6) hs3_xr
          ((hregs3 .x10 (by decide)).trans hx10) ((hregs3 .x11 (by decide)).trans hxb)
          ((hregs3 .x15 (by decide)).trans hx15) hs3_x29 hs3_x16 hs3_x17 hs3_x30
      refine ⟨t, (7 + nBC) + n', Steps.of_eq (hst_iter.trans hstTail) rfl (by omega), by omega, by omega,
        htpc, htx29, htx16, htx17, ?_, ?_, hregs3.trans hrtail (fun _ h => h) (fun _ h => h), hmem3_out.trans hmtail⟩
      · intro j hj1 hj2
        rcases Nat.eq_or_lt_of_le hj1 with hjk | hjk
        · subst hjk
          rw [htprev (off + k) (by omega)]; exact hbyte_k
        · exact htbytes j (by omega) hj2
      · intro idx hidx
        rw [htprev idx (by omega)]
        exact hbyte_ne idx (by omega) (by omega)

private def dwBlkA1 : List (BitVec 32) := (decodeWotsCode.drop 52).take 3
private def dwBlkB1 : List (BitVec 32) := (decodeWotsCode.drop 56).take 1
private def dwBlkC1 : List (BitVec 32) := (decodeWotsCode.drop 57).take 2
private def dwBlkD1 : List (BitVec 32) := (decodeWotsCode.drop 59).take 3
shrincs_block dwSymA1 := symRun {} dwBlkA1 0x1000#64 6
shrincs_block dwSymB1 := symRun {} dwBlkB1 0x1000#64 4
shrincs_block dwSymC1 := symRun {} dwBlkC1 0x1000#64 4
shrincs_block dwSymD1 := symRun {} dwBlkD1 0x1000#64 6
private theorem dwIndepA1 : allPcIndep dwBlkA1 = true := rfl
private theorem dwIndepB1 : allPcIndep dwBlkB1 = true := rfl
private theorem dwIndepC1 : allPcIndep dwBlkC1 = true := rfl
private theorem dwIndepD1 : allPcIndep dwBlkD1 = true := rfl
private theorem dwPresA1 : regFilePreserved [.x14, .x29, .x31] dwSymA1.res.st.regs = true := rfl
private theorem dwPresB1 : regFilePreserved [] dwSymB1.res.st.regs = true := rfl
private theorem dwPresC1 : regFilePreserved [.x16, .x17] dwSymC1.res.st.regs = true := rfl
private theorem dwPresD1 : regFilePreserved [.x28, .x30] dwSymD1.res.st.regs = true := rfl
private theorem dwMemA1 : dwSymA1.res.st.mem = [] := rfl
private theorem dwMemB1 : dwSymB1.res.st.mem = [] := rfl
private theorem dwMemC1 : dwSymC1.res.st.mem = [] := rfl
private theorem dwMemD1 : dwSymD1.res.st.mem = [] := rfl

/-- Digit loop 1 of `decode_wots` (`words 50..59`, exits at `word 60`): digit `j` of `x` (base `w`) is
    stored at `DIGITS[off + j]`, summed into `t4`, counted into `a6` when `= w - 2`, whose address goes to `a7`. -/
private theorem dw_loop1_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (w Lp off x : Nat) (hw2 : 2 ≤ w) (hw80 : w ≤ 80) (hoff : off + Lp ≤ 24) (hx : x < 2 ^ 64)
    (acc0 cnt0 init : Nat) :
    ∀ (rem k : Nat) (s : MachineState),
      k + rem = Lp → 1 ≤ rem →
      s.pc = base + BitVec.ofNat 64 (4 * 52) →
      s.getReg .x6 = ADDR_DIGITS + BitVec.ofNat 64 off →
      s.getReg .x28 = BitVec.ofNat 64 (x / w ^ k) →
      s.getReg .x10 = BitVec.ofNat 64 w →
      s.getReg .x12 = BitVec.ofNat 64 Lp →
      s.getReg .x15 = BitVec.ofNat 64 (w - 2) →
      s.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF (fun j => (x / w ^ j) % w) k) →
      s.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF (fun j => (x / w ^ j) % w) (w - 2) k) →
      s.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff (fun j => (x / w ^ j) % w) (w - 2) off init k) →
      s.getReg .x30 = BitVec.ofNat 64 k →
      ∃ (t : MachineState) (n : Nat),
        Steps image s n (n + 6 * rem) t ∧ 8 * rem ≤ n ∧ n ≤ 10 * rem ∧
        t.pc = base + BitVec.ofNat 64 (4 * 62) ∧
        t.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF (fun j => (x / w ^ j) % w) Lp) ∧
        t.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF (fun j => (x / w ^ j) % w) (w - 2) Lp) ∧
        t.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff (fun j => (x / w ^ j) % w) (w - 2) off init Lp) ∧
        (∀ j, k ≤ j → j < Lp → (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + j))).toNat = (x / w ^ j) % w) ∧
        (∀ idx < off + k, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) =
          s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx)) ∧
        RegsPreserved [.x28, .x14, .x16, .x17, .x29, .x30, .x31] s t ∧
        MemEqOutside decodeWotsMem s t := by
  have hw0 : 0 < w := by omega
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 52)) dwBlkA1 := CodeAt.sub hcode 52 3 (by decide)
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 56)) dwBlkB1 := CodeAt.sub hcode 56 1 (by decide)
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 57)) dwBlkC1 := CodeAt.sub hcode 57 2 (by decide)
  have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 59)) dwBlkD1 := CodeAt.sub hcode 59 3 (by decide)
  have hsb_code : decodeWotsCode[55]? = some 0x01f70023#32 := rfl
  intro rem
  induction rem with
  | zero => intro k s _ hpos; omega
  | succ rem ih =>
    intro k s hkr _ hpc hx6 hxr hx10 hxb hx15 hx29 hx16 hx17 hx30
    set g : Nat → Nat := fun j => (x / w ^ j) % w with hg
    have hwk64 : x / w ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    set d := (x / w ^ k) % w with hd
    have hd_lt : d < w := Nat.mod_lt _ hw0
    have hgk : g k = d := rfl
    -- A: remu t6; add t4; add a4
    have hstA := symRun_reloc dwSymA1 dwIndepA1 hsubA s hpc trivial
    set s1 := dwSymA1.res.st.toState s
      (dwSymA1.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 52) - 0x1000#64)) with hs1
    have hregs1 : RegsPreserved [.x14, .x29, .x31] s s1 := SymState.regsPreserved dwPresA1 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemA1 s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 55) := by
      simp only [hs1, SymState.toState_pc, dwSymA1.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 52)) 0xc#64
    have hrem_bv : rv64_remu (BitVec.ofNat 64 (x / w ^ k)) (BitVec.ofNat 64 w) = BitVec.ofNat 64 d :=
      rv64_remu_ofNat _ _ hwk64 hw0 (by omega)
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 d := by
      simp only [hs1, SymState.toState_getReg, dwSymA1.res, RegFile.get, E.eval, BinOp.eval, hxr, hx10, hrem_bv]
    have hsum1 : acc0 + sumDigF g (k + 1) = (acc0 + sumDigF g k) + d := by
      simp only [sumDigF, hgk]; omega
    have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF g (k + 1)) := by
      simp only [hs1, SymState.toState_getReg, dwSymA1.res, RegFile.get, E.eval, BinOp.eval, hxr, hx10, hx29,
        hrem_bv, bv_ofNat_add, hsum1]
    have hs1_x14 : s1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) := by
      simp only [hs1, SymState.toState_getReg, dwSymA1.res, RegFile.get, E.eval, BinOp.eval, hx6, hx30]
      rw [BitVec.add_assoc, bv_ofNat_add]
    -- sb t6, 0(a4)
    have hfetch_sb : fetch image s1 = some (.base (.SB .x14 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode 55 0x01f70023#32 hsb_code s1 hs1_pc, decode_sb_x14_x31_0]
    have hvalid_sb : accessValid (s1.getReg .x14 + signExtend12 0#12) 1 = true := by
      rw [hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact accessValid_digits_byte (by omega)
    have hstSb := Steps.of_sb hfetch_sb hvalid_sb
    set s2 := (s1.setByte (s1.getReg .x14 + signExtend12 0#12) ((s1.getReg .x31).truncate 8)).setPC
      (s1.pc + 4#64) with hs2
    have hregs2 : RegsPreserved [.x14, .x29, .x31] s s2 :=
      hregs1.trans ((setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem2_out : MemEqOutside decodeWotsMem s s2 := fun a ha => by
      have h1 := setByte_digits_wotsMem s1 (n := off + k) (by omega) ((s1.getReg .x31).truncate 8) a ha
      simp only [hs2, MachineState.getMem_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem1 a)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 56) := by
      simp only [hs2, pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hs2_byte_eq : (s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + k))).toNat = d := by
      simp only [hs2, getByte_setPC, hs1_x14, hs1_x31, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_eq, bv_truncate8_ofNat_toNat (by omega)]
    have hs2_byte_ne : ∀ idx < 24, idx ≠ off + k →
        s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      simp only [hs2, getByte_setPC, hs1_x14, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getByte_setByte_ne _ _ _ _ (digits_addr_ne hidx (by omega) hne)]
      unfold MachineState.getByte; rw [hmem1]
    have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 d := by
      rw [show s2.getReg .x31 = s1.getReg .x31 from rfl, hs1_x31]
    have hs2_x14 : s2.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) := by
      rw [show s2.getReg .x14 = s1.getReg .x14 from rfl, hs1_x14]
    have hs2_x15 : s2.getReg .x15 = BitVec.ofNat 64 (w - 2) := (hregs2 .x15 (by decide)).trans hx15
    have hs2_x16 : s2.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) k) := (hregs2 .x16 (by decide)).trans hx16
    have hs2_x17 : s2.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init k) :=
      (hregs2 .x17 (by decide)).trans hx17
    -- B (+ C): step-1 bookkeeping
    have hmid : ∃ (u : MachineState) (nBC : Nat), Steps image s2 nBC nBC u ∧ (nBC = 1 ∨ nBC = 3) ∧
        u.pc = base + BitVec.ofNat 64 (4 * 59) ∧
        u.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) (k + 1)) ∧
        u.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init (k + 1)) ∧
        RegsPreserved [.x16, .x17] s2 u ∧ (∀ a, u.getMem a = s2.getMem a) := by
      have hstB := symRun_reloc dwSymB1 dwIndepB1 hsubB s2 hs2_pc trivial
      set u1 := dwSymB1.res.st.toState s2
        (dwSymB1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 56) - 0x1000#64)) with hu1
      have hregsB : RegsPreserved [] s2 u1 := SymState.regsPreserved dwPresB1 s2 _
      have hmemB : ∀ a, u1.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemB1 s2 _
      by_cases hhit : d = w - 2
      · have hcmp : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = false := by rw [hhit]; simp
        have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 57) := by
          simp only [hu1, SymState.toState_pc, dwSymB1.res, E.eval, CmpOp.eval, hs2_x31, hs2_x15, hcmp,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 56)) 4#64
        have hstC := symRun_reloc dwSymC1 dwIndepC1 hsubC u1 hu1_pc trivial
        set u2 := dwSymC1.res.st.toState u1
          (dwSymC1.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 57) - 0x1000#64)) with hu2
        refine ⟨u2, 3, Steps.of_eq (hstB.trans hstC) rfl rfl, Or.inr rfl, ?_, ?_, ?_,
          hregsB.trans (SymState.regsPreserved dwPresC1 u1 _) (by simp) (fun _ h => h),
          fun a => (SymState.memEq_of_nil dwMemC1 u1 _ a).trans (hmemB a)⟩
        · simp only [hu2, SymState.toState_pc, dwSymC1.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 57)) 8#64
        · have h16 : u1.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) k) :=
            (hregsB .x16 (by simp)).trans hs2_x16
          simp only [hu2, SymState.toState_getReg, dwSymC1.res, RegFile.get, E.eval, BinOp.eval, h16]
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          congr 1; simp only [cntHitF, hgk, hhit, ↓reduceIte]; omega
        · have h14 : u1.getReg .x14 = ADDR_DIGITS + BitVec.ofNat 64 (off + k) :=
            (hregsB .x14 (by simp)).trans hs2_x14
          simp only [hu2, SymState.toState_getReg, dwSymC1.res, RegFile.get, E.eval, BinOp.eval, h14]
          simp only [lastHitOff, hgk, hhit, ↓reduceIte]
      · have hne64 : BitVec.ofNat 64 d ≠ BitVec.ofNat 64 (w - 2) := by
          intro h; apply hhit
          have := congrArg BitVec.toNat h
          rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        have hcmp : (BitVec.ofNat 64 d != BitVec.ofNat 64 (w - 2)) = true := bne_iff_ne.mpr hne64
        refine ⟨u1, 1, hstB, Or.inl rfl, ?_, ?_, ?_, hregsB.mono (by simp), hmemB⟩
        · simp only [hu1, SymState.toState_pc, dwSymB1.res, E.eval, CmpOp.eval, hs2_x31, hs2_x15, hcmp,
            ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 56)) 0xc#64
        · rw [hregsB .x16 (by simp), hs2_x16]; congr 2; simp only [cntHitF, hgk, hhit, ↓reduceIte]; omega
        · rw [hregsB .x17 (by simp), hs2_x17]; simp only [lastHitOff, hgk, hhit, ↓reduceIte]
    obtain ⟨u, nBC, hstBC, hnBC, hu_pc, hu_x16, hu_x17, hregsBC, hmemBC⟩ := hmid
    -- D: divu; addi t5; blt
    have hstD := symRun_reloc dwSymD1 dwIndepD1 hsubD u hu_pc trivial
    set s3 := dwSymD1.res.st.toState u
      (dwSymD1.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 59) - 0x1000#64)) with hs3
    have hregsU : RegsPreserved [.x14, .x16, .x17, .x29, .x31] s u :=
      hregs2.trans hregsBC (by decide) (by decide)
    have hregs3 : RegsPreserved [.x28, .x14, .x16, .x17, .x29, .x30, .x31] s s3 :=
      hregsU.trans (SymState.regsPreserved dwPresD1 u _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := fun a =>
      (SymState.memEq_of_nil dwMemD1 u _ a).trans (hmemBC a)
    have hmem3_out : MemEqOutside decodeWotsMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hu_xr : u.getReg .x28 = BitVec.ofNat 64 (x / w ^ k) := (hregsU .x28 (by decide)).trans hxr
    have hu_x10 : u.getReg .x10 = BitVec.ofNat 64 w := (hregsU .x10 (by decide)).trans hx10
    have hu_xb : u.getReg .x12 = BitVec.ofNat 64 Lp := (hregsU .x12 (by decide)).trans hxb
    have hu_x30 : u.getReg .x30 = BitVec.ofNat 64 k := (hregsU .x30 (by decide)).trans hx30
    have hs3_xr : s3.getReg .x28 = BitVec.ofNat 64 (x / w ^ (k + 1)) := by
      simp only [hs3, SymState.toState_getReg, dwSymD1.res, RegFile.get, E.eval, BinOp.eval, hu_xr, hu_x10]
      rw [rv64_divu_ofNat _ _ hwk64 hw0 (by omega), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
    have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 (k + 1) := by
      simp only [hs3, SymState.toState_getReg, dwSymD1.res, RegFile.get, E.eval, BinOp.eval, hu_x30, hk_add]
    have hpD : RegsPreserved [.x28, .x30] u s3 := SymState.regsPreserved dwPresD1 u _
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (acc0 + sumDigF g (k + 1)) := by
      rw [hpD .x29 (by decide), hregsBC .x29 (by decide)]; exact hs1_x29
    have hs3_x16 : s3.getReg .x16 = BitVec.ofNat 64 (cnt0 + cntHitF g (w - 2) (k + 1)) := by
      rw [hpD .x16 (by decide)]; exact hu_x16
    have hs3_x17 : s3.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff g (w - 2) off init (k + 1)) := by
      rw [hpD .x17 (by decide)]; exact hu_x17
    have hbr : BitVec.slt (BitVec.ofNat 64 (k + 1)) (BitVec.ofNat 64 Lp) = decide (k + 1 < Lp) :=
      bv_ofNat_slt (by omega) (by omega)
    have hst_iter : Steps image s (7 + nBC) (7 + nBC + 6) s3 :=
      Steps.of_eq (((hstA.trans hstSb).trans hstBC).trans hstD) (by simp only [dwSymA1.res, dwSymD1.res] <;> omega)
        (by simp only [dwSymA1.res, dwSymD1.res] <;> omega)
    have hbyte_k : (s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 (off + k))).toNat = d := by
      unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_eq
    have hbyte_ne : ∀ idx < 24, idx ≠ off + k →
        s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 idx) := by
      intro idx hidx hne
      unfold MachineState.getByte; rw [hmem3_eq]; exact hs2_byte_ne idx hidx hne
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 62) := by
        simp only [hs3, SymState.toState_pc, dwSymD1.res, E.eval, BinOp.eval, CmpOp.eval, hu_x30, hu_xb, hk_add,
          hbr, show ¬ (k + 1 < Lp) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 59)) 0xc#64
      have hkL : k + 1 = Lp := by omega
      refine ⟨s3, 7 + nBC, by simpa using hst_iter, by omega, by omega, hs3_pc,
        by rw [hs3_x29, hkL], by rw [hs3_x16, hkL], by rw [hs3_x17, hkL], ?_, ?_, hregs3, hmem3_out⟩
      · intro j hj1 hj2
        have hjk : j = k := by omega
        subst hjk; exact hbyte_k
      · intro idx hidx; exact hbyte_ne idx (by omega) (by omega)
    | succ rem' =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 52) := by
        simp only [hs3, SymState.toState_pc, dwSymD1.res, E.eval, BinOp.eval, CmpOp.eval, hu_x30, hu_xb, hk_add,
          hbr, show k + 1 < Lp by omega, decide_true, ↓reduceIte]
        simpa using bv_reloc_pc base (BitVec.ofNat 64 (4 * 59)) 0xffffffffffffffe4#64
      obtain ⟨t, n', hstTail, hn1, hn2, htpc, htx29, htx16, htx17, htbytes, htprev, hrtail, hmtail⟩ :=
        ih (k + 1) s3 (by omega) (by omega) hs3_pc
          ((hregs3 .x6 (by decide)).trans hx6) hs3_xr
          ((hregs3 .x10 (by decide)).trans hx10) ((hregs3 .x12 (by decide)).trans hxb)
          ((hregs3 .x15 (by decide)).trans hx15) hs3_x29 hs3_x16 hs3_x17 hs3_x30
      refine ⟨t, (7 + nBC) + n', Steps.of_eq (hst_iter.trans hstTail) rfl (by omega), by omega, by omega,
        htpc, htx29, htx16, htx17, ?_, ?_, hregs3.trans hrtail (fun _ h => h) (fun _ h => h), hmem3_out.trans hmtail⟩
      · intro j hj1 hj2
        rcases Nat.eq_or_lt_of_le hj1 with hjk | hjk
        · subst hjk
          rw [htprev (off + k) (by omega)]; exact hbyte_k
        · exact htbytes j (by omega) hj2
      · intro idx hidx
        rw [htprev idx (by omega)]
        exact hbyte_ne idx (by omega) (by omega)


/-! ### 5.4 Head, tail and the top-level `decodeWots_spec` -/

private def dwBlkT0 : List (BitVec 32) := (decodeWotsCode.drop 0).take 9
private def dwBlkT1 : List (BitVec 32) := (decodeWotsCode.drop 9).take 5
private def dwBlkT2 : List (BitVec 32) := (decodeWotsCode.drop 14).take 1
private def dwBlkT3 : List (BitVec 32) := (decodeWotsCode.drop 15).take 2
private def dwBlkT4 : List (BitVec 32) := (decodeWotsCode.drop 17).take 5
private def dwBlkR1 : List (BitVec 32) := (decodeWotsCode.drop 22).take 2
private def dwBlkR2 : List (BitVec 32) := (decodeWotsCode.drop 24).take 1
private def dwBlkR3 : List (BitVec 32) := (decodeWotsCode.drop 25).take 2
private def dwBlkT5 : List (BitVec 32) := (decodeWotsCode.drop 27).take 13
private def dwBlkMid : List (BitVec 32) := (decodeWotsCode.drop 50).take 2
private def dwBlkK1 : List (BitVec 32) := (decodeWotsCode.drop 62).take 1
private def dwBlkK2 : List (BitVec 32) := (decodeWotsCode.drop 63).take 2
private def dwBlkOk : List (BitVec 32) := (decodeWotsCode.drop 65).take 4
private def dwBlkFail : List (BitVec 32) := (decodeWotsCode.drop 70).take 1
shrincs_block dwSymT0 := symRun {} dwBlkT0 0x1000#64 12
shrincs_block dwSymT1 := symRun {} dwBlkT1 0x1000#64 8
shrincs_block dwSymT2 := symRun {} dwBlkT2 0x1000#64 4
shrincs_block dwSymT3 := symRun {} dwBlkT3 0x1000#64 4
shrincs_block dwSymT4 := symRun {} dwBlkT4 0x1000#64 8
shrincs_block dwSymR1 := symRun {} dwBlkR1 0x1000#64 4
shrincs_block dwSymR2 := symRun {} dwBlkR2 0x1000#64 4
shrincs_block dwSymR3 := symRun {} dwBlkR3 0x1000#64 4
shrincs_block dwSymT5 := symRun {} dwBlkT5 0x1000#64 16
shrincs_block dwSymMid := symRun {} dwBlkMid 0x1000#64 4
shrincs_block dwSymK1 := symRun {} dwBlkK1 0x1000#64 4
shrincs_block dwSymK2 := symRun {} dwBlkK2 0x1000#64 4
shrincs_block dwSymOk := symRun {} dwBlkOk 0x1000#64 6
shrincs_block dwSymFail := symRun {} dwBlkFail 0x1000#64 4
private theorem dwIndepT0 : allPcIndep dwBlkT0 = true := rfl
private theorem dwIndepT1 : allPcIndep dwBlkT1 = true := rfl
private theorem dwIndepT2 : allPcIndep dwBlkT2 = true := rfl
private theorem dwIndepT3 : allPcIndep dwBlkT3 = true := rfl
private theorem dwIndepT4 : allPcIndep dwBlkT4 = true := rfl
private theorem dwIndepR1 : allPcIndep dwBlkR1 = true := rfl
private theorem dwIndepR2 : allPcIndep dwBlkR2 = true := rfl
private theorem dwIndepR3 : allPcIndep dwBlkR3 = true := rfl
private theorem dwIndepT5 : allPcIndep dwBlkT5 = true := rfl
private theorem dwIndepMid : allPcIndep dwBlkMid = true := rfl
private theorem dwIndepK1 : allPcIndep dwBlkK1 = true := rfl
private theorem dwIndepK2 : allPcIndep dwBlkK2 = true := rfl
private theorem dwIndepOk : allPcIndep dwBlkOk = true := rfl
private theorem dwIndepFail : allPcIndep dwBlkFail = true := rfl
private theorem dwPresT0 : regFilePreserved [.x5, .x6, .x7, .x29] dwSymT0.res.st.regs = true := rfl
private theorem dwPresT1 : regFilePreserved [.x28, .x30, .x31] dwSymT1.res.st.regs = true := rfl
private theorem dwPresT2 : regFilePreserved [] dwSymT2.res.st.regs = true := rfl
private theorem dwPresT3 : regFilePreserved [.x31] dwSymT3.res.st.regs = true := rfl
private theorem dwPresT4 : regFilePreserved [.x28, .x29, .x31] dwSymT4.res.st.regs = true := rfl
private theorem dwPresR1 : regFilePreserved [.x28] dwSymR1.res.st.regs = true := rfl
private theorem dwPresR2 : regFilePreserved [.x28] dwSymR2.res.st.regs = true := rfl
private theorem dwPresR3 : regFilePreserved [.x30] dwSymR3.res.st.regs = true := rfl
private theorem dwPresT5 : regFilePreserved [.x6, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x29, .x30]
    dwSymT5.res.st.regs = true := rfl
private theorem dwPresMid : regFilePreserved [.x6, .x30] dwSymMid.res.st.regs = true := rfl
private theorem dwPresK1 : regFilePreserved [] dwSymK1.res.st.regs = true := rfl
private theorem dwPresK2 : regFilePreserved [.x5] dwSymK2.res.st.regs = true := rfl
private theorem dwPresOk : regFilePreserved [.x6, .x10, .x11] dwSymOk.res.st.regs = true := rfl
private theorem dwPresFail : regFilePreserved [.x10] dwSymFail.res.st.regs = true := rfl
private theorem dwMemT0 : dwSymT0.res.st.mem = [] := rfl
private theorem dwMemT1 : dwSymT1.res.st.mem = [] := rfl
private theorem dwMemT2 : dwSymT2.res.st.mem = [] := rfl
private theorem dwMemT3 : dwSymT3.res.st.mem = [] := rfl
private theorem dwMemT4 : dwSymT4.res.st.mem = [] := rfl
private theorem dwMemR1 : dwSymR1.res.st.mem = [] := rfl
private theorem dwMemR2 : dwSymR2.res.st.mem = [] := rfl
private theorem dwMemR3 : dwSymR3.res.st.mem = [] := rfl
private theorem dwMemT5 : dwSymT5.res.st.mem = [] := rfl
private theorem dwMemMid : dwSymMid.res.st.mem = [] := rfl
private theorem dwMemK1 : dwSymK1.res.st.mem = [] := rfl
private theorem dwMemK2 : dwSymK2.res.st.mem = [] := rfl
private theorem dwMemOk : dwSymOk.res.st.mem = [] := rfl
private theorem dwMemFail : dwSymFail.res.st.mem = [] := rfl

/-- Per-layer constants used by `decode_wots` (`l < 4`). -/
private theorem dw_layer_facts (l : Nat) (hl : l < 4) :
    2 ≤ htW l ∧ htW l ≤ 80 ∧ htL l = htL0 l + htL1 l ∧ htL0 l ≤ 12 ∧ htL1 l ≤ 12 ∧ 1 ≤ htL0 l ∧
    1 ≤ htL1 l ∧ 0 < htW1 l ∧ htW1 l < 2 ^ 62 ∧ 489 * htW1 l / 2 ^ 64 ≤ 35 ∧ 489 * htW1 l < 2 ^ 72 ∧
    htW0 l ≤ 2 ^ 64 ∧ htV l < 2 ^ 64 ∧ htL l ≤ 24 := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [htW, htL, htL0, htL1, htW0, htW1, htV] <;> decide

private theorem htp_addr (l k : Nat) (hl : l < 4) (hk : k < 128) :
    (BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k) = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show ADDR_HT_PARAMS.toNat = 11264 from rfl]
  omega

private theorem htp_addr' (l k : Nat) (hl : l < 4) (hk : k < 128) :
    (BitVec.ofNat 64 l <<< 7) + 11264#64 + BitVec.ofNat 64 k = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k := by
  rw [BitVec.add_assoc, bv_ofNat_add]; exact htp_addr l k hl hk

private theorem htp_valid (l k : Nat) (hl : l < 4) (hk : k < 128) (hk8 : k % 8 = 0) :
    accessValid ((BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k)) 8 = true := by
  have h : ((BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k)).toNat = 11264 + 128 * l + k := by
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  exact accessValid_of_nat _ 8 (by rw [h]; unfold MEMORY_BYTES; omega) (by rw [h]; omega)

/-- The 72-bit limit test `w1' < 489·W1` as the machine performs it (`hi8` vs `LIMHI`, then `lo` vs `LIMLO`). -/
private theorem dw_hit_iff (W1 lo hi : Nat) (hlo : lo < 2 ^ 64) :
    (hi < 489 * W1 / 2 ^ 64 ∨ (hi = 489 * W1 / 2 ^ 64 ∧ lo < (489 * W1) % 2 ^ 64)) ↔
      lo + 2 ^ 64 * hi < 489 * W1 := by omega

/-- `2^64 mod W1` folding: `(lo mod W1 + hi·(2^64 mod W1)) ≡ lo + 2^64·hi`. -/
private theorem dw_x1 (W1 lo hi : Nat) (hW1 : 0 < W1) (hW1' : W1 ≤ 2 ^ 64) :
    (lo % W1 + hi * ((2 ^ 64 - W1) % W1)) % W1 = (lo + 2 ^ 64 * hi) % W1 := by
  have h2 : (2 ^ 64 - W1) % W1 = 2 ^ 64 % W1 := by
    conv_rhs => rw [show 2 ^ 64 = (2 ^ 64 - W1) + W1 by omega]
    rw [Nat.add_mod_right]
  rw [h2, Nat.mul_comm (2 ^ 64) hi]
  exact (Nat.mod_modEq lo W1).add ((Nat.mod_modEq (2 ^ 64) W1).mul_left hi)

private theorem hWotsW1_toNat (ans : BitVec 256) :
    (hWotsW1 ans).toNat = (ans.extractLsb' 64 64).toNat + 2 ^ 64 * ((ans.extractLsb' 128 64).toNat % 256) := by
  simp only [hWotsW1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show ans.toNat / 2 ^ 128 = ans.toNat / 2 ^ 64 / 2 ^ 64 by rw [Nat.div_div_eq_div_mul]; norm_num]
  generalize ans.toNat / 2 ^ 64 = X
  omega

private theorem dw_fail_tail {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 70)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 70)) dwBlkFail := CodeAt.sub hcode 70 1 (by decide)
  have hst := symRun_reloc dwSymFail dwIndepFail hsub s hpc trivial
  set u := dwSymFail.res.st.toState s
    (dwSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 70) - 0x1000#64)) with hu
  have hregs : RegsPreserved [.x10] s u := SymState.regsPreserved dwPresFail s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 71) := by
    simp only [hu, SymState.toState_pc, dwSymFail.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 70)) 4#64
  have hret := Steps.of_ret hcode 71 rfl u hupc
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; simp [hu, dwSymFail.res, RegFile.get, E.eval]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil dwMemFail s _ a

/-- The `hi8`-step conditional-subtract reduction `dw_red` (words `22..26`): from `t3 = acc < W1`,
    `t6 = R < W1`, `t4 = W1`, `t5 = r ≥ 1`, reaches `dw_red_done` with `t3 = (acc + r·R) mod W1`. -/
private theorem dw_red_loop {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode) (W1 R : Nat) (hW1 : 0 < W1) (hW1lt : W1 < 2 ^ 62) (hR : R < W1) :
    ∀ (r acc : Nat) (s : MachineState), 1 ≤ r → r < 2 ^ 63 → acc < W1 →
      s.pc = base + BitVec.ofNat 64 (4 * 22) →
      s.getReg .x28 = BitVec.ofNat 64 acc → s.getReg .x29 = BitVec.ofNat 64 W1 →
      s.getReg .x31 = BitVec.ofNat 64 R → s.getReg .x30 = BitVec.ofNat 64 r →
      ∃ (t : MachineState) (n : Nat), Steps image s n n t ∧ n ≤ 5 * r ∧
        t.pc = base + BitVec.ofNat 64 (4 * 27) ∧
        t.getReg .x28 = BitVec.ofNat 64 ((acc + r * R) % W1) ∧
        RegsPreserved [.x28, .x30] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hsubR1 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) dwBlkR1 := CodeAt.sub hcode 22 2 (by decide)
  have hsubR2 : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) dwBlkR2 := CodeAt.sub hcode 24 1 (by decide)
  have hsubR3 : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) dwBlkR3 := CodeAt.sub hcode 25 2 (by decide)
  intro r
  induction r with
  | zero => intro acc s h; omega
  | succ r ih =>
    intro acc s _ hr63 hacc hpc h28 h29 h31 h30
    -- R1 (`add t3, t3, t6; bltu t3, t4, dw_red_ns`)
    have hst1 := symRun_reloc dwSymR1 dwIndepR1 hsubR1 s hpc trivial
    set s1 := dwSymR1.res.st.toState s (dwSymR1.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
      with hs1
    have hr1 : RegsPreserved [.x28] s s1 := SymState.regsPreserved dwPresR1 s _
    have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemR1 s _
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (acc + R) := by
      simp only [hs1, SymState.toState_getReg, dwSymR1.res, RegFile.get, E.eval, BinOp.eval, h28, h31, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (acc + R)) (BitVec.ofNat 64 W1) = decide (acc + R < W1) := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hmid : ∃ (u : MachineState) (k : Nat), Steps image s k k u ∧ k ≤ 3 ∧
        u.pc = base + BitVec.ofNat 64 (4 * 25) ∧
        u.getReg .x28 = BitVec.ofNat 64 ((acc + R) % W1) ∧ RegsPreserved [.x28] s u ∧
        (∀ a, u.getMem a = s.getMem a) := by
      by_cases hlt : acc + R < W1
      · have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 25) := by
          simp only [hs1, SymState.toState_pc, dwSymR1.res, E.eval, CmpOp.eval, BinOp.eval, h28, h31, h29,
            bv_ofNat_add, hult, hlt, decide_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 22)) 0xc#64
          rwa [show BitVec.ofNat 64 (4 * 22) + 0xc#64 = BitVec.ofNat 64 (4 * 25) by decide] at hrel
        exact ⟨s1, 2, hst1, by decide, hs1pc, by rw [hs1_28, Nat.mod_eq_of_lt hlt], hr1, hm1⟩
      · have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 24) := by
          simp only [hs1, SymState.toState_pc, dwSymR1.res, E.eval, CmpOp.eval, BinOp.eval, h28, h31, h29,
            bv_ofNat_add, hult, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 22)) 0x8#64
          rwa [show BitVec.ofNat 64 (4 * 22) + 0x8#64 = BitVec.ofNat 64 (4 * 24) by decide] at hrel
        have hst2 := symRun_reloc dwSymR2 dwIndepR2 hsubR2 s1 hs1pc trivial
        set s2 := dwSymR2.res.st.toState s1
          (dwSymR2.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 24) - 0x1000#64)) with hs2
        have hr2 : RegsPreserved [.x28] s1 s2 := SymState.regsPreserved dwPresR2 s1 _
        have hm2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil dwMemR2 s1 _
        have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 W1 := (hr1 .x29 (by decide)).trans h29
        have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 25) := by
          simp only [hs2, SymState.toState_pc, dwSymR2.res, E.eval]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) 0x4#64
          rwa [show BitVec.ofNat 64 (4 * 24) + 0x4#64 = BitVec.ofNat 64 (4 * 25) by decide] at hrel
        have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 ((acc + R) % W1) := by
          simp only [hs2, SymState.toState_getReg, dwSymR2.res, RegFile.get, E.eval, BinOp.eval, hs1_28, hs1_29]
          rw [bv_ofNat_sub (by omega) (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        exact ⟨s2, 3, Steps.of_eq (hst1.trans hst2) rfl rfl, le_rfl, hs2pc, hs2_28,
          hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun a => (hm2 a).trans (hm1 a)⟩
    obtain ⟨u, k, hstU, hk3, hupc, hu28, hrU, hmU⟩ := hmid
    -- R3 (`addi t5, t5, -1; bnez t5, dw_red`)
    have hst3 := symRun_reloc dwSymR3 dwIndepR3 hsubR3 u hupc trivial
    set u3 := dwSymR3.res.st.toState u (dwSymR3.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
      with hu3
    have hr3 : RegsPreserved [.x30] u u3 := SymState.regsPreserved dwPresR3 u _
    have hm3 : ∀ a, u3.getMem a = u.getMem a := SymState.memEq_of_nil dwMemR3 u _
    have hu_30 : u.getReg .x30 = BitVec.ofNat 64 (r + 1) := (hrU .x30 (by decide)).trans h30
    have hdec : BitVec.ofNat 64 (r + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 r := bv_ofNat_add_neg1 (by omega)
    have hu3_30 : u3.getReg .x30 = BitVec.ofNat 64 r := by
      simp only [hu3, SymState.toState_getReg, dwSymR3.res, RegFile.get, E.eval, BinOp.eval, hu_30, hdec]
    have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 ((acc + R) % W1) := (hr3 .x28 (by decide)).trans hu28
    have hrAll : RegsPreserved [.x28, .x30] s u3 := hrU.trans hr3 (by decide) (by decide)
    cases r with
    | zero =>
      have hpc3 : u3.pc = base + BitVec.ofNat 64 (4 * 27) := by
        simp only [hu3, SymState.toState_pc, dwSymR3.res, E.eval, CmpOp.eval, BinOp.eval, hu_30, hdec]
        simp only [show (BitVec.ofNat 64 0 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) 0x8#64
        rwa [show BitVec.ofNat 64 (4 * 25) + 0x8#64 = BitVec.ofNat 64 (4 * 27) by decide] at hrel
      refine ⟨u3, k + 2, Steps.of_eq (hstU.trans hst3) rfl rfl, by omega, hpc3, by rw [hu3_28]; simp, hrAll,
        fun a => (hm3 a).trans (hmU a)⟩
    | succ r' =>
      have hne0 : (BitVec.ofNat 64 (r' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro h
        have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
      have hpc3 : u3.pc = base + BitVec.ofNat 64 (4 * 22) := by
        simp only [hu3, SymState.toState_pc, dwSymR3.res, E.eval, CmpOp.eval, BinOp.eval, hu_30, hdec, hne0,
          ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) 0xfffffffffffffff4#64
        rwa [show BitVec.ofNat 64 (4 * 25) + 0xfffffffffffffff4#64 = BitVec.ofNat 64 (4 * 22) by decide] at hrel
      obtain ⟨t, n, hst, hn, htpc, ht28, hrt, hmt⟩ :=
        ih ((acc + R) % W1) u3 (by omega) (by omega) (Nat.mod_lt _ hW1) hpc3 hu3_28
          (by rw [hr3 .x29 (by decide), hrU .x29 (by decide), h29])
          (by rw [hr3 .x31 (by decide), hrU .x31 (by decide), h31]) hu3_30
      refine ⟨t, k + 2 + n, Steps.of_eq ((hstU.trans hst3).trans hst) rfl rfl, by omega, htpc, ?_,
        hrAll.trans hrt (fun _ h => h) (fun _ h => h), fun a => (hmt a).trans ((hm3 a).trans (hmU a))⟩
      rw [ht28, Nat.mod_add_mod]
      congr 2
      ring

private theorem decodeHWots_eq (l : Nat) (ans : BitVec 256) :
    decodeHWots l ans =
      if (hWotsW0 ans).toNat < htW0 l ∧ (hWotsW1 ans).toNat < 489 * htW1 l then
        (if wotsSum (unrankWots l (hWotsW0 ans).toNat ((hWotsW1 ans).toNat % htW1 l)) = htV l ∧
            wotsStep1Count l (unrankWots l (hWotsW0 ans).toNat ((hWotsW1 ans).toNat % htW1 l)) ≤ 1 then
          some (unrankWots l (hWotsW0 ans).toNat ((hWotsW1 ans).toNat % htW1 l)) else none)
      else none := by
  unfold decodeHWots Security.WaveD.HitMult.decodeWotsHit Security.WaveD.HitMult.decodeHit WOTS_HIT_K
  by_cases hc : (hWotsW0 ans).toNat < htW0 l ∧ (hWotsW1 ans).toNat < 489 * htW1 l
  · simp only [hc, and_self, ↓reduceIte]
  · simp only [hc, ↓reduceIte]

/-- Post-condition of `decode_wots`. -/
def DwPost (l : Nat) (ans : BitVec 256) (s t : MachineState) : Prop :=
  t.pc = s.getReg .x1 &&& ~~~1#64 ∧
  (∀ v, decodeHWots l ans = some v →
    t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 (Scheme.step1Idx l v) ∧
    ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) ∧
  (decodeHWots l ans = none → t.getReg .x10 = 0#64) ∧
  RegsPreserved decodeWotsClob s t ∧ MemEqOutside decodeWotsMem s t

private theorem dw_fail_path {image : Image} {base : Word} (hcode : CodeAt image base decodeWotsCode)
    (l : Nat) (ans : BitVec 256) (s u : MachineState) (n c : Nat) (hst : Steps image s n c u)
    (hupc : u.pc = base + BitVec.ofNat 64 (4 * 70)) (hregs : RegsPreserved decodeWotsClob s u)
    (hmem : MemEqOutside decodeWotsMem s u) (hnone : decodeHWots l ans = none) :
    ∃ t, Steps image s (n + 2) (c + 2) t ∧ DwPost l ans s t := by
  obtain ⟨t, hst2, htpc, htx10, hr2, hm2⟩ := dw_fail_tail hcode u hupc
  refine ⟨t, hst.trans hst2, ?_⟩
  unfold DwPost
  refine ⟨by rw [htpc, hregs .x1 (by decide)], (fun v hv => by rw [hnone] at hv; cases hv), fun _ => htx10,
    hregs.trans hr2 (fun _ h => h) (by decide), fun a ha => (hm2 a).trans (hmem a ha)⟩

private theorem digits_off_sub (n : Nat) (hn : n < 24) :
    ADDR_DIGITS + BitVec.ofNat 64 n + 18446744073709546752#64 = BitVec.ofNat 64 n := by
  have h1 : (18446744073709546752#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 4864) := by decide
  rw [show ADDR_DIGITS = BitVec.ofNat 64 4864 from rfl, bv_ofNat_add, h1,
    bv_ofNat_add_neg_nat (by omega) (by omega), Nat.add_sub_cancel_left]

set_option maxHeartbeats 1000000 in
/-- SIGN-CAP cycle fact: the reduction (`5` cycles per `hi8 ≤ ⌊489 W1 / 2^64⌋` step) plus the two digit loops
    (`16` cycles per digit) fit `495` cycles on every layer (`175 + 320` on layers `0, 1`, `120 + 352` on `2, 3`). -/
private theorem dw_cyc_fact (l : Nat) (hl : l < 4) : 5 * (489 * htW1 l / 2 ^ 64) + 16 * htL l ≤ 495 := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [htW, htL, htL0, htL1, htW1] <;> decide

/-- **`decode_wots` spec** (`72` insns): for layer `l < 4`, with `HT_PARAMS` initialised and the `H_wots`
    answer `ans` at `HOUT`, returns `a0 = 1`, `a1 = step1Idx l v` and the digits of `v` at `DIGITS` iff
    `decodeHWots l ans = some v` (`489 / 2^136` hit on the 72-bit `w1'`), else `a0 = 0`. `≤ 460` steps,
    `≤ 546` cycles (the `w1' mod W1` reduction runs `hi8 ≤ LIMHI` conditional-subtract steps; `5 LIMHI + 16 L ≤ 495`
    on every layer, `dw_cyc_fact`). -/
def decodeWotsCycles (l : Nat) : Nat := 51 + 5 * (489 * htW1 l / 2 ^ 64) + 16 * htL l

theorem decodeWotsCycles_le (l : Nat) (hl : l < 4) : decodeWotsCycles l ≤ 546 := by
  unfold decodeWotsCycles
  have := dw_cyc_fact l hl
  omega

theorem decodeWots_spec_tight {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (l : Nat) (hl : l < 4) (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (htab : TablesAndCtrs.HtParamsTableAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ (t : MachineState) (n c : Nat), Steps image s n c t ∧ n ≤ 460 ∧ c ≤ decodeWotsCycles l ∧ DwPost l ans s t := by
  have hcycle : decodeWotsCycles l = 51 + 5 * (489 * htW1 l / 2 ^ 64) + 16 * htL l := rfl
  have hcycle_ge : 51 ≤ decodeWotsCycles l := by unfold decodeWotsCycles; omega
  obtain ⟨hw2, hw80, hL, hL0, hL1, hL0p, hL1p, hW1p, hW1lt, hLH, hW1b, hW0le, hV, hL24⟩ := dw_layer_facts l hl
  have hW0lt : htW0 l < 2 ^ 64 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp only [htW0, htW, htL0, htL] <;> norm_num
  have htabl := htab l hl
  simp only at htabl
  obtain ⟨_, tL, tW, tV, tLL, tLH, tW0, tW1, _, _, _, _⟩ := htabl
  set w := htW l with hwdef
  set W1 := htW1 l with hW1def
  set w0 := (ans.extractLsb' 0 64).toNat with hw0def
  set lo := (ans.extractLsb' 64 64).toNat with hlodef
  set hi := (ans.extractLsb' 128 64).toNat % 256 with hidef
  have hw0lt : w0 < 2 ^ 64 := (ans.extractLsb' 0 64).isLt
  have hlolt : lo < 2 ^ 64 := (ans.extractLsb' 64 64).isLt
  have hhilt : hi < 256 := Nat.mod_lt _ (by decide)
  have hW0toNat : (hWotsW0 ans).toNat = w0 := rfl
  have hW1toNat : (hWotsW1 ans).toNat = lo + 2 ^ 64 * hi := hWotsW1_toNat ans
  -- memory facts in the symbolic executor's address form
  set X5 := (BitVec.ofNat 64 l <<< 7) + 11264#64 with hX5
  have mW0 : s.getMem ((BitVec.ofNat 64 l <<< 7) + 11312#64) = BitVec.ofNat 64 (htW0 l) := by
    rw [show (11312#64 : Word) = BitVec.ofNat 64 (11264 + 48) from rfl, htp_addr l 48 hl (by decide)]; exact tW0
  have mW1 : s.getMem (X5 + 56#64) = BitVec.ofNat 64 W1 := by rw [hX5, htp_addr' l 56 hl (by decide)]; exact tW1
  have mLL : s.getMem (X5 + 32#64) = BitVec.ofNat 64 ((489 * W1) % 2 ^ 64) := by
    rw [hX5, htp_addr' l 32 hl (by decide), tLL]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, WOTS_HIT_K, Nat.mod_mod]
  have mLH : s.getMem (X5 + 40#64) = BitVec.ofNat 64 (489 * W1 / 2 ^ 64) := by
    rw [hX5, htp_addr' l 40 hl (by decide)]; exact tLH
  have mW : s.getMem (X5 + 16#64) = BitVec.ofNat 64 w := by rw [hX5, htp_addr' l 16 hl (by decide)]; exact tW
  have mL : s.getMem (X5 + 8#64) = BitVec.ofNat 64 (htL l) := by rw [hX5, htp_addr' l 8 hl (by decide)]; exact tL
  have mV : s.getMem (X5 + 24#64) = BitVec.ofNat 64 (htV l) := by rw [hX5, htp_addr' l 24 hl (by decide)]; exact tV
  have hm0' : s.getMem 4608#64 = ans.extractLsb' 0 64 := hm0
  have hm8' : s.getMem 4616#64 = ans.extractLsb' 64 64 := hm8
  have hm16' : s.getMem 4624#64 = ans.extractLsb' 128 64 := hm16
  have vX5 : ∀ k, k < 128 → k % 8 = 0 → accessValid (X5 + BitVec.ofNat 64 k) 8 = true := fun k hk hk8 => by
    rw [hX5, BitVec.add_assoc, bv_ofNat_add]; exact htp_valid l k hl hk hk8
  -- T0
  have hsubT0 : CodeAt image base dwBlkT0 := by
    have := CodeAt.sub hcode 0 9 (by decide); simpa [dwBlkT0] using this
  have hoblT0 : dwSymT0.res.obligs s := by
    simp only [Result.obligs, dwSymT0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0]
    exact htp_valid l 48 hl (by decide) (by decide)
  have hst0 := symRun_reloc dwSymT0 dwIndepT0 hsubT0 s hpc hoblT0
  set s1 := dwSymT0.res.st.toState s (dwSymT0.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hr1 : RegsPreserved [.x5, .x6, .x7, .x29] s s1 := SymState.regsPreserved dwPresT0 s _
  have hm1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil dwMemT0 s _
  have h7sh : (7#64 : Word).toNat % 64 = 7 := rfl
  have hs1_x5 : s1.getReg .x5 = X5 := by
    simp only [hs1, SymState.toState_getReg, dwSymT0.res, RegFile.get, E.eval, BinOp.eval, ha0, h7sh]
    exact hX5.symm
  have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 w0 := by
    simp only [hs1, SymState.toState_getReg, dwSymT0.res, RegFile.get, E.eval, hm0']
    rw [hw0def, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hgeu0 : (!BitVec.ult (BitVec.ofNat 64 w0) (BitVec.ofNat 64 (htW0 l))) = decide (¬ w0 < htW0 l) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt hw0lt, bv_ofNat_toNat_of_lt hW0lt]
    rw [decide_not]
  have hs1_pc : s1.pc = if w0 < htW0 l then base + BitVec.ofNat 64 (4 * 9) else base + BitVec.ofNat 64 (4 * 70) := by
    simp only [hs1, SymState.toState_pc, dwSymT0.res, E.eval, CmpOp.eval, BinOp.eval, ha0, h7sh, mW0, hm0']
    rw [show ans.extractLsb' 0 64 = BitVec.ofNat 64 w0 by rw [hw0def, BitVec.ofNat_toNat, BitVec.setWidth_eq], hgeu0]
    by_cases h : w0 < htW0 l
    · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 9))
    · simp only [h, not_false_eq_true, decide_true, ↓reduceIte]
      exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 70))
  by_cases hA : w0 < htW0 l
  swap
  · -- reject: w0 ≥ W0
    have hnone : decodeHWots l ans = none := by
      rw [decodeHWots_eq, if_neg (by rw [hW0toNat]; exact fun h => hA h.1)]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s s1 _ _ hst0 (by rw [hs1_pc, if_neg hA])
      (hr1.mono (by decide)) (fun a _ => hm1 a) hnone
    exact ⟨t, _, _, hst, by simp only [dwSymT0.res]; omega, by simp only [dwSymT0.res]; omega, hpost⟩
  -- T1 (words 9..13): t3 = lo, t5 = hi8, t6 = LIMHI; `bltu t5, t6, dw_lim_ok`
  have hs1_pc' : s1.pc = base + BitVec.ofNat 64 (4 * 9) := by rw [hs1_pc, if_pos hA]
  have hsubT1 : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) dwBlkT1 := CodeAt.sub hcode 9 5 (by decide)
  have hs1_x6 : s1.getReg .x6 = 4608#64 := by
    simp only [hs1, SymState.toState_getReg, dwSymT0.res, RegFile.get, E.eval]
  have hoblT1 : dwSymT1.res.obligs s1 := by
    simp only [Result.obligs, dwSymT1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs1_x5, hs1_x6]
    exact ⟨vX5 40 (by decide) (by decide), by decide, by decide⟩
  have hst1 := symRun_reloc dwSymT1 dwIndepT1 hsubT1 s1 hs1_pc' hoblT1
  set s2 := dwSymT1.res.st.toState s1 (dwSymT1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64)) with hs2
  have hr2 : RegsPreserved [.x28, .x30, .x31] s1 s2 := SymState.regsPreserved dwPresT1 s1 _
  have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwMemT1 s1 _ a).trans (hm1 a)
  have hlo_bv : ans.extractLsb' 64 64 = BitVec.ofNat 64 lo := by rw [hlodef, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hand : ∀ x : Word, (x &&& 255#64).toNat = x.toNat % 256 := fun x => by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have hhi_bv : ans.extractLsb' 128 64 &&& 255#64 = BitVec.ofNat 64 hi := by
    apply BitVec.eq_of_toNat_eq
    rw [hand, bv_ofNat_toNat_of_lt (by omega)]
  have hs2_x28 : s2.getReg .x28 = BitVec.ofNat 64 lo := by
    simp only [hs2, SymState.toState_getReg, dwSymT1.res, RegFile.get, E.eval, BinOp.eval, hs1_x6, hm1]
    exact hm8'.trans hlo_bv
  have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 hi := by
    simp only [hs2, SymState.toState_getReg, dwSymT1.res, RegFile.get, E.eval, BinOp.eval, hs1_x6, hm1]
    rw [show (4608#64 : Word) + 16#64 = 4624#64 from rfl, hm16', hhi_bv]
  have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 (489 * W1 / 2 ^ 64) := by
    simp only [hs2, SymState.toState_getReg, dwSymT1.res, RegFile.get, E.eval, BinOp.eval, hs1_x5, hm1, mLH]
  have hLHlt : 489 * W1 / 2 ^ 64 < 2 ^ 64 := by omega
  have hultH : BitVec.ult (BitVec.ofNat 64 hi) (BitVec.ofNat 64 (489 * W1 / 2 ^ 64)) =
      decide (hi < 489 * W1 / 2 ^ 64) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hLHlt]
  have hs2_pc : s2.pc = if hi < 489 * W1 / 2 ^ 64 then base + BitVec.ofNat 64 (4 * 17)
      else base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hs2, SymState.toState_pc, dwSymT1.res, E.eval, CmpOp.eval, BinOp.eval, hs1_x6, hs1_x5, hm1, mLH]
    rw [show (4608#64 : Word) + 16#64 = 4624#64 from rfl, hm16', hhi_bv, hultH]
    by_cases h : hi < 489 * W1 / 2 ^ 64
    · simp only [h, decide_true, ↓reduceIte]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 0x20#64
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) 0x14#64
  have hr12 : RegsPreserved decodeWotsClob s s2 := hr1.trans hr2 (c := decodeWotsClob) (by decide) (by decide)
  -- T2/T3: the `hi8 = LIMHI` limit test; reach `dw_lim_ok` (word 17) or fail.
  have hlim : ∃ (u : MachineState) (n c : Nat), Steps image s2 n c u ∧ n ≤ 3 ∧ c ≤ 3 ∧
      RegsPreserved [.x31] s2 u ∧ (∀ a, u.getMem a = s2.getMem a) ∧
      ((lo + 2 ^ 64 * hi < 489 * W1 ∧ u.pc = base + BitVec.ofNat 64 (4 * 17)) ∨
        (¬ lo + 2 ^ 64 * hi < 489 * W1 ∧ u.pc = base + BitVec.ofNat 64 (4 * 70))) := by
    have hiff := dw_hit_iff W1 lo hi hlolt
    by_cases h0 : hi < 489 * W1 / 2 ^ 64
    · exact ⟨s2, 0, 0, Steps.refl _, by omega, by omega, RegsPreserved.refl _ _, fun _ => rfl,
        Or.inl ⟨hiff.mp (Or.inl h0), by rw [hs2_pc, if_pos h0]⟩⟩
    have hs2_pc' : s2.pc = base + BitVec.ofNat 64 (4 * 14) := by rw [hs2_pc, if_neg h0]
    have hsubT2 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) dwBlkT2 := CodeAt.sub hcode 14 1 (by decide)
    have hstT2 := symRun_reloc dwSymT2 dwIndepT2 hsubT2 s2 hs2_pc' trivial
    set u1 := dwSymT2.res.st.toState s2 (dwSymT2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64)) with hu1
    have hru1 : RegsPreserved [] s2 u1 := SymState.regsPreserved dwPresT2 s2 _
    have hmu1 : ∀ a, u1.getMem a = s2.getMem a := SymState.memEq_of_nil dwMemT2 s2 _
    have hneH : (BitVec.ofNat 64 hi != BitVec.ofNat 64 (489 * W1 / 2 ^ 64)) = decide (hi ≠ 489 * W1 / 2 ^ 64) := by
      by_cases h : hi = 489 * W1 / 2 ^ 64
      · simp [h]
      · have : BitVec.ofNat 64 hi ≠ BitVec.ofNat 64 (489 * W1 / 2 ^ 64) := by
          intro he; have := congrArg BitVec.toNat he
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hLHlt] at this; exact h this
        rw [bne_iff_ne.mpr this]; exact (decide_eq_true h).symm
    by_cases h1 : hi = 489 * W1 / 2 ^ 64
    swap
    · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 70) := by
        simp only [hu1, SymState.toState_pc, dwSymT2.res, E.eval, CmpOp.eval, hs2_x30, hs2_x31, hneH, h1, ne_eq,
          not_false_eq_true, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0xe0#64
      exact ⟨u1, 1, 1, hstT2, by omega, by omega, hru1.mono (by simp), hmu1,
        Or.inr ⟨fun h => by rcases hiff.mpr h with h' | ⟨h', _⟩ <;> omega, hu1pc⟩⟩
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 15) := by
      simp only [hu1, SymState.toState_pc, dwSymT2.res, E.eval, CmpOp.eval, hs2_x30, hs2_x31, hneH, h1, ne_eq,
        not_true_eq_false, decide_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 4#64
    have hsubT3 : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) dwBlkT3 := CodeAt.sub hcode 15 2 (by decide)
    have hu1_x5 : u1.getReg .x5 = X5 := by rw [hru1 .x5 (by simp), hr2 .x5 (by decide), hs1_x5]
    have hoblT3 : dwSymT3.res.obligs u1 := by
      simp only [Result.obligs, dwSymT3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu1_x5]
      exact vX5 32 (by decide) (by decide)
    have hstT3 := symRun_reloc dwSymT3 dwIndepT3 hsubT3 u1 hu1pc hoblT3
    set u2 := dwSymT3.res.st.toState u1 (dwSymT3.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64)) with hu2
    have hru2 : RegsPreserved [.x31] u1 u2 := SymState.regsPreserved dwPresT3 u1 _
    have hmu2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil dwMemT3 u1 _
    have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 lo := (hru1 .x28 (by simp)).trans hs2_x28
    have hmu1s : ∀ a, u1.getMem a = s.getMem a := fun a => (hmu1 a).trans (hm2 a)
    have hgeu : (!BitVec.ult (BitVec.ofNat 64 lo) (BitVec.ofNat 64 ((489 * W1) % 2 ^ 64))) =
        decide (¬ lo < (489 * W1) % 2 ^ 64) := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt hlolt, bv_ofNat_toNat_of_lt (n := 489 * W1 % 2 ^ 64) (Nat.mod_lt _ (by decide))]
      rw [decide_not]
    by_cases hlt : lo < (489 * W1) % 2 ^ 64
    · have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 17) := by
        simp only [hu2, SymState.toState_pc, dwSymT3.res, E.eval, CmpOp.eval, BinOp.eval, hu1_28, hu1_x5, hmu1s, mLL,
          hgeu, hlt, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0x8#64
      refine ⟨u2, 3, 3, Steps.of_eq (hstT2.trans hstT3) rfl rfl, le_rfl, le_rfl,
        (hru1.mono (by simp)).trans hru2 (fun _ h => h) (fun _ h => h), fun a => (hmu2 a).trans (hmu1 a),
        Or.inl ⟨hiff.mp (Or.inr ⟨h1, hlt⟩), hu2pc⟩⟩
    · have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 70) := by
        simp only [hu2, SymState.toState_pc, dwSymT3.res, E.eval, CmpOp.eval, BinOp.eval, hu1_28, hu1_x5, hmu1s, mLL,
          hgeu, hlt, not_false_eq_true, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) 0xdc#64
      refine ⟨u2, 3, 3, Steps.of_eq (hstT2.trans hstT3) rfl rfl, le_rfl, le_rfl,
        (hru1.mono (by simp)).trans hru2 (fun _ h => h) (fun _ h => h), fun a => (hmu2 a).trans (hmu1 a),
        Or.inr ⟨fun h => ?_, hu2pc⟩⟩
      rcases hiff.mpr h with h' | ⟨_, h'⟩
      · exact h0 h'
      · exact hlt h'
  obtain ⟨s3, n3, c3, hst3, hn3, hc3, hr3, hm3, hcase⟩ := hlim
  rcases hcase with ⟨hB, hs3_pc⟩ | ⟨hB, hs3_pc⟩
  swap
  · have hnone : decodeHWots l ans = none := by
      rw [decodeHWots_eq, if_neg (by rw [hW1toNat]; exact fun h => hB h.2)]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s s3 _ _ ((hst0.trans hst1).trans hst3) hs3_pc
      (hr12.trans (hr3.mono (by decide)) (fun _ h => h) (fun _ h => h))
      (fun a _ => (hm3 a).trans (hm2 a)) hnone
    exact ⟨t, _, _, hst, by simp only [dwSymT0.res, dwSymT1.res]; omega,
      by simp only [dwSymT0.res, dwSymT1.res]; omega, hpost⟩
  -- both head tests passed: `hi8 ≤ LIMHI ≤ 35`
  have hhi35 : hi ≤ 35 := by
    have : lo + 2 ^ 64 * hi < 489 * W1 := hB
    have h72 : 489 * W1 / 2 ^ 64 ≤ 35 := hLH
    omega
  have hhiL : hi ≤ 489 * W1 / 2 ^ 64 := by
    have : lo + 2 ^ 64 * hi < 489 * W1 := hB
    omega
  have hcfExact : decodeWotsCycles l = 51 + 5 * (489 * W1 / 2 ^ 64) + 16 * htL l := by rw [hW1def]; rfl
  have hcf : 5 * (489 * W1 / 2 ^ 64) + 16 * htL l ≤ 495 := by rw [hW1def]; exact dw_cyc_fact l hl
  set R := (2 ^ 64 - W1) % W1 with hRdef
  have hRlt : R < W1 := Nat.mod_lt _ hW1p
  set x1 := (lo + 2 ^ 64 * hi) % W1 with hx1def
  have hx1lt : x1 < W1 := Nat.mod_lt _ hW1p
  have hrA : RegsPreserved decodeWotsClob s s3 := hr12.trans (hr3.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmA : ∀ a, s3.getMem a = s.getMem a := fun a => (hm3 a).trans (hm2 a)
  have hr13 : RegsPreserved [.x31] s2 s3 := hr3
  have hs3_x5 : s3.getReg .x5 = X5 := by rw [hr13 .x5 (by decide), hr2 .x5 (by decide), hs1_x5]
  have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 w0 := by rw [hr13 .x7 (by decide), hr2 .x7 (by decide), hs1_x7]
  have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 lo := by rw [hr13 .x28 (by decide), hs2_x28]
  have hs3_x30 : s3.getReg .x30 = BitVec.ofNat 64 hi := by rw [hr13 .x30 (by decide), hs2_x30]
  -- T4 (words 17..21): t4 = W1, t6 = (0 - W1) mod W1, t3 = lo mod W1; `beqz t5, dw_red_done`
  have hsubT4 : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) dwBlkT4 := CodeAt.sub hcode 17 5 (by decide)
  have hoblT4 : dwSymT4.res.obligs s3 := by
    simp only [Result.obligs, dwSymT4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_x5]
    exact vX5 56 (by decide) (by decide)
  have hst4 := symRun_reloc dwSymT4 dwIndepT4 hsubT4 s3 hs3_pc hoblT4
  set s4a := dwSymT4.res.st.toState s3 (dwSymT4.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
    with hs4a
  have hr4a : RegsPreserved [.x28, .x29, .x31] s3 s4a := SymState.regsPreserved dwPresT4 s3 _
  have hm4a : ∀ a, s4a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwMemT4 s3 _ a).trans (hmA a)
  have hsubW : (0#64 : Word) - BitVec.ofNat 64 W1 = BitVec.ofNat 64 (2 ^ 64 - W1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (n := W1) (by omega), bv_ofNat_toNat_of_lt (n := 2 ^ 64 - W1) (by omega)]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]; omega
  have hremA : rv64_remu (BitVec.ofNat 64 (2 ^ 64 - W1)) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 R :=
    rv64_remu_ofNat _ _ (by omega) hW1p (by omega)
  have hremB : rv64_remu (BitVec.ofNat 64 lo) (BitVec.ofNat 64 W1) = BitVec.ofNat 64 (lo % W1) :=
    rv64_remu_ofNat _ _ hlolt hW1p (by omega)
  have hs4a_29 : s4a.getReg .x29 = BitVec.ofNat 64 W1 := by
    simp only [hs4a, SymState.toState_getReg, dwSymT4.res, RegFile.get, E.eval, BinOp.eval, hs3_x5, hmA, mW1]
  have hs4a_31 : s4a.getReg .x31 = BitVec.ofNat 64 R := by
    simp only [hs4a, SymState.toState_getReg, dwSymT4.res, RegFile.get, E.eval, BinOp.eval, hs3_x5, hmA, mW1,
      hsubW, hremA]
  have hs4a_28 : s4a.getReg .x28 = BitVec.ofNat 64 (lo % W1) := by
    simp only [hs4a, SymState.toState_getReg, dwSymT4.res, RegFile.get, E.eval, BinOp.eval, hs3_x5, hmA, mW1,
      hs3_x28, hremB]
  have hs4a_30 : s4a.getReg .x30 = BitVec.ofNat 64 hi := (hr4a .x30 (by decide)).trans hs3_x30
  have hi0_iff : (BitVec.ofNat 64 hi == 0#64) = decide (hi = 0) := by
    by_cases h : hi = 0
    · simp [h]
    · have : BitVec.ofNat 64 hi ≠ 0#64 := by
        intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
      simp [h, this]
  -- the reduction: reach `dw_red_done` (word 27) with `t3 = x1`
  have hred : ∃ (u : MachineState) (nR : Nat), Steps image s4a nR nR u ∧ nR ≤ 5 * hi ∧
      u.pc = base + BitVec.ofNat 64 (4 * 27) ∧ u.getReg .x28 = BitVec.ofNat 64 x1 ∧
      RegsPreserved [.x28, .x30] s4a u ∧ (∀ a, u.getMem a = s4a.getMem a) := by
    have hx1eq : (lo % W1 + hi * R) % W1 = x1 := by rw [hx1def, hRdef]; exact dw_x1 W1 lo hi hW1p (by omega)
    by_cases h0 : hi = 0
    · refine ⟨s4a, 0, Steps.refl _, by omega, ?_, ?_, RegsPreserved.refl _ _, fun _ => rfl⟩
      · simp only [hs4a, SymState.toState_pc, dwSymT4.res, E.eval, CmpOp.eval, BinOp.eval, hs3_x5, hmA, mW1,
          hs3_x30, hi0_iff, h0, decide_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 0x28#64
      · rw [hs4a_28, ← hx1eq, h0]; simp [Nat.mod_mod]
    · have hpc4a : s4a.pc = base + BitVec.ofNat 64 (4 * 22) := by
        simp only [hs4a, SymState.toState_pc, dwSymT4.res, E.eval, CmpOp.eval, BinOp.eval, hs3_x5, hmA, mW1,
          hs3_x30, hi0_iff, h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) 0x14#64
      obtain ⟨u, nR, hstR, hnR, hupc, hu28, hrR, hmR⟩ :=
        dw_red_loop hcode W1 R hW1p hW1lt hRlt hi (lo % W1) s4a (by omega) (by omega) (Nat.mod_lt _ hW1p)
          hpc4a hs4a_28 hs4a_29 hs4a_31 hs4a_30
      exact ⟨u, nR, hstR, hnR, hupc, by rw [hu28, hx1eq], hrR, hmR⟩
  obtain ⟨s3r, nR, hstR, hnR, hs3r_pc, hs3r_28, hrR, hmR⟩ := hred
  have hmRs : ∀ a, s3r.getMem a = s.getMem a := fun a => (hmR a).trans (hm4a a)
  have hs3r_x5 : s3r.getReg .x5 = X5 := by rw [hrR .x5 (by decide), hr4a .x5 (by decide), hs3_x5]
  have hs3r_x7 : s3r.getReg .x7 = BitVec.ofNat 64 w0 := by rw [hrR .x7 (by decide), hr4a .x7 (by decide), hs3_x7]
  -- T5 (words 27..39): digit-loop setup
  have hsubT5 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) dwBlkT5 := CodeAt.sub hcode 27 13 (by decide)
  have hoblT5 : dwSymT5.res.obligs s3r := by
    simp only [Result.obligs, dwSymT5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3r_x5]
    exact ⟨vX5 24 (by decide) (by decide), vX5 8 (by decide) (by decide), vX5 16 (by decide) (by decide)⟩
  have hst5 := symRun_reloc dwSymT5 dwIndepT5 hsubT5 s3r hs3r_pc hoblT5
  set s4 := dwSymT5.res.st.toState s3r (dwSymT5.res.pc.eval s3r + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
    with hs4
  have hr4' : RegsPreserved [.x6, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x29, .x30] s3r s4 :=
    SymState.regsPreserved dwPresT5 s3r _
  have hr4 : RegsPreserved decodeWotsClob s3r s4 := hr4'.mono (by decide)
  have hm4 : ∀ a, s4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwMemT5 s3r _ a).trans (hmRs a)
  have hrH : RegsPreserved decodeWotsClob s s4 :=
    ((hrA.trans hr4a (fun _ h => h) (by decide)).trans hrR (fun _ h => h) (by decide)).trans hr4
      (fun _ h => h) (fun _ h => h)
  have hstH : Steps image s (9 + 5 + n3 + 5 + nR + 13) (9 + 5 + c3 + 11 + nR + 13) s4 :=
    Steps.of_eq (((((hst0.trans hst1).trans hst3).trans hst4).trans hstR).trans hst5) rfl rfl
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 40) := by
    simp only [hs4, SymState.toState_pc, dwSymT5.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 0x34#64
  have hs4_x28 : s4.getReg .x28 = BitVec.ofNat 64 x1 := (hr4' .x28 (by decide)).trans hs3r_28
  have hm4s : ∀ a, s3r.getMem a = s.getMem a := hmRs
  have hs4_x10 : s4.getReg .x10 = BitVec.ofNat 64 w := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs3r_x5, hm4s, mW]
  have hone : (1#64 : Word) = BitVec.ofNat 64 1 := rfl
  have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 (htL0 l) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs3r_x5, hm4s, mL,
      hone, bv_ofNat_add, show (1#64 : Word).toNat % 64 = 1 from rfl]
    rw [bv_ofNat_shr (by omega)]; rfl
  have hs4_x12 : s4.getReg .x12 = BitVec.ofNat 64 (htL1 l) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs3r_x5, hm4s, mL,
      show (1#64 : Word).toNat % 64 = 1 from rfl]
    rw [bv_ofNat_shr (by omega)]; rfl
  have hs4_x13 : s4.getReg .x13 = BitVec.ofNat 64 (htV l) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs3r_x5, hm4s, mV]
  have hs4_x15 : s4.getReg .x15 = BitVec.ofNat 64 (w - 2) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval, BinOp.eval, hs3r_x5, hm4s, mW]
    exact bv_ofNat_add_neg_nat (k := 2) hw2 (by omega)
  have hs4_x6 : s4.getReg .x6 = ADDR_DIGITS + BitVec.ofNat 64 0 := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval]; rfl
  have hs4_x16 : s4.getReg .x16 = BitVec.ofNat 64 (0 + cntHitF (fun j => (w0 / w ^ j) % w) (w - 2) 0) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval]; rfl
  have hs4_x17 : s4.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (lastHitOff (fun j => (w0 / w ^ j) % w) (w - 2) 0 0 0) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval]; rfl
  have hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 (0 + sumDigF (fun j => (w0 / w ^ j) % w) 0) := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval]; rfl
  have hs4_x30 : s4.getReg .x30 = BitVec.ofNat 64 0 := by
    simp only [hs4, SymState.toState_getReg, dwSymT5.res, RegFile.get, E.eval]
  have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (w0 / w ^ 0) := by
    rw [hr4' .x7 (by decide), hs3r_x7, pow_zero, Nat.div_one]

  -- loop 0 (words 40..49)
  set g0 : Nat → Nat := fun j => (w0 / w ^ j) % w with hg0
  set g1 : Nat → Nat := fun j => (x1 / w ^ j) % w with hg1
  obtain ⟨u0, n0, hstL0, hn0a, hn0b, hu0pc, hu0_29, hu0_16, hu0_17, hu0_bytes, _, hru0, hmu0⟩ :=
    dw_loop0_spec hcode w (htL0 l) 0 w0 hw2 hw80 (by omega) hw0lt 0 0 0 (htL0 l) 0 s4 (by omega) hL0p
      hs4_pc hs4_x6 hs4_x7 hs4_x10 hs4_x11 hs4_x15 hs4_x29 hs4_x16 hs4_x17 hs4_x30
  -- mid (words 50, 51)
  have hsubMid : CodeAt image (base + BitVec.ofNat 64 (4 * 50)) dwBlkMid := CodeAt.sub hcode 50 2 (by decide)
  have hstM := symRun_reloc dwSymMid dwIndepMid hsubMid u0 hu0pc trivial
  set u1 := dwSymMid.res.st.toState u0 (dwSymMid.res.pc.eval u0 + (base + BitVec.ofNat 64 (4 * 50) - 0x1000#64)) with hu1
  have hrM : RegsPreserved [.x6, .x30] u0 u1 := SymState.regsPreserved dwPresMid u0 _
  have hmM : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil dwMemMid u0 _
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 52) := by
    simp only [hu1, SymState.toState_pc, dwSymMid.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 50)) 8#64
  have hu0_6 : u0.getReg .x6 = ADDR_DIGITS + BitVec.ofNat 64 0 := (hru0 .x6 (by decide)).trans hs4_x6
  have hu0_11 : u0.getReg .x11 = BitVec.ofNat 64 (htL0 l) := (hru0 .x11 (by decide)).trans hs4_x11
  have hu1_6 : u1.getReg .x6 = ADDR_DIGITS + BitVec.ofNat 64 (htL0 l) := by
    simp only [hu1, SymState.toState_getReg, dwSymMid.res, RegFile.get, E.eval, BinOp.eval, hu0_6, hu0_11]
    rw [BitVec.add_assoc, bv_ofNat_add, Nat.zero_add]
  have hu1_30 : u1.getReg .x30 = BitVec.ofNat 64 0 := by
    simp only [hu1, SymState.toState_getReg, dwSymMid.res, RegFile.get, E.eval]
  have hk : ∀ r, r ∉ [Reg.x6, Reg.x30] → r ∉ [Reg.x7, Reg.x14, Reg.x16, Reg.x17, Reg.x29, Reg.x30, Reg.x31] →
      u1.getReg r = s4.getReg r := fun r h1 h2 => (hrM r h1).trans (hru0 r h2)
  -- loop 1 (words 52..61)
  obtain ⟨u2, n1, hstL1, hn1a, hn1b, hu2pc, hu2_29, hu2_16, hu2_17, hu2_bytes, hu2_prev, hru2, hmu2⟩ :=
    dw_loop1_spec hcode w (htL1 l) (htL0 l) x1 hw2 hw80 (by omega) (by omega)
      (0 + sumDigF g0 (htL0 l)) (0 + cntHitF g0 (w - 2) (htL0 l)) (lastHitOff g0 (w - 2) 0 0 (htL0 l))
      (htL1 l) 0 u1 (by omega) hL1p hu1pc hu1_6
      (by rw [hk .x28 (by decide) (by decide), hs4_x28]; simp)
      (by rw [hk .x10 (by decide) (by decide), hs4_x10])
      (by rw [hk .x12 (by decide) (by decide), hs4_x12])
      (by rw [hk .x15 (by decide) (by decide), hs4_x15])
      (by rw [hrM .x29 (by decide), hu0_29]; simp [sumDigF, hg0])
      (by rw [hrM .x16 (by decide), hu0_16]; simp [cntHitF, hg0])
      (by rw [hrM .x17 (by decide), hu0_17]; simp [lastHitOff, hg0])
      hu1_30
  set v := unrankWots l w0 x1 with hvdef
  have hsum : 0 + sumDigF g0 (htL0 l) + sumDigF g1 (htL1 l) = wotsSum v := by
    rw [hvdef, wotsSum_unrank]; simp [hg0, hg1, hwdef]
  have hcnt : 0 + cntHitF g0 (w - 2) (htL0 l) + cntHitF g1 (w - 2) (htL1 l) = wotsStep1Count l v := by
    rw [hvdef, wotsStep1Count_unrank]; simp [hg0, hg1, hwdef]
  have hsumlt : wotsSum v < 2 ^ 64 := by
    have hle : wotsSum v ≤ ∑ _i : Fin 24, 80 := Finset.sum_le_sum fun i _ => le_of_lt (v i).isLt
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle; omega
  have hcntlt : wotsStep1Count l v < 2 ^ 64 := by
    have hle : wotsStep1Count l v ≤ ∑ _i : Fin 24, 1 := Finset.sum_le_sum fun i _ => by split <;> omega
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle; omega
  have hdec : decodeHWots l ans = if wotsSum v = htV l ∧ wotsStep1Count l v ≤ 1 then some v else none := by
    rw [decodeHWots_eq, if_pos ⟨by rw [hW0toNat]; exact hA, by rw [hW1toNat]; exact hB⟩, hW0toNat, hW1toNat]
  have hrB : RegsPreserved decodeWotsClob s u2 :=
    (((hrH.trans hru0 (fun _ h => h) (by decide)).trans hrM
      (fun _ h => h) (by decide)).trans hru2 (fun _ h => h) (by decide))
  have hmB : MemEqOutside decodeWotsMem s u2 := fun a ha => by
    rw [hmu2 a ha, hmM a, hmu0 a ha, hm4 a]
  have hstB : Steps image s ((9 + 5 + n3 + 5 + nR + 13) + n0 + 2 + n1)
      ((9 + 5 + c3 + 11 + nR + 13) + (n0 + 6 * htL0 l) + 2 + (n1 + 6 * htL1 l)) u2 :=
    Steps.of_eq (((hstH.trans hstL0).trans hstM).trans hstL1) rfl rfl
  have hu2_13 : u2.getReg .x13 = BitVec.ofNat 64 (htV l) := by
    rw [hru2 .x13 (by decide), hk .x13 (by decide) (by decide), hs4_x13]
  -- K1: digit sum check (word 62)
  have hsubK1 : CodeAt image (base + BitVec.ofNat 64 (4 * 62)) dwBlkK1 := CodeAt.sub hcode 62 1 (by decide)
  have hstK1 := symRun_reloc dwSymK1 dwIndepK1 hsubK1 u2 hu2pc trivial
  set u3 := dwSymK1.res.st.toState u2 (dwSymK1.res.pc.eval u2 + (base + BitVec.ofNat 64 (4 * 62) - 0x1000#64)) with hu3
  have hrK1 : RegsPreserved [] u2 u3 := SymState.regsPreserved dwPresK1 u2 _
  have hmK1 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil dwMemK1 u2 _
  have hu2_29' : u2.getReg .x29 = BitVec.ofNat 64 (wotsSum v) := by rw [hu2_29, ← hsum]
  have hsum_bv : (BitVec.ofNat 64 (wotsSum v) != BitVec.ofNat 64 (htV l)) =
      decide (wotsSum v ≠ htV l) := by
    by_cases h : wotsSum v = htV l
    · simp [h]
    · have : BitVec.ofNat 64 (wotsSum v) ≠ BitVec.ofNat 64 (htV l) := by
        intro he; have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt hsumlt, bv_ofNat_toNat_of_lt hV] at this; exact h this
      simp [h, this]
  by_cases hS : wotsSum v = htV l
  swap
  · have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 70) := by
      simp only [hu3, SymState.toState_pc, dwSymK1.res, E.eval, CmpOp.eval, hu2_29', hu2_13, hsum_bv, hS,
        ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 62)) 0x20#64
    have hnone : decodeHWots l ans = none := by rw [hdec, if_neg (fun h => hS h.1)]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s u3 _ _ (hstB.trans hstK1) hu3pc
      (hrB.trans hrK1 (fun _ h => h) (by simp)) (fun a ha => (hmK1 a).trans (hmB a ha)) hnone
    exact ⟨t, _, _, hst, by simp only [dwSymK1.res]; omega, by simp only [dwSymK1.res]; omega, hpost⟩
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 63) := by
    simp only [hu3, SymState.toState_pc, dwSymK1.res, E.eval, CmpOp.eval, hu2_29', hu2_13, hS,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 62)) 4#64
  -- K2: step-1 count check (words 63, 64)
  have hsubK2 : CodeAt image (base + BitVec.ofNat 64 (4 * 63)) dwBlkK2 := CodeAt.sub hcode 63 2 (by decide)
  have hstK2 := symRun_reloc dwSymK2 dwIndepK2 hsubK2 u3 hu3pc trivial
  set u4 := dwSymK2.res.st.toState u3 (dwSymK2.res.pc.eval u3 + (base + BitVec.ofNat 64 (4 * 63) - 0x1000#64)) with hu4
  have hrK2 : RegsPreserved [.x5] u3 u4 := SymState.regsPreserved dwPresK2 u3 _
  have hmK2 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil dwMemK2 u3 _
  have hu3_16 : u3.getReg .x16 = BitVec.ofNat 64 (wotsStep1Count l v) := by
    rw [hrK1 .x16 (by simp), hu2_16, ← hcnt]
  have hcnt_bv : (!BitVec.ult (BitVec.ofNat 64 (wotsStep1Count l v)) (2#64)) = decide (¬ wotsStep1Count l v < 2) := by
    rw [BitVec.ult, bv_ofNat_toNat_of_lt hcntlt, decide_not]; rfl
  by_cases hC : wotsStep1Count l v < 2
  swap
  · have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 70) := by
      simp only [hu4, SymState.toState_pc, dwSymK2.res, E.eval, CmpOp.eval, hu3_16, hcnt_bv, hC,
        not_false_eq_true, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 63)) 0x1c#64
    have hnone : decodeHWots l ans = none := by rw [hdec, if_neg (fun h => hC (by omega))]
    obtain ⟨t, hst, hpost⟩ := dw_fail_path hcode l ans s u4 _ _ ((hstB.trans hstK1).trans hstK2) hu4pc
      ((hrB.trans hrK1 (fun _ h => h) (by simp)).trans hrK2 (fun _ h => h) (by decide))
      (fun a ha => (hmK2 a).trans ((hmK1 a).trans (hmB a ha))) hnone
    exact ⟨t, _, _, hst, by simp only [dwSymK1.res, dwSymK2.res]; omega,
      by simp only [dwSymK1.res, dwSymK2.res]; omega, hpost⟩
  have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 65) := by
    simp only [hu4, SymState.toState_pc, dwSymK2.res, E.eval, CmpOp.eval, hu3_16, hcnt_bv, hC,
      not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 63)) 8#64
  -- Ok (words 65..68) + ret (word 69)
  have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 65)) dwBlkOk := CodeAt.sub hcode 65 4 (by decide)
  have hstOk := symRun_reloc dwSymOk dwIndepOk hsubOk u4 hu4pc trivial
  set u5 := dwSymOk.res.st.toState u4 (dwSymOk.res.pc.eval u4 + (base + BitVec.ofNat 64 (4 * 65) - 0x1000#64)) with hu5
  have hrOk : RegsPreserved [.x6, .x10, .x11] u4 u5 := SymState.regsPreserved dwPresOk u4 _
  have hmOk : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil dwMemOk u4 _
  have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 69) := by
    simp only [hu5, SymState.toState_pc, dwSymOk.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 65)) 0x10#64
  have hu5_10 : u5.getReg .x10 = 1#64 := by
    simp only [hu5, SymState.toState_getReg, dwSymOk.res, RegFile.get, E.eval]
  have hret := Steps.of_ret hcode 69 rfl u5 hu5pc
  set t := u5.setPC (u5.getReg .x1 &&& ~~~1#64) with ht
  have hrC : RegsPreserved decodeWotsClob s u5 :=
    (((hrB.trans hrK1 (fun _ h => h) (by simp)).trans hrK2 (fun _ h => h) (by decide)).trans hrOk
      (fun _ h => h) (by decide))
  have hdecv : decodeHWots l ans = some v := by rw [hdec, if_pos ⟨hS, by omega⟩]
  have hlast : lastHitOff g1 (w - 2) (htL0 l) (lastHitOff g0 (w - 2) 0 0 (htL0 l)) (htL1 l) = Scheme.step1Idx l v := by
    rw [hvdef, step1Idx_unrank l w0 x1 (by rw [← hvdef]; omega)]
  have hu4_17 : u4.getReg .x17 = ADDR_DIGITS + BitVec.ofNat 64 (Scheme.step1Idx l v) := by
    rw [hrK2 .x17 (by decide), hrK1 .x17 (by simp), hu2_17, hlast]
  have hu5_11 : u5.getReg .x11 = BitVec.ofNat 64 (Scheme.step1Idx l v) := by
    have e : u5.getReg .x11 = u4.getReg .x17 + 18446744073709546752#64 := by
      simp only [hu5, SymState.toState_getReg, dwSymOk.res, RegFile.get, E.eval, BinOp.eval]
    rw [e, hu4_17]
    exact digits_off_sub _ (lt_of_lt_of_le (Scheme.step1Idx_lt l v) hL24)
  have hbytes : ∀ i < htL l, (u5.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i := by
    intro i hi
    have hbyte : u5.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = u2.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) := by
      unfold MachineState.getByte; rw [hmOk, hmK2, hmK1]
    rw [hbyte]
    have hwn : wotsNat v i = wotsDigitOf l w0 x1 i := by
      unfold wotsNat; rw [dif_pos (by omega)]; rfl
    rw [hwn]
    by_cases hi0 : i < htL0 l
    · rw [hu2_prev i (by omega)]
      unfold MachineState.getByte; rw [hmM]
      have := hu0_bytes i (by omega) hi0
      simp only [Nat.zero_add] at this
      unfold MachineState.getByte at this; rw [this]
      unfold wotsDigitOf; rw [if_pos hi0]
    · have := hu2_bytes (i - htL0 l) (by omega) (by omega)
      rw [show htL0 l + (i - htL0 l) = i by omega] at this
      rw [this]
      unfold wotsDigitOf; rw [if_neg hi0, if_pos (by omega)]
  refine ⟨t, _, _, Steps.of_eq ((((hstB.trans hstK1).trans hstK2).trans hstOk).trans hret) rfl rfl,
    by simp only [dwSymK1.res, dwSymK2.res, dwSymOk.res]; omega,
    by simp only [dwSymK1.res, dwSymK2.res, dwSymOk.res]; omega, ?_⟩
  unfold DwPost
  refine ⟨by change u5.getReg .x1 &&& ~~~1#64 = _; rw [hrC .x1 (by decide)],
    fun v' hv' => ?_, (fun hn => by rw [hdecv] at hn; cases hn),
    fun r hr => by rw [ht, MachineState.getReg_setPC]; exact hrC r hr,
    fun a ha => by rw [ht, MachineState.getMem_setPC, hmOk, hmK2, hmK1]; exact hmB a ha⟩
  rw [hdecv] at hv'
  obtain rfl : v' = v := (Option.some.inj hv').symm
  exact ⟨by rw [ht, MachineState.getReg_setPC, hu5_10], by rw [ht, MachineState.getReg_setPC, hu5_11],
    fun i hi => by rw [ht, getByte_setPC]; exact hbytes i hi⟩

theorem decodeWots_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode)
    (l : Nat) (hl : l < 4) (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (htab : TablesAndCtrs.HtParamsTableAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ (t : MachineState) (n c : Nat), Steps image s n c t ∧ n ≤ 460 ∧ c ≤ 546 ∧ DwPost l ans s t := by
  obtain ⟨t, n, c, hs, hn, hc, hp⟩ := decodeWots_spec_tight hcode l hl ans s hpc ha0 htab hm0 hm8 hm16
  exact ⟨t, n, c, hs, hn, hc.trans (decodeWotsCycles_le l hl), hp⟩


/-! ============================================================================
    SECTION 3b/4b: the `26`-word `bgs_check_hmsg` and the `38`-word `bgs_extract_ranks`
    ============================================================================ -/

section NewCheckHMsgSec

/-- The `26`-word `bgs_check_hmsg` rewrite (clobbers `t0, t1, t2, a0`; no memory writes). -/
def newCheckHMsgCode : List (BitVec 32) := [
  0x000012b7#32, 0x2402b503#32, 0x02551313#32, 0x02535313#32, 0x2482b383#32, 0x0333d393#32,
  0x01b39393#32, 0x00736333#32, 0x00eba3b7#32, 0xfaa38393#32, 0x02737c63#32, 0x03755313#32,
  0x1a000393#32, 0x02737663#32, 0x2502b303#32, 0xffd7b3b7#32, 0x57638393#32, 0x00c39393#32,
  0x74338393#32, 0x00c39393#32, 0x00737863#32, 0x2582b303#32, 0x00733533#32, 0x00008067#32,
  0x00000513#32, 0x00008067#32
]

/-! ### Straight-line blocks -/

-- [0, 11): t0 = 0x1000, a0 = W0, gate40, T_GATE, `bgeu t1, t2, bch_fail`
private def nchBlk0    : List (BitVec 32) := (newCheckHMsgCode.drop 0).take 11
-- [11, 14): leaf `a0 >> 55`, `li t2, 416`, `bgeu t1, t2, bch_fail`
private def nchBlk1    : List (BitVec 32) := (newCheckHMsgCode.drop 11).take 3
-- [14, 21): W2, BGS_LIM4 in t2, `bgeu t1, t2, bch_fail`
private def nchBlk2    : List (BitVec 32) := (newCheckHMsgCode.drop 14).take 7
-- [21, 23): W3, `sltu a0, t1, t2` (then `ret` at 23)
private def nchBlk3    : List (BitVec 32) := (newCheckHMsgCode.drop 21).take 2
-- [24, 25): `li a0, 0` (then `ret` at 25)
private def nchBlkFail : List (BitVec 32) := (newCheckHMsgCode.drop 24).take 1

shrincs_block nchSym0    := symRun {} nchBlk0 0x1000#64 16
shrincs_block nchSym1    := symRun {} nchBlk1 0x1000#64 8
shrincs_block nchSym2    := symRun {} nchBlk2 0x1000#64 12
shrincs_block nchSym3    := symRun {} nchBlk3 0x1000#64 4
shrincs_block nchSymFail := symRun {} nchBlkFail 0x1000#64 4

private theorem nchIndep0    : allPcIndep nchBlk0 = true := rfl
private theorem nchIndep1    : allPcIndep nchBlk1 = true := rfl
private theorem nchIndep2    : allPcIndep nchBlk2 = true := rfl
private theorem nchIndep3    : allPcIndep nchBlk3 = true := rfl
private theorem nchIndepFail : allPcIndep nchBlkFail = true := rfl

private theorem nchPres0    : regFilePreserved [.x5, .x6, .x7, .x10] nchSym0.res.st.regs = true := rfl
private theorem nchPres1    : regFilePreserved [.x6, .x7] nchSym1.res.st.regs = true := rfl
private theorem nchPres2    : regFilePreserved [.x6, .x7] nchSym2.res.st.regs = true := rfl
private theorem nchPres3    : regFilePreserved [.x6, .x10] nchSym3.res.st.regs = true := rfl
private theorem nchPresFail : regFilePreserved [.x10] nchSymFail.res.st.regs = true := rfl

private theorem nchMemNil0    : nchSym0.res.st.mem = [] := rfl
private theorem nchMemNil1    : nchSym1.res.st.mem = [] := rfl
private theorem nchMemNil2    : nchSym2.res.st.mem = [] := rfl
private theorem nchMemNil3    : nchSym3.res.st.mem = [] := rfl
private theorem nchMemNilFail : nchSymFail.res.st.mem = [] := rfl

/-! ### Arithmetic lemmas (copies of the `private` ones in `CodebookHelpers`) -/

private theorem nch_bv_ult_eq (a b : Word) : BitVec.ult a b = decide (a.toNat < b.toNat) := by
  simp [BitVec.ult]

private theorem nch_gate40_word (ans : BitVec 256) :
    ((((hMsgW0 ans) <<< ((37#64 : Word).toNat % 64)) >>> ((37#64 : Word).toNat % 64)) |||
      (((hMsgW1 ans) >>> ((51#64 : Word).toNat % 64)) <<< ((27#64 : Word).toNat % 64))).toNat =
      gate40 ans := by
  have hlo := (ans.extractLsb' 0 27).isLt
  have hhi := (ans.extractLsb' 115 13).isLt
  have hg : gate40 ans < 2 ^ 64 := by unfold gate40 extractGateHi; omega
  suffices h : ((((hMsgW0 ans) <<< 37) >>> 37) ||| (((hMsgW1 ans) >>> 51) <<< 27)) =
      BitVec.ofNat 64 (gate40 ans) by
    change ((((hMsgW0 ans) <<< 37) >>> 37) ||| (((hMsgW1 ans) >>> 51) <<< 27)).toNat = _
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ofNat]
  unfold gate40 extractGateHi
  rw [Nat.mul_comm, testBit_add_mul_two_pow hlo]
  simp only [hMsgW0, hMsgW1, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', BitVec.testBit_toNat, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h27 : i < 27
  · simp [h27, hi, show 37 + i < 64 by omega, show ¬ (37 + i < 37) by omega, show 37 + i - 37 = i by omega,
      show ¬ (27 ≤ i) by omega]
  · by_cases h40 : i < 40
    · simp [h27, h40, hi, show ¬ (37 + i < 64) by omega, show 27 ≤ i by omega, show i - 27 < 64 by omega,
        show 51 + (i - 27) < 64 by omega, show i - 27 < 13 by omega,
        show 64 + (51 + (i - 27)) = 115 + (i - 27) by omega]
    · simp [h27, h40, show ¬ (37 + i < 64) by omega, show 27 ≤ i by omega, show ¬ (51 + (i - 27) < 64) by omega,
        show ¬ (i - 27 < 13) by omega]

/-- The layer-3 leaf test `w0 >> 55 < 416` is the position test `pos < 416·2^28` of `decodeHMsg`. -/
private theorem nch_pos_word (ans : BitVec 256) :
    ((hMsgW0 ans >>> ((55#64 : Word).toNat % 64)).toNat < 416) ↔ (extractPos ans).toNat < POS_LIMIT := by
  change (hMsgW0 ans >>> 55).toNat < 416 ↔ _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold hMsgW0 extractPos POS_LIMIT HT_INST
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hA := ans.isLt
  generalize ans.toNat = A at *
  omega

private theorem nch_tgate_word : (15441834#64 : Word).toNat = T_GATE := by decide
private theorem nch_lim4_word : (0xffffd7b576743000#64 : Word).toNat = BGS_LIM4 := by decide

/-! ### Shared failure tail: `li a0, 0; ret` -/

private theorem nch_fail_finish {image : Image} {base : Word}
    (hcode : CodeAt image base newCheckHMsgCode)
    (hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) nchBlkFail)
    (hretFail_code : newCheckHMsgCode[25]? = some 0x00008067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 24)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hstFail := symRun_reloc nchSymFail nchIndepFail hsubFail s hpc trivial
  set s2 := nchSymFail.res.st.toState s
    (nchSymFail.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
  have hregs2 : RegsPreserved [.x10] s s2 := SymState.regsPreserved nchPresFail s _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil nchMemNilFail s _
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 25) := by
    simp only [s2, SymState.toState_pc, nchSymFail.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 24)) 4#64
  have hstRet := Steps.of_ret hcode 25 hretFail_code s2 hpc2
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  refine ⟨t, Steps.of_eq (hstFail.trans hstRet) rfl rfl,
    by change s2.getReg .x1 &&& ~~~1#64 = _; rw [hregs2 .x1 (by decide)],
    by dsimp only [t]; rw [MachineState.getReg_setPC]; simp [s2, nchSymFail.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval],
    hregs2.trans (setPC_regsPreserved [] s2 _) (fun _ h => h) (by simp),
    fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem2]⟩

/-! ### Main specification -/

/-- Verified relocatable RV64IM specification for the `26`-insn `bgs_check_hmsg` rewrite
    (`≤ 24` steps = cycles, 0 writes): `a0 = 1` iff `hmsgGateOk ans` (40-bit gate `< T_GATE`,
    layer-3 leaf `< 416`, `W2, W3 < BGS_LIM4`), i.e. iff `decodeHMsg ans` accepts
    (`CodebookHelpers.decodeHMsg_isSome_iff_gateOk`). The bound `≤ 42` is kept for the callers. -/
theorem newCheckHMsg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base newCheckHMsgCode)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 42 ∧ c ≤ 42 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if hmsgGateOk ans then 1#64 else 0#64) ∧
      RegsPreserved bgsCheckHMsgClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hretOk_code   : newCheckHMsgCode[23]? = some 0x00008067#32 := rfl
  have hretFail_code : newCheckHMsgCode[25]? = some 0x00008067#32 := rfl
  have hsub0    : CodeAt image base nchBlk0 := by simpa [nchBlk0] using CodeAt.sub hcode 0 11 (by decide)
  have hsub1    : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) nchBlk1 := CodeAt.sub hcode 11 3 (by decide)
  have hsub2    : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) nchBlk2 := CodeAt.sub hcode 14 7 (by decide)
  have hsub3    : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) nchBlk3 := CodeAt.sub hcode 21 2 (by decide)
  have hsubFail : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) nchBlkFail := CodeAt.sub hcode 24 1 (by decide)
  have hm0' : s.getMem 0x1240#64 = hMsgW0 ans := hm0
  have hm1' : s.getMem 0x1248#64 = hMsgW1 ans := hm1
  have hm2' : s.getMem (0x1000#64 + 592#64) = hMsgW2 ans := hm2
  have hm3' : s.getMem (0x1000#64 + 600#64) = hMsgW3 ans := hm3
  -- 1. nchBlk0 (11 steps): t0 = 0x1000, a0 = W0, check gate40 < T_GATE
  have hst0 := symRun_reloc nchSym0 nchIndep0 hsub0 s hpc trivial
  set s1 := nchSym0.res.st.toState s (nchSym0.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved bgsCheckHMsgClob s s1 := SymState.regsPreserved nchPres0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil nchMemNil0 s _
  have hult0 : BitVec.ult ((((hMsgW0 ans) <<< ((37#64 : Word).toNat % 64)) >>> ((37#64 : Word).toNat % 64)) |||
      (((hMsgW1 ans) >>> ((51#64 : Word).toNat % 64)) <<< ((27#64 : Word).toNat % 64))) 15441834#64 =
      decide (gate40 ans < T_GATE) := by
    rw [nch_bv_ult_eq, nch_gate40_word, nch_tgate_word]
  have hs1_x5 : s1.getReg .x5 = 0x1000#64 := by simp [s1, nchSym0.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
  have hs1_x10 : s1.getReg .x10 = hMsgW0 ans := by
    simp only [s1, SymState.toState_getReg, nchSym0.res, RegFile.get, E.eval, hm0']
  by_cases hg : gate40 ans < T_GATE
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 11) := by
      simp only [s1, SymState.toState_pc, nchSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm0', hm1', hult0,
        hg, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base 0x2c#64
    -- 2. nchBlk1 (3 steps): check the layer-3 leaf `w0 >> 55 < 416` (w0 still in a0)
    have hst1 := symRun_reloc nchSym1 nchIndep1 hsub1 s1 hs1_pc trivial
    set s2 := nchSym1.res.st.toState s1
      (nchSym1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
    have hregs2 : RegsPreserved bgsCheckHMsgClob s s2 :=
      hregs1.trans (SymState.regsPreserved nchPres1 s1 _) (fun _ h => h) (by decide)
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil nchMemNil1 s1 _ a).trans (hmem1 a)
    have hultP : BitVec.ult (hMsgW0 ans >>> ((55#64 : Word).toNat % 64)) 416#64 =
        decide ((extractPos ans).toNat < POS_LIMIT) := by
      rw [nch_bv_ult_eq, show (416#64 : Word).toNat = 416 from rfl]
      exact decide_eq_decide.mpr (nch_pos_word ans)
    by_cases hp : (extractPos ans).toNat < POS_LIMIT
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 14) := by
        simp only [s2, SymState.toState_pc, nchSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_x10,
          hultP, hp, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 0xc#64
        rwa [show BitVec.ofNat 64 (4 * 11) + 0xc#64 = BitVec.ofNat 64 (4 * 14) by decide] at hrel
      have hs2_x5 : s2.getReg .x5 = 0x1000#64 :=
        (SymState.regsPreserved nchPres1 s1 _ .x5 (by decide)).trans hs1_x5
      -- 3. nchBlk2 (7 steps): check W2 < BGS_LIM4 (t2 = BGS_LIM4 afterwards)
      have hobl2 : nchSym2.res.obligs s2 := by
        simp only [Result.obligs, nchSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs2_x5]
        decide
      have hst2 := symRun_reloc nchSym2 nchIndep2 hsub2 s2 hs2_pc hobl2
      set s3 := nchSym2.res.st.toState s2
        (nchSym2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64))
      have hregs3 : RegsPreserved bgsCheckHMsgClob s s3 :=
        hregs2.trans (SymState.regsPreserved nchPres2 s2 _) (fun _ h => h) (by decide)
      have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil nchMemNil2 s2 _ a).trans (hmem2 a)
      have hult2 : BitVec.ult (hMsgW2 ans) 0xffffd7b576743000#64 =
          decide ((hMsgW2 ans).toNat < BGS_LIM4) := by
        rw [nch_bv_ult_eq, nch_lim4_word]
      have hs2_m2 : s2.getMem (0x1000#64 + 592#64) = hMsgW2 ans := (hmem2 _).trans hm2'
      by_cases hw2 : (hMsgW2 ans).toNat < BGS_LIM4
      · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 21) := by
          simp only [s3, SymState.toState_pc, nchSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_x5, hs2_m2,
            hult2, hw2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0x1c#64
          rwa [show BitVec.ofNat 64 (4 * 14) + 0x1c#64 = BitVec.ofNat 64 (4 * 21) by decide] at hrel
        have hs3_x5 : s3.getReg .x5 = 0x1000#64 :=
          (SymState.regsPreserved nchPres2 s2 _ .x5 (by decide)).trans hs2_x5
        have hs3_x7 : s3.getReg .x7 = 0xffffd7b576743000#64 := by
          simp [s3, nchSym2.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval]
        -- 4. nchBlk3 (2 steps): a0 = sltu(W3, BGS_LIM4)
        have hobl3 : nchSym3.res.obligs s3 := by
          simp only [Result.obligs, nchSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval,
            hs3_x5]
          decide
        have hst3 := symRun_reloc nchSym3 nchIndep3 hsub3 s3 hs3_pc hobl3
        set s4 := nchSym3.res.st.toState s3
          (nchSym3.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
        have hregs4 : RegsPreserved bgsCheckHMsgClob s s4 :=
          hregs3.trans (SymState.regsPreserved nchPres3 s3 _) (fun _ h => h) (by decide)
        have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
          (SymState.memEq_of_nil nchMemNil3 s3 _ a).trans (hmem3 a)
        have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 23) := by
          simp only [s4, SymState.toState_pc, nchSym3.res, E.eval, BinOp.eval, CmpOp.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) 8#64
        have hult3 : BitVec.ult (hMsgW3 ans) 0xffffd7b576743000#64 =
            decide ((hMsgW3 ans).toNat < BGS_LIM4) := by
          rw [nch_bv_ult_eq, nch_lim4_word]
        have hs3_m3 : s3.getMem (0x1000#64 + 600#64) = hMsgW3 ans := (hmem3 _).trans hm3'
        have hs4_x10 : s4.getReg .x10 = (if hmsgGateOk ans then 1#64 else 0#64) := by
          simp only [s4, SymState.toState_getReg, nchSym3.res, RegFile.get, E.eval, BinOp.eval, hs3_x5, hs3_m3,
            hs3_x7, hult3]
          by_cases hw3 : (hMsgW3 ans).toNat < BGS_LIM4
          · rw [if_pos (decide_eq_true hw3), if_pos (show hmsgGateOk ans from ⟨hg, hw2, hw3, hp⟩)]; rfl
          · rw [if_neg (fun h => hw3 (of_decide_eq_true h)),
              if_neg (show ¬ hmsgGateOk ans from fun h => hw3 h.2.2.1)]; rfl
        -- 5. ret (1 step)
        have hstRet := Steps.of_ret hcode 23 hretOk_code s4 hs4_pc
        set t := s4.setPC (s4.getReg .x1 &&& ~~~1#64)
        refine ⟨24, 24, t, by decide, by decide,
          Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hstRet) rfl rfl,
          by change s4.getReg .x1 &&& ~~~1#64 = _; rw [hregs4 .x1 (by decide)],
          by dsimp only [t]; rw [MachineState.getReg_setPC]; exact hs4_x10,
          hregs4.trans (setPC_regsPreserved [] s4 _) (fun _ h => h) (by simp),
          fun a => by dsimp only [t]; rw [MachineState.getMem_setPC, hmem4]⟩
      · have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 24) := by
          simp only [s3, SymState.toState_pc, nchSym2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs2_x5, hs2_m2,
            hult2, hw2, decide_false, Bool.not_false, ↓reduceIte]
          have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) 0x28#64
          rwa [show BitVec.ofNat 64 (4 * 14) + 0x28#64 = BitVec.ofNat 64 (4 * 24) by decide] at hrel
        obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := nch_fail_finish hcode hsubFail hretFail_code s3 hs3_pc
        have his : ¬ hmsgGateOk ans := fun h => hw2 h.2.1
        refine ⟨23, 23, t, by decide, by decide,
          Steps.of_eq (((hst0.trans hst1).trans hst2).trans hstF) rfl rfl,
          htpc.trans (congrArg (· &&& ~~~1#64) (hregs3 .x1 (by decide))),
          by simp [htx10, his],
          hregs3.trans hrf (fun _ h => h) (by decide),
          fun a => (hmf a).trans (hmem3 a)⟩
    · have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 24) := by
        simp only [s2, SymState.toState_pc, nchSym1.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hs1_x10,
          hultP, hp, decide_false, Bool.not_false, ↓reduceIte]
        have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) 0x34#64
        rwa [show BitVec.ofNat 64 (4 * 11) + 0x34#64 = BitVec.ofNat 64 (4 * 24) by decide] at hrel
      obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := nch_fail_finish hcode hsubFail hretFail_code s2 hs2_pc
      have his : ¬ hmsgGateOk ans := fun h => hp h.2.2.2
      refine ⟨16, 16, t, by decide, by decide,
        Steps.of_eq ((hst0.trans hst1).trans hstF) rfl rfl,
        htpc.trans (congrArg (· &&& ~~~1#64) (hregs2 .x1 (by decide))),
        by simp [htx10, his],
        hregs2.trans hrf (fun _ h => h) (by decide),
        fun a => (hmf a).trans (hmem2 a)⟩
  · have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 24) := by
      simp only [s1, SymState.toState_pc, nchSym0.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm0', hm1', hult0,
        hg, decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_pc0 base 0x60#64
    obtain ⟨t, hstF, htpc, htx10, hrf, hmf⟩ := nch_fail_finish hcode hsubFail hretFail_code s1 hs1_pc
    have his : ¬ hmsgGateOk ans := fun h => hg h.1
    refine ⟨13, 13, t, by decide, by decide,
      Steps.of_eq (hst0.trans hstF) rfl rfl,
      htpc.trans (congrArg (· &&& ~~~1#64) (hregs1 .x1 (by decide))),
      by simp [htx10, his],
      hregs1.trans hrf (fun _ h => h) (by decide),
      fun a => (hmf a).trans (hmem1 a)⟩

end NewCheckHMsgSec

set_option maxRecDepth 100000 in
theorem bgsCheckHMsgCode_eq_new : bgsCheckHMsgCode = newCheckHMsgCode := by decide

/-- Verified relocatable RV64IM specification for `bgs_check_hmsg` (`26` insns, `≤ 24` steps = cycles,
    0 writes; the statement keeps the bound `42`): `a0 = 1` iff `hmsgGateOk ans`, i.e. iff
    `decodeHMsg ans` accepts (`decodeHMsg_isSome_iff_gateOk`). -/
theorem bgsCheckHMsg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base bgsCheckHMsgCode)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 42 ∧ c ≤ 42 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if hmsgGateOk ans then 1#64 else 0#64) ∧
      RegsPreserved bgsCheckHMsgClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  rw [bgsCheckHMsgCode_eq_new] at hcode
  exact newCheckHMsg_spec hcode ans s hpc hm0 hm1 hm2 hm3

section NewExtractRanksSec

/-- The 38-word `bgs_extract_ranks`; word `34` is the relative call `jal t0, select` into the V9 select
routine, and words `32..33` are `V9Select.anchorCode`. -/
def newExtractRanksCodeFor (call : BitVec 32) : List (BitVec 32) := [
  0x000012b7#32, 0x33028313#32, 0x4e828513#32, 0x2502b383#32, 0x02a50e33#32, 0x03ce0e33#32,
  0x03c3f3b3#32, 0x00000e93#32, 0x00400f13#32, 0x02a3ffb3#32, 0x001e9593#32, 0x00b305b3#32,
  0x01f59023#32, 0x02a3d3b3#32, 0x001e8e93#32, 0xffeec4e3#32, 0x2582b383#32, 0x03c3f3b3#32,
  0x00800f13#32, 0x02a3ffb3#32, 0x001e9593#32, 0x00b305b3#32, 0x01f59023#32, 0x02a3d3b3#32,
  0x001e8e93#32, 0xffeec4e3#32, 0xfffe8e93#32, 0x001e9593#32, 0x00b305b3#32, 0x0005df83#32,
  0x009fd393#32, 0x00239393#32, 0x002383b3#32, 0x5ce3de03#32, call, 0x00759023#32,
  0xfc0e9ce3#32, 0x00008067#32
]

/-! ### Copied helper lemmas (private in `CodebookHelpers`) -/

private theorem ner_pc_setPC (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
private theorem ner_getHalfword_setPC (s : MachineState) (p a : Word) :
    (s.setPC p).getHalfword a = s.getHalfword a := rfl

private theorem ner_rv64_divu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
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

private theorem ner_rv64_remu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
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

private theorem ner_accessValid_ranks_hw {idx : Nat} (hidx : idx < 8) :
    accessValid (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) 2 = true := by
  rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 2
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem ner_ranks_addr_ne {a b : Nat} (ha : a < 8) (hb : b < 8) (hne : a ≠ b) :
    ADDR_RANKS + BitVec.ofNat 64 (2 * a) ≠ ADDR_RANKS + BitVec.ofNat 64 (2 * b) := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem ner_bv_ofNat_shl1_eq {k : Nat} (_hk : 2 * k < 2 ^ 64) :
    (BitVec.ofNat 64 k <<< ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (2 * k) := by
  simpa [show (1#64 : Word).toNat % 64 = 1 by rfl, show 2 ^ 1 = 2 by decide, Nat.mul_comm] using bv_ofNat_shl k 1

private theorem ner_decode_sh_x11_x31_0 : decodeInstruction 0x01f59023#32 = some (.base (.SH .x11 .x31 0#12)) := rfl
private theorem ner_decode_lhu_x31_x11_0 : decodeInstruction 0x0005df83#32 = some (.base (.LHU .x31 .x11 0#12)) := rfl
private theorem ner_decode_sh_x11_x7_0 : decodeInstruction 0x00759023#32 = some (.base (.SH .x11 .x7 0#12)) := rfl

private theorem ner_setHalfword_ranks_mem (s : MachineState) {idx : Nat} (hidx : idx < 8) (h : BitVec 16) :
    MemEqOutside bgsExtractRanksMem s (s.setHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) h) := by
  apply setHalfword_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1330, 0x1340) (by simp [bgsExtractRanksMem])
  rw [heq, alignToDword_toNat, show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

private theorem ner_bgs_n4_word : (820473236361216#64 : Word) = BitVec.ofNat 64 BGS_N4 := by decide
private theorem ner_bgs_np_word : (5352#64 : Word) = BitVec.ofNat 64 BGS_NP := by decide

private theorem ner_d180Sel_lt (k : Nat) : d180Sel k < 2 ^ 16 := by
  unfold d180Sel
  have h1 := (d180SelData.getD (2 * k) 0#8).isLt
  have h2 := (d180SelData.getD (2 * k + 1) 0#8).isLt
  omega

private theorem ner_jal_x5 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x5 off))) :
    Steps image s 1 1 ((s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  refine Steps.step hf ?_ (Steps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]

private abbrev nerSelectLookupClob : List Reg := [.x5, .x11, .x29] ++ V9Select.Clob

/-- The return address `base + 4 * 35` after the call at word `34` is even. -/
private theorem ner_alignedReturn (base : Word) (hal : base.toNat % 4 = 0) :
    (base + 140#64) &&& ~~~1#64 = base + 140#64 := by
  let x := base + 140#64
  have ha : x.toNat % 2 = 0 := by
    change ((base + 140#64).toNat) % 2 = 0
    rw [BitVec.toNat_add]
    change ((base.toNat + 140) % 2 ^ 64) % 2 = 0
    omega
  have hb : x &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 1).trans ha
  change x &&& ~~~1#64 = x
  calc
    x &&& ~~~1#64 = (x &&& ~~~1#64) ||| (x &&& 1#64) := by rw [hb, BitVec.or_zero]
    _ = x := by rw [← BitVec.and_or_distrib_left, BitVec.not_or_self, BitVec.and_allOnes]

private theorem ner_selBlockOffset (k : Nat) (hk : k < 5352) :
    (BitVec.ofNat 64 k >>> 9) <<< 2 = BitVec.ofNat 64 (4 * (k / 512)) := by
  have shift : BitVec.ofNat 64 k >>> 9 = BitVec.ofNat 64 (k / 512) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (by omega : k < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : k / 512 < 2 ^ 64)]
  rw [shift, bv_ofNat_shl]
  congr 1
  omega

/-! ### Straight-line blocks -/

/-- A concrete instance, used only to slice out the call-free blocks. -/
private def nerCode : List (BitVec 32) := newExtractRanksCodeFor 0x000002ef#32

private def nerBlkInit : List (BitVec 32) := (nerCode.drop 0).take 9
private def nerBlkL0A  : List (BitVec 32) := (nerCode.drop 9).take 3
private def nerBlkL0B  : List (BitVec 32) := (nerCode.drop 13).take 3
private def nerBlkMid  : List (BitVec 32) := (nerCode.drop 16).take 3
private def nerBlkM1   : List (BitVec 32) := (nerCode.drop 26).take 3
private def nerBlkM2   : List (BitVec 32) := (nerCode.drop 30).take 2
private def nerBlkM3   : List (BitVec 32) := (nerCode.drop 36).take 1

shrincs_block nerSymInit := symRun {} nerBlkInit 0x1000#64 11
shrincs_block nerSymL0A  := symRun {} nerBlkL0A 0x1000#64 6
shrincs_block nerSymL0B  := symRun {} nerBlkL0B 0x1000#64 6
shrincs_block nerSymMid  := symRun {} nerBlkMid 0x1000#64 5
shrincs_block nerSymM1   := symRun {} nerBlkM1 0x1000#64 4
shrincs_block nerSymM2   := symRun {} nerBlkM2 0x1000#64 4
shrincs_block nerSymM3   := symRun {} nerBlkM3 0x1000#64 4

private theorem nerIndepInit : allPcIndep nerBlkInit = true := rfl
private theorem nerIndepL0A  : allPcIndep nerBlkL0A = true := rfl
private theorem nerIndepL0B  : allPcIndep nerBlkL0B = true := rfl
private theorem nerIndepMid  : allPcIndep nerBlkMid = true := rfl
private theorem nerIndepM1   : allPcIndep nerBlkM1 = true := rfl
private theorem nerIndepM2   : allPcIndep nerBlkM2 = true := rfl
private theorem nerIndepM3   : allPcIndep nerBlkM3 = true := rfl

private theorem nerPresInit : regFilePreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] nerSymInit.res.st.regs = true := rfl
private theorem nerPresL0A  : regFilePreserved [.x11, .x31] nerSymL0A.res.st.regs = true := rfl
private theorem nerPresL0B  : regFilePreserved [.x7, .x29] nerSymL0B.res.st.regs = true := rfl
private theorem nerPresMid  : regFilePreserved [.x7, .x30] nerSymMid.res.st.regs = true := rfl
private theorem nerPresM1   : regFilePreserved [.x11, .x29] nerSymM1.res.st.regs = true := rfl
private theorem nerPresM2   : regFilePreserved [.x7] nerSymM2.res.st.regs = true := rfl
private theorem nerPresM3   : regFilePreserved [] nerSymM3.res.st.regs = true := rfl

private theorem nerMemNilInit : nerSymInit.res.st.mem = [] := rfl
private theorem nerMemNilL0A  : nerSymL0A.res.st.mem = [] := rfl
private theorem nerMemNilL0B  : nerSymL0B.res.st.mem = [] := rfl
private theorem nerMemNilMid  : nerSymMid.res.st.mem = [] := rfl
private theorem nerMemNilM1   : nerSymM1.res.st.mem = [] := rfl
private theorem nerMemNilM2   : nerSymM2.res.st.mem = [] := rfl
private theorem nerMemNilM3   : nerSymM3.res.st.mem = [] := rfl

/-! ### The base-`5352` digit loop (words `9..15` and `19..25`) -/

/-- Generic 4-iteration base-`BGS_NP` rank extraction loop (used identically for loops 0 and 1). -/
private theorem ner_radix_loop {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (loopOff : Nat) (hloop : loopOff < 100) (hsh_code : code[loopOff + 3]? = some 0x01f59023#32)
    (hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * loopOff)) nerBlkL0A)
    (hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * (loopOff + 4))) nerBlkL0B)
    (idxBase v : Nat) (hv : v < BGS_N4) (hidxBase : idxBase + 4 ≤ 8) :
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
    have hv64 : v < 2 ^ 64 := lt_trans hv (by decide)
    have hvk64 : v / BGS_NP ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv64
    -- 1. nerBlkL0A (3 steps, 6 cyc): x31 = (v / NP^k) % NP, x11 = ADDR_RANKS + 2*(idxBase+k)
    have hstA := symRun_reloc nerSymL0A nerIndepL0A hsubA s hpc trivial
    set s1 := nerSymL0A.res.st.toState s
      (nerSymL0A.res.pc.eval s + (base + BitVec.ofNat 64 (4 * loopOff) - 0x1000#64))
    have hregs1 : RegsPreserved [.x11, .x31] s s1 := SymState.regsPreserved nerPresL0A s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil nerMemNilL0A s _
    have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * (loopOff + 3)) := by
      simp only [s1, SymState.toState_pc, nerSymL0A.res, E.eval, BinOp.eval, CmpOp.eval]
      have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * loopOff)) 0xc#64
      have hadd : BitVec.ofNat 64 (4 * loopOff) + 0xc#64 = BitVec.ofNat 64 (4 * (loopOff + 3)) := by
        rw [show (0xc#64 : Word) = BitVec.ofNat 64 12 by rfl, bv_ofNat_add,
            show 4 * loopOff + 12 = 4 * (loopOff + 3) by omega]
      rwa [hadd] at hrel
    have hs1_x31 : s1.getReg .x31 = BitVec.ofNat 64 ((v / BGS_NP ^ k) % BGS_NP) := by
      simp only [s1, SymState.toState_getReg, nerSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx7, hx10]
      exact ner_rv64_remu_ofNat _ _ hvk64 bgsNP_pos (by decide)
    have hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k)) := by
      simp only [s1, SymState.toState_getReg, nerSymL0A.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx6, hx29]
      rw [ner_bv_ofNat_shl1_eq (by omega)]
    -- 2. sh x31, 0(x11) (1 step, 1 cyc)
    have hfetch_sh : fetch image s1 = some (.base (.SH .x11 .x31 0#12)) := by
      rw [CodeAt.fetch_at hcode (loopOff + 3) 0x01f59023#32 hsh_code s1 hs1_pc, ner_decode_sh_x11_x31_0]
    have hvalid_sh : accessValid (s1.getReg .x11 + signExtend12 0#12) 2 = true := by
      rw [hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact ner_accessValid_ranks_hw (by omega)
    have hstSh := Steps.of_sh hfetch_sh hvalid_sh
    set s2 := (s1.setHalfword (s1.getReg .x11 + signExtend12 0#12) ((s1.getReg .x31).truncate 16)).setPC
      (s1.pc + 4#64)
    have hregs2 : RegsPreserved [.x11, .x31] s s2 :=
      hregs1.trans ((setHalfword_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _)
        (fun _ h => h) (by simp)) (fun _ h => h) (by simp)
    have hmem2_out : MemEqOutside bgsExtractRanksMem s s2 := fun a ha => by
      have h1 := ner_setHalfword_ranks_mem s1 (idx := idxBase + k) (by omega) ((s1.getReg .x31).truncate 16) a ha
      simp only [s2, MachineState.getMem_setPC, hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      exact h1.trans (hmem1 a)
    have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * (loopOff + 4)) := by
      simp only [s2, ner_pc_setPC, hs1_pc]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add,
          show 4 * (loopOff + 3) + 4 = 4 * (loopOff + 4) by omega]
    have hs2_hw_eq : (s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * (idxBase + k)))).toNat =
        (v / BGS_NP ^ k) % BGS_NP := by
      simp only [s2, ner_getHalfword_setPC, hs1_x11, hs1_x31,
        show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_eq, bv_truncate16_ofNat_toNat
        (lt_trans (Nat.mod_lt _ bgsNP_pos) (by decide))]
    have hs2_hw_ne : ∀ idx < 8, idx ≠ idxBase + k →
        s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) =
          s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx)) := by
      intro idx hidx hne
      simp only [s2, ner_getHalfword_setPC, hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      rw [getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (ner_ranks_addr_ne hidx (by omega) hne)]
      unfold MachineState.getHalfword; rw [hmem1]
    -- 3. nerBlkL0B (3 steps, 6 cyc): x7 := x7 / NP, x29 := x29 + 1, blt x29, x30, loop
    have hstB := symRun_reloc nerSymL0B nerIndepL0B hsubB s2 hs2_pc trivial
    set s3 := nerSymL0B.res.st.toState s2
      (nerSymL0B.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (loopOff + 4)) - 0x1000#64))
    have hregs3 : RegsPreserved [.x7, .x11, .x29, .x31] s s3 :=
      hregs2.trans (SymState.regsPreserved nerPresL0B s2 _) (by decide) (by decide)
    have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil nerMemNilL0B s2 _
    have hmem3_out : MemEqOutside bgsExtractRanksMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2_out a ha)
    have hs2_x7 : s2.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ k) := (hregs2 .x7 (by decide)).trans hx7
    have hs2_x10 : s2.getReg .x10 = BitVec.ofNat 64 BGS_NP := (hregs2 .x10 (by decide)).trans hx10
    have hs2_x29 : s2.getReg .x29 = BitVec.ofNat 64 (idxBase + k) := (hregs2 .x29 (by decide)).trans hx29
    have hs2_x30 : s2.getReg .x30 = BitVec.ofNat 64 (idxBase + 4) := (hregs2 .x30 (by decide)).trans hx30
    have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (v / BGS_NP ^ (k + 1)) := by
      simp only [s3, SymState.toState_getReg, nerSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x7, hs2_x10]
      rw [ner_rv64_divu_ofNat _ _ hvk64 bgsNP_pos (by decide), Nat.div_div_eq_div_mul, ← pow_succ]
    have hk_add : BitVec.ofNat 64 (idxBase + k) + 1#64 = BitVec.ofNat 64 (idxBase + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add, show idxBase + k + 1 = idxBase + (k + 1) by omega]
    have hs3_x29 : s3.getReg .x29 = BitVec.ofNat 64 (idxBase + (k + 1)) := by
      simp only [s3, SymState.toState_getReg, nerSymL0B.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hk_add]
    have hbr : BitVec.slt (BitVec.ofNat 64 (idxBase + (k + 1))) (BitVec.ofNat 64 (idxBase + 4)) =
        decide (idxBase + (k + 1) < idxBase + 4) := bv_ofNat_slt (by omega) (by omega)
    cases rem with
    | zero =>
      have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * (loopOff + 7)) := by
        simp only [s3, SymState.toState_pc, nerSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hs2_x30, hk_add, hbr,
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
        simp only [s3, SymState.toState_pc, nerSymL0B.res, E.eval, BinOp.eval, CmpOp.eval, hs2_x29, hs2_x30, hk_add, hbr,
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
      refine ⟨t, Steps.of_eq (((hstA.trans hstSh).trans hstB).trans hstTail)
          (by simp only [nerSymL0A.res, nerSymL0B.res]; try omega)
          (by simp only [nerSymL0A.res, nerSymL0B.res]; try omega),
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

/-! ### Select-table lookup loop `ber_m` (words `26..36`): `RANKS[i] ← d180Sel RANKS[i]`, `i = 7 .. 0` -/

private theorem ner_rankSlotAddress {image : Image} {base : Word}
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) nerBlkM1)
    (n : Nat) (s : MachineState) (hn : n < 8)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 26))
    (hx6 : s.getReg .x6 = ADDR_RANKS) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (n + 1)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 29) ∧
      t.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧ RegsPreserved [.x11, .x29] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  -- 1. M1 (3 steps): x29 := n, x11 := ADDR_RANKS + 2n
  have hst1 := symRun_reloc nerSymM1 nerIndepM1 hsubM1 s hpc trivial
  set s1 := nerSymM1.res.st.toState s (nerSymM1.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 26) - 0x1000#64))
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil nerMemNilM1 s s1.pc
  have hregs1 : RegsPreserved [.x11, .x29] s s1 := SymState.regsPreserved nerPresM1 s s1.pc
  have hdec : BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := bv_ofNat_add_neg1 (by omega)
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 29) := by
    simp only [s1, SymState.toState_pc, nerSymM1.res, E.eval]
    have hrel := bv_reloc_pc base (BitVec.ofNat 64 (4 * 26)) 0xc#64
    rwa [show BitVec.ofNat 64 (4 * 26) + 0xc#64 = BitVec.ofNat 64 (4 * 29) by decide] at hrel
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 n := by
    simp only [s1, SymState.toState_getReg, nerSymM1.res, RegFile.get, E.eval, BinOp.eval, hx29, hdec]
  have hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    simp only [s1, SymState.toState_getReg, nerSymM1.res, RegFile.get, E.eval, BinOp.eval, hx6, hx29, hdec]
    rw [show (1#64 : Word).toNat % 64 = 1 from rfl, bv_ofNat_shl n 1]
    congr 2; omega
  have hs : Steps image s 3 3 s1 := hst1
  exact ⟨s1, hs, hs1_pc, hs1_x11, hs1_x29, hregs1, hmem1⟩

private theorem ner_rankSlotLoad {image : Image} {base : Word} {call : BitVec 32}
    (hcode : CodeAt image base (newExtractRanksCodeFor call))
    (n k : Nat) (s1 : MachineState) (hn : n < 8) (hk : k < 5352)
    (hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 29))
    (hs1_x11 : s1.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n))
    (hw : (s1.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = k) :
    ∃ t, Steps image s1 1 1 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 30) ∧
      t.getReg .x31 = BitVec.ofNat 64 k ∧ RegsPreserved [.x31] s1 t ∧
      (∀ a, t.getMem a = s1.getMem a) := by
  have hlhu1_code : (newExtractRanksCodeFor call)[29]? = some 0x0005df83#32 := rfl
  -- 2. lhu x31, 0(x11) (1 step): x31 := k
  have hf_lhu : fetch image s1 = some (.base (.LHU .x31 .x11 0#12)) := by
    rw [CodeAt.fetch_at hcode 29 _ hlhu1_code s1 hs1_pc, ner_decode_lhu_x31_x11_0]
  have haddr1 : s1.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    rw [hs1_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
  have hst2 := Steps.of_lhu hf_lhu (by rw [haddr1]; exact ner_accessValid_ranks_hw (by omega))
  set s2 := (s1.setReg .x31 ((s1.getHalfword (s1.getReg .x11 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64)
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := fun _ => rfl
  have hregs2 : RegsPreserved [.x31] s1 s2 := by
    intro r hr
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x31 r _
        (Ne.symm (by simpa using hr))]
  have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 30) := by
    change s1.pc + 4#64 = _; rw [hs1_pc, BitVec.add_assoc]; rfl
  have hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 (k) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr1]
    apply BitVec.eq_of_toNat_eq
    rw [bv_zeroExtend16_toNat, bv_ofNat_toNat_of_lt (by omega)]
    exact hw
  exact ⟨s2, hst2, hs2_pc, hs2_x31, hregs2, hmem2⟩

private theorem ner_rankSlotShift {image : Image} {base : Word}
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) nerBlkM2)
    (k : Nat) (s2 : MachineState) (hk : k < 5352)
    (hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 30))
    (hs2_x31 : s2.getReg .x31 = BitVec.ofNat 64 k) :
    ∃ t, Steps image s2 2 2 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 32) ∧
      t.getReg .x7 = BitVec.ofNat 64 (4 * (k / 512)) ∧ RegsPreserved [.x7] s2 t ∧
      (∀ a, t.getMem a = s2.getMem a) := by
  -- 3. M2 computes the byte offset of the anchor.
  have hst3 := symRun_reloc nerSymM2 nerIndepM2 hsubM2 s2 hs2_pc trivial
  set s3 := nerSymM2.res.st.toState s2 (nerSymM2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil nerMemNilM2 s2 s3.pc
  have hshiftRegs : RegsPreserved [.x7] s2 s3 := SymState.regsPreserved nerPresM2 s2 s3.pc
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 32) := by
    simp only [s3, SymState.toState_pc, nerSymM2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) 0x8#64
  have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (4 * (k / 512)) := by
    simp only [s3, SymState.toState_getReg, nerSymM2.res, RegFile.get, E.eval, BinOp.eval, hs2_x31]
    exact ner_selBlockOffset k hk
  have hs : Steps image s2 2 2 s3 := hst3
  exact ⟨s3, hs, hs3_pc, hs3_x7, hshiftRegs, hmem3⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem ner_loadRankIndex {image : Image} {base : Word} {call : BitVec 32}
    (hcode : CodeAt image base (newExtractRanksCodeFor call))
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) nerBlkM1)
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) nerBlkM2)
    (n k : Nat) (s : MachineState) (hn : n < 8) (hk : k < 5352)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 26))
    (hx6 : s.getReg .x6 = ADDR_RANKS) (hx29 : s.getReg .x29 = BitVec.ofNat 64 (n + 1))
    (hw : (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = k) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = base + BitVec.ofNat 64 (4 * 32) ∧
      t.getReg .x7 = BitVec.ofNat 64 (4 * (k / 512)) ∧ t.getReg .x31 = BitVec.ofNat 64 k ∧
      t.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧ RegsPreserved nerSelectLookupClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨u, run1, pc1, hu11, hu29, hregs1, hmem1⟩ := ner_rankSlotAddress hsubM1 n s hn hpc hx6 hx29
  have hu : (u.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * n))).toNat = k := by
    unfold MachineState.getHalfword at hw ⊢
    rw [hmem1]
    exact hw
  obtain ⟨v, run2, pc2, hv31, hregs2, hmem2⟩ := ner_rankSlotLoad hcode n k u hn hk pc1 hu11 hu
  obtain ⟨t, run3, pc3, ht7, hregs3, hmem3⟩ := ner_rankSlotShift hsubM2 k v hk pc2 hv31
  have hregs12 : RegsPreserved [.x11, .x29, .x31] s v := hregs1.trans hregs2 (by decide) (by decide)
  have ht11 := (hregs3 .x11 (by decide)).trans ((hregs2 .x11 (by decide)).trans hu11)
  have ht29 := (hregs3 .x29 (by decide)).trans ((hregs2 .x29 (by decide)).trans hu29)
  have ht31 := (hregs3 .x31 (by decide)).trans hv31
  exact ⟨t, (run1.trans run2).trans run3, pc3, ht7, ht31, ht11, ht29,
    hregs12.trans hregs3 (by decide) (by decide), fun a => (hmem3 a).trans ((hmem2 a).trans (hmem1 a))⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem ner_callSelect {image : Image} {base selBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base (newExtractRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 34) + signExtend21 off = selBase)
    (hv9 : CodeAt image selBase v9SelectCode)
    (hsubAnchor : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) V9Select.anchorCode)
    (k : Nat) (s3 : MachineState) (hk : k < 5352)
    (hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 32))
    (hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (4 * (k / 512)))
    (hs3_x31 : s3.getReg .x31 = BitVec.ofNat 64 k)
    (hsp : s3.getReg .x2 = SEL_BASE) (hsel : SelTableAt s3) :
    ∃ (s4 : MachineState) (cost : Nat), Steps image s3 (3 + cost) (3 + cost) s4 ∧
      cost ≤ 4 + v9MaxWalkCycles ∧ s4.pc = base + BitVec.ofNat 64 (4 * 35) ∧
      s4.getReg .x7 = BitVec.ofNat 64 (d180Sel k) ∧ s4.getReg .x11 = s3.getReg .x11 ∧
      s4.getReg .x29 = s3.getReg .x29 ∧ RegsPreserved nerSelectLookupClob s3 s4 ∧
      (∀ a, s4.getMem a = s3.getMem a) := by
  have hcall_code : (newExtractRanksCodeFor call)[34]? = some call := rfl
  obtain ⟨sa, hstA, hpcA', hblockA, hposA, hregsA, hmemA⟩ :=
    V9Select.prepareAnchor hsubAnchor k hk hs3_pc hs3_x7 hsp hsel
  have hpcA : sa.pc = base + BitVec.ofNat 64 (4 * 34) := by
    rw [hpcA']
    exact V9Select.offset_add base 32 2
  have hf_call : fetch image sa = some (.base (.JAL .x5 off)) := by
    rw [CodeAt.fetch_at hcode 34 _ hcall_code sa hpcA, hcall]
  have hstJ := ner_jal_x5 hf_call
  set sj := (sa.setReg .x5 (sa.pc + 4#64)).setPC (sa.pc + signExtend21 off)
  have hpcJ : sj.pc = selBase := by
    change sa.pc + signExtend21 off = _
    rw [hpcA, hdest]
  have hregsJ' : RegsPreserved nerSelectLookupClob sa sj :=
    (setReg_regsPreserved (clob := nerSelectLookupClob) (by decide) sa _).trans
      (setPC_regsPreserved [] _ _) (fun _ x => x) (by simp)
  have hregsJ : RegsPreserved nerSelectLookupClob s3 sj :=
    hregsA.trans hregsJ' (by decide) (fun _ x => x)
  have hmemJ : ∀ a, sj.getMem a = s3.getMem a := hmemA
  have hselJ := hsel.of_getMem_eq fun a _ => hmemJ a
  obtain ⟨s4, cost, hst4, hcost4, hpc4, hrank4, hregs4', hmem4'⟩ :=
    V9Select.selectRun hv9 k hk hpcJ
      ((show sj.getReg .x7 = sa.getReg .x7 from rfl).trans hblockA)
      ((show sj.getReg .x28 = sa.getReg .x28 from rfl).trans hposA)
      ((show sj.getReg .x31 = sa.getReg .x31 from rfl).trans ((hregsA .x31 (by decide)).trans hs3_x31))
      ((hregsJ .x2 (by decide)).trans hsp) hselJ
  have hregs4 : RegsPreserved nerSelectLookupClob s3 s4 :=
    hregsJ.trans hregs4' (fun _ x => x) (by decide)
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := fun a => (hmem4' a).trans (hmemJ a)
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 35) := by
    rw [hpc4]
    have hlink : sj.getReg .x5 = sa.pc + 4#64 := rfl
    rw [hlink, hpcA, BitVec.add_assoc]
    exact ner_alignedReturn base hcode.2.1
  have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (d180Sel k) := by
    apply BitVec.eq_of_toNat_eq
    rw [hrank4, bv_ofNat_toNat_of_lt (lt_trans (ner_d180Sel_lt _) (by decide))]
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
private theorem ner_storeSelectedRank {image : Image} {base : Word} {call : BitVec 32}
    (hcode : CodeAt image base (newExtractRanksCodeFor call))
    (hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) nerBlkM3)
    (n k : Nat) (s4 : MachineState) (hn : n < 8)
    (hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 35))
    (hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 (d180Sel k))
    (hs4_x11 : s4.getReg .x11 = ADDR_RANKS + BitVec.ofNat 64 (2 * n))
    (hs4_x29 : s4.getReg .x29 = BitVec.ofNat 64 n) :
    ∃ t, Steps image s4 2 2 t ∧
      t.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 37) else base + BitVec.ofNat 64 (4 * 26)) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat) ∧
      RegsPreserved [] s4 t ∧ MemEqOutside bgsExtractRanksMem s4 t := by
  have hsh_code : (newExtractRanksCodeFor call)[35]? = some 0x00759023#32 := rfl
  -- 5. Store the selected rank in its original slot.
  have hf_sh : fetch image s4 = some (.base (.SH .x11 .x7 0#12)) := by
    rw [CodeAt.fetch_at hcode 35 _ hsh_code s4 hs4_pc, ner_decode_sh_x11_x7_0]
  have haddr4 : s4.getReg .x11 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * n) := by
    rw [hs4_x11, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
  have hst5 := Steps.of_sh hf_sh (by rw [haddr4]; exact ner_accessValid_ranks_hw (by omega))
  set s5 := (s4.setHalfword (s4.getReg .x11 + signExtend12 0#12) ((s4.getReg .x7).truncate 16)).setPC
    (s4.pc + 4#64)
  have hregs5 : RegsPreserved [] s4 s5 :=
    (setHalfword_regsPreserved [] s4 (s4.getReg .x11 + signExtend12 0#12)
      ((s4.getReg .x7).truncate 16)).trans (setPC_regsPreserved [] _ _) (by simp) (by simp)
  have hmem5 : MemEqOutside bgsExtractRanksMem s4 s5 := fun a ha => by
    simp only [s5, MachineState.getMem_setPC, haddr4]
    exact ner_setHalfword_ranks_mem s4 (idx := n) hn ((s4.getReg .x7).truncate 16) a ha
  have hs5_pc : s5.pc = base + BitVec.ofNat 64 (4 * 36) := by
    change s4.pc + 4#64 = _; rw [hs4_pc, BitVec.add_assoc]; rfl
  have hs5_hw : ∀ i < 8, (s5.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
      if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
    intro i hi
    simp only [s5, ner_getHalfword_setPC, haddr4]
    by_cases hin : i = n
    · subst hin
      rw [if_pos rfl, getHalfword_setHalfword_eq, hs4_x7, bv_truncate16_ofNat_toNat (ner_d180Sel_lt _)]
    · rw [if_neg hin, getHalfword_setHalfword_ne _ _ _ _
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
        (ner_ranks_addr_ne hi (by omega) hin)]
  have hs5_x29 : s5.getReg .x29 = BitVec.ofNat 64 n := by
    have := (setHalfword_regsPreserved [] s4 (s4.getReg .x11 + signExtend12 0#12)
      ((s4.getReg .x7).truncate 16)) .x29 (by simp)
    simp only [s5, MachineState.getReg_setPC]; rw [this, hs4_x29]
  -- 6. M3 (1 step): bnez x29, ber_m
  have hst6 : Steps image s5 1 1 _ := symRun_reloc nerSymM3 nerIndepM3 hsubM3 s5 hs5_pc trivial
  set s6 := nerSymM3.res.st.toState s5 (nerSymM3.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 36) - 0x1000#64))
  have hmem6_eq : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil nerMemNilM3 s5 _
  have hbranchRegs : RegsPreserved [] s5 s6 := SymState.regsPreserved nerPresM3 s5 _
  have hregs6 : RegsPreserved [] s4 s6 :=
    hregs5.trans hbranchRegs (fun _ h => h) (by simp)
  have hmem6 : MemEqOutside bgsExtractRanksMem s4 s6 := fun a ha => (hmem6_eq a).trans (hmem5 a ha)
  have hs6_hw : ∀ i < 8, (s6.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
      if i = n then d180Sel k else (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat := by
    intro i hi; unfold MachineState.getHalfword; rw [hmem6_eq]; exact hs5_hw i hi
  have hs6_x29 : s6.getReg .x29 = BitVec.ofNat 64 n :=
    (hbranchRegs .x29 (by simp)).trans hs5_x29
  have hpc6 : s6.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 37) else base + BitVec.ofNat 64 (4 * 26)) := by
    by_cases hz : n = 0
    · have hzero : (BitVec.ofNat 64 n != 0#64) = false := by rw [hz]; decide
      simp only [s6, SymState.toState_pc, nerSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29, hzero, hz, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 36)) 0x4#64
    · have hne0 : (BitVec.ofNat 64 n != 0#64) = true := by
        rw [bne_iff_ne]; intro h
        have hh := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at hh
        exact hz hh
      simp only [s6, SymState.toState_pc, nerSymM3.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x29, hz, hne0, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 36)) 0xffffffffffffffd8#64
  have hstep6 : Steps image s5 1 1 s6 := hst6
  have hrun : Steps image s4 2 2 s6 := hst5.trans hstep6
  exact ⟨s6, hrun, hpc6, hs6_x29, hs6_hw, hregs6, hmem6⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem ner_m_one {image : Image} {base selBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base (newExtractRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 34) + signExtend21 off = selBase)
    (hv9 : CodeAt image selBase v9SelectCode)
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) nerBlkM1)
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) nerBlkM2)
    (hsubAnchor : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) V9Select.anchorCode)
    (hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) nerBlkM3)
    (rk : Nat → Nat) (hrk : ∀ i < 8, rk i < BGS_NP)
    (n : Nat) (s : MachineState) (hn : n < 8)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 26))
    (hx6 : s.getReg .x6 = ADDR_RANKS) (hsp : s.getReg .x2 = SEL_BASE)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (n + 1))
    (hlo : ∀ i < n + 1, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i)
    (hsel : SelTableAt s) :
    ∃ (t : MachineState) (cost : Nat),
      Steps image s cost cost t ∧ cost ≤ RANK_LOOKUP_MAX ∧
      t.pc = (if n = 0 then base + BitVec.ofNat 64 (4 * 37) else base + BitVec.ofNat 64 (4 * 26)) ∧
      t.getReg .x29 = BitVec.ofNat 64 n ∧
      (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat =
        if i = n then d180Sel (rk n) else (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat) ∧
      RegsPreserved nerSelectLookupClob s t ∧ MemEqOutside bgsExtractRanksMem s t := by
  have hk : rk n < 5352 := hrk n hn
  obtain ⟨u, hstart, hpcu, hu7, hu31, hu11, hu29, hureg, humem⟩ :=
    ner_loadRankIndex hcode hsubM1 hsubM2 n (rk n) s hn hk hpc hx6 hx29 (hlo n (by omega))
  obtain ⟨v, cost, hmiddle, hcost, hpcv, hv7, hv11, hv29, hvreg, hvmem⟩ :=
    ner_callSelect hcode hcall hdest hv9 hsubAnchor (rk n) u hk hpcu hu7 hu31
      ((hureg .x2 (by decide)).trans hsp) (hsel.of_getMem_eq fun a _ => humem a)
  obtain ⟨t, hfinish, hpc', hcnt, hslots, htreg, htmem⟩ :=
    ner_storeSelectedRank hcode hsubM3 n (rk n) v hn hpcv hv7 (hv11.trans hu11) (hv29.trans hu29)
  have hm : ∀ a, v.getMem a = s.getMem a := fun a => (hvmem a).trans (humem a)
  have hr : RegsPreserved nerSelectLookupClob s t :=
    (hureg.trans hvreg (fun _ h => h) (fun _ h => h)).trans htreg (fun _ h => h) (by simp)
  refine ⟨t, 6 + (3 + cost) + 2, (hstart.trans hmiddle).trans hfinish,
    by unfold RANK_LOOKUP_MAX; omega, hpc', hcnt, ?_, hr, fun a ha => (htmem a ha).trans (hm a)⟩
  intro i hi
  rw [hslots i hi]
  unfold MachineState.getHalfword
  rw [hm]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem ner_m_loop {image : Image} {base selBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base (newExtractRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 34) + signExtend21 off = selBase)
    (hv9 : CodeAt image selBase v9SelectCode)
    (hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) nerBlkM1)
    (hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) nerBlkM2)
    (hsubAnchor : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) V9Select.anchorCode)
    (hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) nerBlkM3)
    (rk : Nat → Nat) (hrk : ∀ i < 8, rk i < BGS_NP) :
    ∀ (n : Nat) (s : MachineState), 1 ≤ n → n ≤ 8 →
      s.pc = base + BitVec.ofNat 64 (4 * 26) →
      s.getReg .x6 = ADDR_RANKS →
      s.getReg .x2 = SEL_BASE →
      s.getReg .x29 = BitVec.ofNat 64 n →
      (∀ i < n, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = rk i) →
      (∀ i, n ≤ i → i < 8 → (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) →
      SelTableAt s →
      ∃ (t : MachineState) (cost : Nat),
        Steps image s cost cost t ∧ cost ≤ n * RANK_LOOKUP_MAX ∧
        t.pc = base + BitVec.ofNat 64 (4 * 37) ∧
        (∀ i < 8, (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = d180Sel (rk i)) ∧
        RegsPreserved nerSelectLookupClob s t ∧
        MemEqOutside bgsExtractRanksMem s t := by
  intro n
  induction n with
  | zero => intro s h1 _; omega
  | succ n ih =>
    intro s _ hn8 hpc hx6 hsp hx29 hlo hhi hsel
    obtain ⟨u, cost, hs, hc, hpcu, hcnt, hslots, hregs, hmem⟩ :=
      ner_m_one hcode hcall hdest hv9 hsubM1 hsubM2 hsubAnchor hsubM3 rk hrk n s
        (by omega) hpc hx6 hsp hx29 hlo hsel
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
          (hsel.of_memEqOutside hmem (by
            intro rng hrng; simp only [bgsExtractRanksMem, List.mem_singleton] at hrng; subst hrng
            unfold SEL_LO; decide))
      exact ⟨t, cost + tail, hs.trans hst, by rw [Nat.succ_mul]; omega, htpc, htw,
        hregs.trans hregs' (fun _ h => h) (fun _ h => h), hmem.trans hmem'⟩

/-! ### Main specification -/

/-- Extract eight radix digits and decode their ranks from the V9 table (38-word routine). -/
theorem newExtractRanks_spec {image : Image} {base selBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base (newExtractRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 34) + signExtend21 off = selBase)
    (hv9 : CodeAt image selBase v9SelectCode)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (hsel : SelTableAt s) (hsp : s.getReg .x2 = SEL_BASE) :
    ∃ (t : MachineState) (cost : Nat),
      Steps image s (69 + cost) (129 + cost) t ∧ cost ≤ 8 * RANK_LOOKUP_MAX ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ idx : Fin BGS_R,
        (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val) ∧
      RegsPreserved bgsExtractRanksClob s t ∧
      MemEqOutside bgsExtractRanksMem s t := by
  have hlen : (newExtractRanksCodeFor call).length = 38 := rfl
  have hsh0_code : (newExtractRanksCodeFor call)[12]? = some 0x01f59023#32 := rfl
  have hsh1_code : (newExtractRanksCodeFor call)[22]? = some 0x01f59023#32 := rfl
  have hret_code : (newExtractRanksCodeFor call)[37]? = some 0x00008067#32 := rfl
  have hsubInit : CodeAt image base nerBlkInit := by
    have piece := CodeAt.sub hcode 0 9 (by rw [hlen]; decide)
    rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] at piece
    exact piece
  have hsubL0A : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) nerBlkL0A :=
    CodeAt.sub hcode 9 3 (by rw [hlen]; decide)
  have hsubL0B : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) nerBlkL0B :=
    CodeAt.sub hcode 13 3 (by rw [hlen]; decide)
  have hsubMid : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) nerBlkMid :=
    CodeAt.sub hcode 16 3 (by rw [hlen]; decide)
  have hsubL1A : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) nerBlkL0A :=
    CodeAt.sub hcode 19 3 (by rw [hlen]; decide)
  have hsubL1B : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) nerBlkL0B :=
    CodeAt.sub hcode 23 3 (by rw [hlen]; decide)
  have hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 26)) nerBlkM1 :=
    CodeAt.sub hcode 26 3 (by rw [hlen]; decide)
  have hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) nerBlkM2 :=
    CodeAt.sub hcode 30 2 (by rw [hlen]; decide)
  have hsubAnchor : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) V9Select.anchorCode :=
    CodeAt.sub hcode 32 2 (by rw [hlen]; decide)
  have hsubM3 : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) nerBlkM3 :=
    CodeAt.sub hcode 36 1 (by rw [hlen]; decide)
  have hm2' : s.getMem 0x1250#64 = hMsgW2 ans := hm2
  have hm3' : s.getMem 0x1258#64 = hMsgW3 ans := hm3
  -- 1. nerBlkInit (9 steps, 18 cyc): t0 = 0x1000, t1 = RANKS, a0 = 5352, t3 = 5352^4,
  --    t2 = DIG[2] % 5352^4, t4 = 0, t5 = 4
  have hobl0 : nerSymInit.res.obligs s := by simp [Result.obligs, nerSymInit.res, Oblig.all]
  have hstInit := symRun_reloc nerSymInit nerIndepInit hsubInit s hpc hobl0
  set s1 := nerSymInit.res.st.toState s (nerSymInit.res.pc.eval s + (base - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s s1 :=
    SymState.regsPreserved nerPresInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil nerMemNilInit s _
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 9) := by
    simp only [s1, SymState.toState_pc, nerSymInit.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc0 base 0x24#64
  have hs1_x7 : s1.getReg .x7 = BitVec.ofNat 64 (((hMsgW2 ans).toNat % BGS_N4) / BGS_NP ^ 0) := by
    simp only [s1, SymState.toState_getReg, nerSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hm2',
      pow_zero, Nat.div_one]
    conv_lhs => rw [show hMsgW2 ans = BitVec.ofNat 64 (hMsgW2 ans).toNat by simp, ner_bgs_n4_word]
    exact ner_rv64_remu_ofNat _ _ (hMsgW2 ans).isLt bgsN4_pos (by decide)
  -- 2. Loop 0 (28 steps, 52 cyc)
  obtain ⟨s2, hstL0, hs2_pc, hs2_x29, hhw0, _, hregsL0, hmemL0⟩ :=
    ner_radix_loop hcode 9 (by decide) hsh0_code hsubL0A hsubL0B 0 ((hMsgW2 ans).toNat % BGS_N4)
      (Nat.mod_lt _ bgsN4_pos) (by decide) 4 0 s1 rfl (by decide) hs1_pc
      (by simp [s1, nerSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_RANKS])
      hs1_x7
      (by simp [s1, nerSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ner_bgs_np_word])
      (by simp [s1, nerSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
      (by simp [s1, nerSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hregs2 : RegsPreserved bgsExtractRanksClob s s2 :=
    hregs1.trans hregsL0 (by decide) (by decide)
  have hmem2 : MemEqOutside bgsExtractRanksMem s s2 := fun a ha => (hmemL0 a ha).trans (hmem1 a)
  have hs2_x5 : s2.getReg .x5 = 0x1000#64 :=
    (hregsL0 .x5 (by decide)).trans (by simp [s1, nerSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hs2_x28 : s2.getReg .x28 = 820473236361216#64 :=
    (hregsL0 .x28 (by decide)).trans (by simp [s1, nerSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hs2_m3 : s2.getMem (0x1000#64 + 600#64) = hMsgW3 ans := by
    rw [hmem2 (0x1000#64 + 600#64) (by
      intro r hr; simp only [bgsExtractRanksMem, List.mem_singleton] at hr; subst hr
      left; decide)]
    exact hm3'
  -- 3. nerBlkMid (3 steps, 6 cyc): t2 = DIG[3] % t3, t5 = 8
  have hoblMid : nerSymMid.res.obligs s2 := by
    simp only [Result.obligs, nerSymMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, hs2_x5]
    decide
  have hstMid := symRun_reloc nerSymMid nerIndepMid hsubMid s2 hs2_pc hoblMid
  set s3 := nerSymMid.res.st.toState s2
    (nerSymMid.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
  have hregs3 : RegsPreserved bgsExtractRanksClob s s3 :=
    hregs2.trans (SymState.regsPreserved nerPresMid s2 _) (fun _ h => h) (by decide)
  have hmem3_eq : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil nerMemNilMid s2 _
  have hmem3 : MemEqOutside bgsExtractRanksMem s s3 := fun a ha => (hmem3_eq a).trans (hmem2 a ha)
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
    simp only [s3, SymState.toState_pc, nerSymMid.res, E.eval, BinOp.eval, CmpOp.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 16)) 0xc#64
  have hs3_x7 : s3.getReg .x7 = BitVec.ofNat 64 (((hMsgW3 ans).toNat % BGS_N4) / BGS_NP ^ 0) := by
    simp only [s3, SymState.toState_getReg, nerSymMid.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
      hs2_x5, hs2_x28, hs2_m3, pow_zero, Nat.div_one]
    conv_lhs => rw [show hMsgW3 ans = BitVec.ofNat 64 (hMsgW3 ans).toNat by simp, ner_bgs_n4_word]
    exact ner_rv64_remu_ofNat _ _ (hMsgW3 ans).isLt bgsN4_pos (by decide)
  have hs3_x6 : s3.getReg .x6 = ADDR_RANKS :=
    (SymState.regsPreserved nerPresMid s2 _ .x6 (by decide)).trans
      ((hregsL0 .x6 (by decide)).trans (by simp [s1, nerSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ADDR_RANKS]))
  -- 4. Loop 1 (28 steps, 52 cyc)
  obtain ⟨s4, hstL1, hs4_pc, hs4_x29, hhw1, hprev1, hregsL1, hmemL1⟩ :=
    ner_radix_loop hcode 19 (by decide) hsh1_code hsubL1A hsubL1B 4 ((hMsgW3 ans).toNat % BGS_N4)
      (Nat.mod_lt _ bgsN4_pos) (by decide) 4 0 s3 rfl (by decide) hs3_pc hs3_x6
      hs3_x7
      ((SymState.regsPreserved nerPresMid s2 _ .x10 (by decide)).trans
        ((hregsL0 .x10 (by decide)).trans (by simp [s1, nerSymInit.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, ner_bgs_np_word])))
      ((SymState.regsPreserved nerPresMid s2 _ .x29 (by decide)).trans hs2_x29)
      (by simp [s3, nerSymMid.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval])
  have hregs4 : RegsPreserved bgsExtractRanksClob s s4 :=
    hregs3.trans hregsL1 (fun _ h => h) (by decide)
  have hmem4 : MemEqOutside bgsExtractRanksMem s s4 := hmem3.trans hmemL1
  have hranks4 : ∀ idx : Fin BGS_R,
      (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (extractRank ans idx).val := by
    intro idx
    have hidx8 : idx.val < 8 := idx.isLt
    unfold extractRank
    by_cases h4 : idx.val < 4
    · simp only [h4, ↓reduceIte]
      rw [hprev1 idx.val (by omega)]
      have hget3 : s3.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)) =
          s2.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)) := by
        unfold MachineState.getHalfword; rw [hmem3_eq]
      rw [hget3]
      simpa [Nat.zero_add] using hhw0 idx.val h4
    · simp only [h4, ↓reduceIte]
      have h1 := hhw1 (idx.val - 4) (by omega)
      simpa [show 4 + 0 + (idx.val - 4) = idx.val by omega] using h1
  have hrk : ∀ i < 8, extractRankNat ans i < BGS_NP := fun i hi => by
    unfold extractRankNat; rw [dif_pos (by unfold BGS_R; omega)]; exact (extractRank ans _).isLt
  have hhw4 : ∀ i < 8, (s4.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * i))).toNat = extractRankNat ans i := by
    intro i hi
    unfold extractRankNat; rw [dif_pos (by unfold BGS_R; omega)]
    exact hranks4 ⟨i, by unfold BGS_R; omega⟩
  have hsel4 : SelTableAt s4 := hsel.of_memEqOutside hmem4 (by
    intro rng hrng; simp only [bgsExtractRanksMem, List.mem_singleton] at hrng; subst hrng; unfold SEL_LO; decide)
  -- 5. Select-table lookup loop
  obtain ⟨t6, cost, hstM, hcostM, ht6pc, ht6hw, hregsM, hmemM⟩ :=
    ner_m_loop hcode hcall hdest hv9 hsubM1 hsubM2 hsubAnchor hsubM3 (extractRankNat ans) hrk 8 s4
      (by decide) le_rfl hs4_pc (hregsL1 .x6 (by decide) |>.trans hs3_x6)
      (hregs4 .x2 (by decide) |>.trans hsp) hs4_x29 hhw4 (fun i h1 h2 => by omega) hsel4
  -- 6. ret
  have hstRet := Steps.of_ret hcode 37 hret_code t6 ht6pc
  refine ⟨t6.setPC (t6.getReg .x1 &&& ~~~1#64), cost,
    Steps.of_eq (((((hstInit.trans hstL0).trans hstMid).trans hstL1).trans hstM).trans hstRet)
      (by simp only [nerSymInit.res, nerSymMid.res]; omega)
      (by simp only [nerSymInit.res, nerSymMid.res]; omega), hcostM,
    by change t6.getReg .x1 &&& ~~~1#64 = _; rw [hregsM .x1 (by decide), hregs4 .x1 (by decide)], ?_,
    (hregs4.trans hregsM (fun _ h => h) (by intro r; cases r <;> decide)).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp),
    fun a ha => by rw [MachineState.getMem_setPC]; exact (hmemM a ha).trans (hmem4 a ha)⟩
  intro idx
  rw [ner_getHalfword_setPC, ht6hw idx.val idx.isLt]
  unfold extractRankNat; rw [dif_pos idx.isLt]
  exact d180SelByte_d180SelFin _




end NewExtractRanksSec

set_option maxRecDepth 100000 in
theorem bgsExtractRanksCodeFor_eq_new (call : BitVec 32) :
    bgsExtractRanksCodeFor call = newExtractRanksCodeFor call := rfl

/-- Extract eight radix digits and decode their ranks from the V9 table (`38`-word routine). -/
theorem bgsExtractRanks_spec {image : Image} {base selBase : Word} {call : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image base (bgsExtractRanksCodeFor call))
    (hcall : decodeInstruction call = some (.base (.JAL .x5 off)))
    (hdest : base + BitVec.ofNat 64 (4 * 34) + signExtend21 off = selBase)
    (hv9 : CodeAt image selBase v9SelectCode)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (hsel : SelTableAt s) (hsp : s.getReg .x2 = SEL_BASE) :
    ∃ (t : MachineState) (cost : Nat),
      Steps image s (69 + cost) (129 + cost) t ∧ cost ≤ 8 * RANK_LOOKUP_MAX ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ idx : Fin BGS_R,
        (t.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val) ∧
      RegsPreserved bgsExtractRanksClob s t ∧
      MemEqOutside bgsExtractRanksMem s t := by
  rw [bgsExtractRanksCodeFor_eq_new] at hcode
  exact newExtractRanks_spec hcode hcall hdest hv9 ans s hpc hm2 hm3 hsel hsp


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

set_option maxRecDepth 100000 in
theorem bgsUnrankCode_eq_new : bgsUnrankCode = newUnrankCode := by decide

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
  rw [bgsUnrankCode_eq_new] at hcode
  exact newUnrank_spec hcode rank s hpc hx10 hdp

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
      k ≤ 15429 ∧ c ≤ 15429 ∧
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
      k ≤ 15429 ∧ c ≤ 15429 ∧
      Steps image s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      BgsDpTableAt t ∧
      RegsPreserved bgsBuildDpClob s t ∧
      MemEqOutside bgsBuildDpMem s t := by
  rw [bgsBuildDpCode_eq_new] at hcode
  exact newBuildDp_spec hcode s hpc hccap


end ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
