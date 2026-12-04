import ShrincsGolf

/-!
# Wave 3 (`S = 3,987 B`, PORS+FP + WOTS+C) Frozen Parameters

All concrete constants, wire sizes, layer heights, byte offsets, compression counts, and retry
cutoffs for the PORS+FP (`A = 17, k = 9, m_max = 94`) + 5-layer WOTS+C `(9,9,9,9,8)` candidate.
-/

namespace ShrincsGolfCandidate.W2.Spec
open ShrincsGolf

/-! ### Wire sizes (bytes) -/

def R_BYTES : Nat := 17
def POW_CTR_BYTES : Nat := 4
/-- Wire bytes of the packed `(powCtr[26 bits] || R[134 bits])` field. -/
def RC_BYTES : Nat := 20
/-- Effective counter / randomizer bit widths inside the packed `RC` field. -/
def POW_CTR_BITS : Nat := 26
def R_BITS : Nat := 134

def PORS_A : Nat := 17
def PORS_K : Nat := 9
def PORS_LEAVES : Nat := 2 ^ PORS_A
def PORS_PAIRS : Nat := 2 ^ (PORS_A - 1)
def PORS_MAX_AUTH : Nat := 94
def PORS_SK_BYTES : Nat := PORS_K * 16
def PORS_AUTH_BYTES : Nat := PORS_MAX_AUTH * 16
def PORS_BYTES : Nat := (PORS_K + PORS_MAX_AUTH) * 16

def WOTS_W : Nat := 64
def WOTS_MAX_STEP : Nat := 63
def WOTS_ELL : Nat := 20
def WOTS_PAIRS : Nat := 10
def WOTS_B0 : Nat := 8
def WOTS_TARGET_SUM : Nat := 660
def WOTS_CTR_BYTES : Nat := 3
def WOTS_SIG_BYTES : Nat := WOTS_ELL * 16

def HT_LAYERS : Nat := 5
def HT_TOTAL_HEIGHT : Nat := 44

/-- Bottom-to-top hypertree layer heights `(9, 9, 9, 9, 8)`. -/
def layerHeight : Fin 5 → Nat
  | ⟨0, _⟩ => 9
  | ⟨1, _⟩ => 9
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 9
  | ⟨4, _⟩ => 8

/-- Number of remaining tree-index bits above layer `l`: `(35, 26, 17, 8, 0)`. -/
def layerTreeBits : Fin 5 → Nat
  | ⟨0, _⟩ => 35
  | ⟨1, _⟩ => 26
  | ⟨2, _⟩ => 17
  | ⟨3, _⟩ => 8
  | ⟨4, _⟩ => 0

/-- Cumulative bit shift into the 44-bit `pos` before layer `l`: `(0, 9, 18, 27, 36)`. -/
def layerPosShift : Fin 5 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 9
  | ⟨2, _⟩ => 18
  | ⟨3, _⟩ => 27
  | ⟨4, _⟩ => 36

/-- Wire size of one hypertree layer `(wotsCtr[3] || WOTS[320] || auth[16*hp])`. -/
def layerSigBytes (hp : Nat) : Nat :=
  WOTS_CTR_BYTES + WOTS_SIG_BYTES + 16 * hp

/-- Byte offset of each field in the 3,987-byte signature. -/
def OFF_R : Nat := 0
def OFF_PORS : Nat := 20
abbrev OFF_FORS : Nat := OFF_PORS
abbrev FORS_BYTES : Nat := PORS_BYTES
def OFF_PORS_AUTH : Nat := 20 + PORS_SK_BYTES
def OFF_HT_L0 : Nat := 1668
def OFF_HT_L1 : Nat := 2135
def OFF_HT_L2 : Nat := 2602
def OFF_HT_L3 : Nat := 3069
def OFF_HT_L4 : Nat := 3536

def SIG_BYTES : Nat := 3987

def W2_SIZES : Sizes := ⟨SIG_BYTES⟩

/-! ### Grinding thresholds and retry cutoffs -/

/-- 8-bit `H_msg` PoW acceptance threshold: `powVal < 78` (probability `78 / 256`). -/
def POW_THRESH : Nat := 78

/-- Joint `H_msg` PoW + PORS+FP retry cutoff `T_pow = 33,500,000 = 0x1FF2B60 < 2^26`
(half failure budget `≤ 2^-129` over all `2^256` messages). -/
def T_POW : Nat := 33500000

/-- WOTS+C retry cutoff `T_wots = 7,000,000 < 2^24` (half failure budget `≤ 2^-129`). -/
def T_WOTS : Nat := 7000000

/-! ### Exact compression counts -/

def R_COMPRESSIONS : Nat := 2
def PORS_SIGN_COMPRESSIONS : Nat := PORS_PAIRS + PORS_LEAVES + (PORS_LEAVES - 1)
def PORS_VERIFY_MAX_COMPRESSIONS : Nat := PORS_K + (PORS_K + PORS_MAX_AUTH - 1)
abbrev FORS_SIGN_COMPRESSIONS : Nat := PORS_SIGN_COMPRESSIONS
abbrev FORS_VERIFY_COMPRESSIONS : Nat := PORS_VERIFY_MAX_COMPRESSIONS

def WOTS_PK_COMPRESSIONS : Nat := 6
def WOTS_LEAF_COMPRESSIONS : Nat := WOTS_PAIRS + WOTS_ELL * WOTS_MAX_STEP + WOTS_PK_COMPRESSIONS
def WOTS_VERIFY_CHAIN_STEPS : Nat := WOTS_ELL * WOTS_MAX_STEP - WOTS_TARGET_SUM
def WOTS_VERIFY_COMPRESSIONS : Nat := 1 + WOTS_VERIFY_CHAIN_STEPS + WOTS_PK_COMPRESSIONS

def xmssTreeCompressions (hp : Nat) : Nat :=
  2 ^ hp * WOTS_LEAF_COMPRESSIONS + (2 ^ hp - 1)

def KEYGEN_COMPRESSIONS : Nat := xmssTreeCompressions 8

def HT_SIGN_DET_COMPRESSIONS : Nat :=
  4 * xmssTreeCompressions 9 + 1 * xmssTreeCompressions 8

def SIGN_DET_COMPRESSIONS : Nat :=
  R_COMPRESSIONS + PORS_SIGN_COMPRESSIONS + HT_SIGN_DET_COMPRESSIONS

def HT_VERIFY_MAX_COMPRESSIONS : Nat :=
  HT_LAYERS * WOTS_VERIFY_COMPRESSIONS + HT_TOTAL_HEIGHT

def VERIFY_MAX_COMPRESSIONS : Nat :=
  1 + PORS_VERIFY_MAX_COMPRESSIONS + HT_VERIFY_MAX_COMPRESSIONS

def VERIFY_MAX_CYCLES : Nat := SIG_BYTES * VERIFICATION_CYCLES_PER_BYTE

/-! ### Exact parameter checks -/

theorem w2_sizes_valid : W2_SIZES.Valid := by
  decide

theorem sig_bytes_eq :
    RC_BYTES + PORS_BYTES +
      layerSigBytes 9 + layerSigBytes 9 + layerSigBytes 9 +
      layerSigBytes 9 + layerSigBytes 8 = SIG_BYTES := by
  decide

theorem layer_offsets_exact :
    OFF_R + RC_BYTES = OFF_PORS ∧
    OFF_PORS + PORS_BYTES = OFF_HT_L0 ∧
    OFF_HT_L0 + layerSigBytes 9 = OFF_HT_L1 ∧
    OFF_HT_L1 + layerSigBytes 9 = OFF_HT_L2 ∧
    OFF_HT_L2 + layerSigBytes 9 = OFF_HT_L3 ∧
    OFF_HT_L3 + layerSigBytes 9 = OFF_HT_L4 ∧
    OFF_HT_L4 + layerSigBytes 8 = SIG_BYTES := by
  decide

theorem ht_total_height_eq :
    layerHeight ⟨0, by omega⟩ + layerHeight ⟨1, by omega⟩ +
      layerHeight ⟨2, by omega⟩ + layerHeight ⟨3, by omega⟩ +
      layerHeight ⟨4, by omega⟩ = HT_TOTAL_HEIGHT := by
  decide

theorem t_pow_lt_u32 : T_POW < 2 ^ 32 := by decide
theorem t_pow_lt_u26 : T_POW < 2 ^ 26 := by decide
theorem t_wots_lt_u24 : T_WOTS < 2 ^ 24 := by decide

theorem compression_constants_exact :
    PORS_SIGN_COMPRESSIONS = 327679 ∧
    PORS_VERIFY_MAX_COMPRESSIONS = 111 ∧
    WOTS_VERIFY_CHAIN_STEPS = 600 ∧
    WOTS_VERIFY_COMPRESSIONS = 607 ∧
    KEYGEN_COMPRESSIONS = 326911 ∧
    HT_SIGN_DET_COMPRESSIONS = 2942203 ∧
    SIGN_DET_COMPRESSIONS = 3269884 ∧
    HT_VERIFY_MAX_COMPRESSIONS = 3079 ∧
    VERIFY_MAX_COMPRESSIONS = 3191 ∧
    VERIFY_MAX_CYCLES = 797400 := by
  decide

theorem verify_compression_limit_holds :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_COMPRESSIONS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * SIG_BYTES := by
  decide

theorem keygen_within_budget : KEYGEN_COMPRESSIONS ≤ BUDGET_KEYGEN := by
  decide

end ShrincsGolfCandidate.W2.Spec
