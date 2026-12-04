import ShrincsGolf

/-!
# Wave 2 (`S = 4,243 B`) Frozen Parameters

All concrete constants, wire sizes, layer heights, byte offsets, compression counts, and retry
cutoffs for the clean-room Wave 2 candidate.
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

def FORS_K : Nat := 8
def FORS_A : Nat := 14
def FORS_LEAVES : Nat := 2 ^ FORS_A
def FORS_PAIRS : Nat := 2 ^ (FORS_A - 1)
def FORS_TREE_BYTES : Nat := (1 + FORS_A) * 16
def FORS_BYTES : Nat := FORS_K * FORS_TREE_BYTES

def WOTS_W : Nat := 64
def WOTS_MAX_STEP : Nat := 63
def WOTS_ELL : Nat := 20
def WOTS_PAIRS : Nat := 10
def WOTS_B0 : Nat := 8
def WOTS_TARGET_SUM : Nat := 660
def WOTS_CTR_BYTES : Nat := 3
def WOTS_SIG_BYTES : Nat := WOTS_ELL * 16

def HT_LAYERS : Nat := 5
def HT_TOTAL_HEIGHT : Nat := 43

/-- Bottom-to-top hypertree layer heights `(9, 9, 9, 8, 8)`. -/
def layerHeight : Fin 5 → Nat
  | ⟨0, _⟩ => 9
  | ⟨1, _⟩ => 9
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 8
  | ⟨4, _⟩ => 8

/-- Number of remaining tree-index bits above layer `l`: `(34, 25, 16, 8, 0)`. -/
def layerTreeBits : Fin 5 → Nat
  | ⟨0, _⟩ => 34
  | ⟨1, _⟩ => 25
  | ⟨2, _⟩ => 16
  | ⟨3, _⟩ => 8
  | ⟨4, _⟩ => 0

/-- Cumulative bit shift into the 43-bit `pos` before layer `l`: `(0, 9, 18, 27, 35)`. -/
def layerPosShift : Fin 5 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 9
  | ⟨2, _⟩ => 18
  | ⟨3, _⟩ => 27
  | ⟨4, _⟩ => 35

/-- Wire size of one hypertree layer `(wotsCtr[3] || WOTS[320] || auth[16*hp])`. -/
def layerSigBytes (hp : Nat) : Nat :=
  WOTS_CTR_BYTES + WOTS_SIG_BYTES + 16 * hp

/-- Byte offset of each field in the 4,243-byte signature. -/
def OFF_R : Nat := 0
def OFF_FORS : Nat := 20
def OFF_HT_L0 : Nat := 1940
def OFF_HT_L1 : Nat := 2407
def OFF_HT_L2 : Nat := 2874
def OFF_HT_L3 : Nat := 3341
def OFF_HT_L4 : Nat := 3792

def SIG_BYTES : Nat := 4243

def W2_SIZES : Sizes := ⟨SIG_BYTES⟩

/-! ### Grinding thresholds and retry cutoffs -/

/-- `H_msg` PoW acceptance threshold: `powVal < 110` (probability `110 / 2^24`). -/
def POW_THRESH : Nat := 110

/-- PoW retry cutoff `T_pow = 41,026,688 = 0x2720480 < 2^26` (half failure budget `≤ 2^-129`). -/
def T_POW : Nat := 41026688

/-- WOTS+C retry cutoff `T_wots = 7,000,000 < 2^24` (half failure budget `≤ 2^-129`). -/
def T_WOTS : Nat := 7000000

/-! ### Exact compression counts -/

def R_COMPRESSIONS : Nat := 2
def FORS_TREE_COMPRESSIONS : Nat := FORS_PAIRS + FORS_LEAVES + (FORS_LEAVES - 1)
def FORS_ROOTS_COMPRESSIONS : Nat := 3
def FORS_SIGN_COMPRESSIONS : Nat := FORS_K * FORS_TREE_COMPRESSIONS + FORS_ROOTS_COMPRESSIONS
def FORS_VERIFY_COMPRESSIONS : Nat := FORS_K * (1 + FORS_A) + FORS_ROOTS_COMPRESSIONS

def WOTS_PK_COMPRESSIONS : Nat := 6
def WOTS_LEAF_COMPRESSIONS : Nat := WOTS_PAIRS + WOTS_ELL * WOTS_MAX_STEP + WOTS_PK_COMPRESSIONS
def WOTS_VERIFY_CHAIN_STEPS : Nat := WOTS_ELL * WOTS_MAX_STEP - WOTS_TARGET_SUM
def WOTS_VERIFY_COMPRESSIONS : Nat := 1 + WOTS_VERIFY_CHAIN_STEPS + WOTS_PK_COMPRESSIONS

def xmssTreeCompressions (hp : Nat) : Nat :=
  2 ^ hp * WOTS_LEAF_COMPRESSIONS + (2 ^ hp - 1)

def KEYGEN_COMPRESSIONS : Nat := xmssTreeCompressions 8

def HT_SIGN_DET_COMPRESSIONS : Nat :=
  3 * xmssTreeCompressions 9 + 2 * xmssTreeCompressions 8

def SIGN_DET_COMPRESSIONS : Nat :=
  R_COMPRESSIONS + FORS_SIGN_COMPRESSIONS + HT_SIGN_DET_COMPRESSIONS

def HT_VERIFY_MAX_COMPRESSIONS : Nat :=
  HT_LAYERS * WOTS_VERIFY_COMPRESSIONS + HT_TOTAL_HEIGHT

def VERIFY_MAX_COMPRESSIONS : Nat :=
  1 + FORS_VERIFY_COMPRESSIONS + HT_VERIFY_MAX_COMPRESSIONS

def VERIFY_MAX_CYCLES : Nat := SIG_BYTES * VERIFICATION_CYCLES_PER_BYTE

/-! ### Exact parameter checks -/

theorem w2_sizes_valid : W2_SIZES.Valid := by
  decide

theorem sig_bytes_eq :
    RC_BYTES + FORS_BYTES +
      layerSigBytes 9 + layerSigBytes 9 + layerSigBytes 9 +
      layerSigBytes 8 + layerSigBytes 8 = SIG_BYTES := by
  decide

theorem layer_offsets_exact :
    OFF_R + RC_BYTES = OFF_FORS ∧
    OFF_FORS + FORS_BYTES = OFF_HT_L0 ∧
    OFF_HT_L0 + layerSigBytes 9 = OFF_HT_L1 ∧
    OFF_HT_L1 + layerSigBytes 9 = OFF_HT_L2 ∧
    OFF_HT_L2 + layerSigBytes 9 = OFF_HT_L3 ∧
    OFF_HT_L3 + layerSigBytes 8 = OFF_HT_L4 ∧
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
    FORS_SIGN_COMPRESSIONS = 327675 ∧
    FORS_VERIFY_COMPRESSIONS = 123 ∧
    WOTS_VERIFY_CHAIN_STEPS = 600 ∧
    WOTS_VERIFY_COMPRESSIONS = 607 ∧
    KEYGEN_COMPRESSIONS = 326911 ∧
    HT_SIGN_DET_COMPRESSIONS = 2615291 ∧
    SIGN_DET_COMPRESSIONS = 2942968 ∧
    HT_VERIFY_MAX_COMPRESSIONS = 3078 ∧
    VERIFY_MAX_COMPRESSIONS = 3202 ∧
    VERIFY_MAX_CYCLES = 848600 := by
  decide

theorem verify_compression_limit_holds :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_COMPRESSIONS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * SIG_BYTES := by
  decide

theorem keygen_within_budget : KEYGEN_COMPRESSIONS ≤ BUDGET_KEYGEN := by
  decide

end ShrincsGolfCandidate.W2.Spec
