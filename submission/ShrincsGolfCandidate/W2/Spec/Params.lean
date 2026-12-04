import ShrincsGolf

/-!
# Wave 2 (`S = 4,228 B`) Frozen Parameters

All concrete constants, wire sizes, layer heights, byte offsets, compression counts, and retry
cutoffs for the clean-room Wave 2 candidate.
-/

namespace ShrincsGolfCandidate.W2.Spec
open ShrincsGolf

/-! ### Wire sizes (bytes) -/

def R_BYTES : Nat := 17
def POW_CTR_BYTES : Nat := 4

def FORS_K : Nat := 8
/-- Height of the 6 long FORS trees `t = 0..5`. -/
def FORS_A : Nat := 14
/-- Height of the 2 short FORS trees `t = 6, 7` (leaf index = low 13 bits of the 14-bit field). -/
def FORS_A_SHORT : Nat := 13
/-- Number of long FORS trees (`t < FORS_K_LONG` are long, the rest short). -/
def FORS_K_LONG : Nat := 6
def FORS_K_SHORT : Nat := 2
def FORS_LEAVES : Nat := 2 ^ FORS_A
def FORS_PAIRS : Nat := 2 ^ (FORS_A - 1)
def FORS_LEAVES_SHORT : Nat := 2 ^ FORS_A_SHORT
def FORS_PAIRS_SHORT : Nat := 2 ^ (FORS_A_SHORT - 1)
def FORS_TREE_BYTES : Nat := (1 + FORS_A) * 16
def FORS_TREE_BYTES_SHORT : Nat := (1 + FORS_A_SHORT) * 16
def FORS_BYTES : Nat := FORS_K_LONG * FORS_TREE_BYTES + FORS_K_SHORT * FORS_TREE_BYTES_SHORT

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

/-- Byte offset of each field in the 4,228-byte signature. -/
def OFF_R : Nat := 0
def OFF_POW_CTR : Nat := 17
def OFF_FORS : Nat := 21
/-- Byte offset of the first short FORS tree (`t = 6`): `21 + 6 * 240`. -/
def OFF_FORS_SHORT : Nat := 1461
def OFF_HT_L0 : Nat := 1909
def OFF_HT_L1 : Nat := 2376
def OFF_HT_L2 : Nat := 2843
def OFF_HT_L3 : Nat := 3310
def OFF_HT_L4 : Nat := 3777

def SIG_BYTES : Nat := 4228

def W2_SIZES : Sizes := ⟨SIG_BYTES⟩

/-! ### Grinding thresholds and retry cutoffs -/

/-- `H_msg` PoW acceptance threshold: `powVal < 128` (probability `128 / 2^24 = 2^-17`). -/
def POW_THRESH : Nat := 128

/-- PoW retry cutoff `T_pow = 40,400,000 < 2^32` (half failure budget `≤ 2^-129`). -/
def T_POW : Nat := 40400000

/-- WOTS+C retry cutoff `T_wots = 7,000,000 < 2^24` (half failure budget `≤ 2^-129`). -/
def T_WOTS : Nat := 7000000

/-! ### Exact compression counts -/

def R_COMPRESSIONS : Nat := 2
def FORS_TREE_COMPRESSIONS : Nat := FORS_PAIRS + FORS_LEAVES + (FORS_LEAVES - 1)
def FORS_TREE_COMPRESSIONS_SHORT : Nat :=
  FORS_PAIRS_SHORT + FORS_LEAVES_SHORT + (FORS_LEAVES_SHORT - 1)
def FORS_ROOTS_COMPRESSIONS : Nat := 3
def FORS_SIGN_COMPRESSIONS : Nat :=
  FORS_K_LONG * FORS_TREE_COMPRESSIONS + FORS_K_SHORT * FORS_TREE_COMPRESSIONS_SHORT +
    FORS_ROOTS_COMPRESSIONS
def FORS_VERIFY_COMPRESSIONS : Nat :=
  FORS_K_LONG * (1 + FORS_A) + FORS_K_SHORT * (1 + FORS_A_SHORT) + FORS_ROOTS_COMPRESSIONS

def WOTS_PK_COMPRESSIONS : Nat := 6
def WOTS_LEAF_COMPRESSIONS : Nat := WOTS_PAIRS + WOTS_ELL * WOTS_MAX_STEP + WOTS_PK_COMPRESSIONS
def WOTS_VERIFY_CHAIN_STEPS : Nat := WOTS_ELL * WOTS_MAX_STEP - WOTS_TARGET_SUM
def WOTS_VERIFY_COMPRESSIONS : Nat := 1 + WOTS_VERIFY_CHAIN_STEPS + WOTS_PK_COMPRESSIONS

def xmssTreeCompressions (hp : Nat) : Nat :=
  2 ^ hp * WOTS_LEAF_COMPRESSIONS + (2 ^ hp - 1)

def KEYGEN_COMPRESSIONS : Nat := xmssTreeCompressions 8

def HT_SIGN_DET_COMPRESSIONS : Nat :=
  4 * xmssTreeCompressions 9 + xmssTreeCompressions 8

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
    R_BYTES + POW_CTR_BYTES + FORS_BYTES +
      layerSigBytes 9 + layerSigBytes 9 + layerSigBytes 9 +
      layerSigBytes 9 + layerSigBytes 8 = SIG_BYTES := by
  decide

theorem layer_offsets_exact :
    OFF_R + R_BYTES = OFF_POW_CTR ∧
    OFF_POW_CTR + POW_CTR_BYTES = OFF_FORS ∧
    OFF_FORS + FORS_BYTES = OFF_HT_L0 ∧
    OFF_HT_L0 + layerSigBytes 9 = OFF_HT_L1 ∧
    OFF_HT_L1 + layerSigBytes 9 = OFF_HT_L2 ∧
    OFF_HT_L2 + layerSigBytes 9 = OFF_HT_L3 ∧
    OFF_HT_L3 + layerSigBytes 9 = OFF_HT_L4 ∧
    OFF_HT_L4 + layerSigBytes 8 = SIG_BYTES := by
  decide

theorem fors_short_offset_exact :
    OFF_FORS + FORS_K_LONG * FORS_TREE_BYTES = OFF_FORS_SHORT ∧
    OFF_FORS_SHORT + FORS_K_SHORT * FORS_TREE_BYTES_SHORT = OFF_HT_L0 := by
  decide

theorem ht_total_height_eq :
    layerHeight ⟨0, by omega⟩ + layerHeight ⟨1, by omega⟩ +
      layerHeight ⟨2, by omega⟩ + layerHeight ⟨3, by omega⟩ +
      layerHeight ⟨4, by omega⟩ = HT_TOTAL_HEIGHT := by
  decide

theorem t_pow_lt_u32 : T_POW < 2 ^ 32 := by decide
theorem t_wots_lt_u24 : T_WOTS < 2 ^ 24 := by decide

theorem compression_constants_exact :
    FORS_SIGN_COMPRESSIONS = 286715 ∧
    FORS_VERIFY_COMPRESSIONS = 121 ∧
    WOTS_VERIFY_CHAIN_STEPS = 600 ∧
    WOTS_VERIFY_COMPRESSIONS = 607 ∧
    KEYGEN_COMPRESSIONS = 326911 ∧
    HT_SIGN_DET_COMPRESSIONS = 2942203 ∧
    SIGN_DET_COMPRESSIONS = 3228920 ∧
    HT_VERIFY_MAX_COMPRESSIONS = 3079 ∧
    VERIFY_MAX_COMPRESSIONS = 3201 ∧
    VERIFY_MAX_CYCLES = 845600 := by
  decide

theorem verify_compression_limit_holds :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_COMPRESSIONS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * SIG_BYTES := by
  decide

theorem keygen_within_budget : KEYGEN_COMPRESSIONS ≤ BUDGET_KEYGEN := by
  decide

end ShrincsGolfCandidate.W2.Spec
