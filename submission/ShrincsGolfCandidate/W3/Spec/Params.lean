import ShrincsGolf

/-!
# Wave 3 (`S = 3,939 B`) Frozen Parameters (`B2`)

Chained PORS+FP few-time signature (`c = 2`, no buckets, single tree of height `a = 17`, `k = 9`
selected leaves, Octopus cap `m_max = 92`, `H_msg` PoW `powVal < 37500` on 16 bits) on top of the
unchanged Wave 2 hypertree (`d = 5`, heights `(9, 9, 9, 8, 8)`, WOTS+C `w = 64`, `ℓ = 20`,
`b₀ = 8`) with WOTS+C target sum `670`.

Wire layout (every 16-byte node 16-byte aligned):
`R_lo[16] || CPORS[1616] || HT[2288] || rhc[4] || wotsCtr[5 × 3]`, where
`CPORS = chain[9 × 16] || octAuth[92 × 16]`,
`HT = 5 × (WOTS[320] || auth[16 * hp])` bottom-to-top and
`rhc = (R_hi4 & 0xF) | (ctr << 4)` (little-endian `u32`).
-/

namespace ShrincsGolfCandidate.W3.Spec
open ShrincsGolf

/-! ### Randomizer and `H_msg` counter -/

/-- The randomizer `R` is the first `132` bits of `H(qR sk msg)`. -/
def R_BITS : Nat := 132
def R_LO_BYTES : Nat := 16
/-- Width of the `H_msg` grinding counter stored in the upper 28 bits of `rhc`. -/
def CTR_BITS : Nat := 28
def RHC_BYTES : Nat := 4

/-! ### Chained PORS+FP -/

/-- Tree height (single tree, no buckets). -/
def CP_A : Nat := 17
/-- Chain length: leaf `= x_2`, revealed value `x_h` for `h ∈ {0, 1}`. -/
def CP_C : Nat := 2
def CP_K : Nat := 9
def CP_MMAX : Nat := 92
def CP_HEIGHT : Nat := CP_A
def CP_LEAVES : Nat := 2 ^ CP_HEIGHT
def CP_PAIRS : Nat := 2 ^ (CP_HEIGHT - 1)
def CP_BYTES : Nat := 16 * (CP_K + CP_MMAX)
/-- `H_msg` PoW acceptance threshold on the 16-bit field `d[48, 64)`: `powVal < 37500`. -/
def POW_THRESH : Nat := 37500

/-! ### WOTS+C and hypertree (unchanged from Wave 2 except the target sum) -/

def WOTS_W : Nat := 64
def WOTS_MAX_STEP : Nat := 63
def WOTS_ELL : Nat := 20
def WOTS_PAIRS : Nat := 10
def WOTS_B0 : Nat := 8
def WOTS_TARGET_SUM : Nat := 670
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

/-- Logical size of one hypertree layer including its counter (kept for the `Hypertree` API). -/
def layerSigBytes (hp : Nat) : Nat :=
  WOTS_CTR_BYTES + WOTS_SIG_BYTES + 16 * hp

/-- Wire size of the node part of one hypertree layer (`WOTS[320] || auth[16*hp]`). -/
def layerNodeBytes (hp : Nat) : Nat :=
  WOTS_SIG_BYTES + 16 * hp

/-! ### Byte offsets of the `3,939`-byte signature -/

def OFF_R_LO : Nat := 0
def OFF_CPORS : Nat := 16
def OFF_CP_CHAIN : Nat := 16
def OFF_CP_OCT : Nat := 160
def OFF_HT_L0 : Nat := 1632
def OFF_HT_L1 : Nat := 2096
def OFF_HT_L2 : Nat := 2560
def OFF_HT_L3 : Nat := 3024
def OFF_HT_L4 : Nat := 3472
def OFF_RHC : Nat := 3920
def OFF_WOTS_CTR : Nat := 3924

def HT_NODE_BYTES : Nat := 2288
def SIG_BYTES : Nat := 3939

def W3_SIZES : Sizes := ⟨SIG_BYTES⟩

/-! ### Grinding cutoffs -/

/-- `H_msg` retry cutoff `T_cpors = 55,000,000 < 2^26`: with exact acceptance probability
`p = (37500 / 2^16) · Pr[distinct ∧ octSize ≤ 92] = 2^-17.634`, `2^256 (1 - p)^T ≤ 2^-134`. -/
def T_CPORS : Nat := 55000000

/-- WOTS+C retry cutoff `T_wots = 7,500,000 < 2^23` (`S_t = 670`, `q = 2^-15.869`, per-key
failure `≤ 2^-180`). -/
def T_WOTS : Nat := 7500000

/-! ### Exact compression counts -/

def R_COMPRESSIONS : Nat := 2

/-- Signing the whole height-17 CPORS tree: `2^16` paired PRFs, `2` chain steps per leaf, and
`2^17 - 1` internal nodes. -/
def CP_SIGN_COMPRESSIONS : Nat := CP_PAIRS + CP_C * CP_LEAVES + (CP_LEAVES - 1)

/-- Universal verification bound for the CPORS part (crude: `≤ 2` chain steps per selected
leaf and `≤ 9` node hashes on each of the `17` levels). -/
def CP_VERIFY_MAX_COMPRESSIONS : Nat := CP_C * CP_K + CP_K * CP_A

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
  R_COMPRESSIONS + CP_SIGN_COMPRESSIONS + HT_SIGN_DET_COMPRESSIONS

def HT_VERIFY_MAX_COMPRESSIONS : Nat :=
  HT_LAYERS * WOTS_VERIFY_COMPRESSIONS + HT_TOTAL_HEIGHT

def VERIFY_MAX_COMPRESSIONS : Nat :=
  1 + CP_VERIFY_MAX_COMPRESSIONS + HT_VERIFY_MAX_COMPRESSIONS

def VERIFY_MAX_CYCLES : Nat := SIG_BYTES * VERIFICATION_CYCLES_PER_BYTE

/-! ### Exact parameter checks -/

theorem w3_sizes_valid : W3_SIZES.Valid := by
  decide

theorem cp_bytes_eq : CP_BYTES = 1616 := by decide

theorem ht_node_bytes_eq :
    layerNodeBytes 9 + layerNodeBytes 9 + layerNodeBytes 9 +
      layerNodeBytes 8 + layerNodeBytes 8 = HT_NODE_BYTES := by
  decide

theorem sig_bytes_eq :
    R_LO_BYTES + CP_BYTES + HT_NODE_BYTES + RHC_BYTES + HT_LAYERS * WOTS_CTR_BYTES =
      SIG_BYTES := by
  decide

theorem offsets_exact :
    OFF_R_LO + R_LO_BYTES = OFF_CPORS ∧
    OFF_CP_CHAIN = OFF_CPORS ∧
    OFF_CP_CHAIN + 16 * CP_K = OFF_CP_OCT ∧
    OFF_CP_OCT + 16 * CP_MMAX = OFF_HT_L0 ∧
    OFF_CPORS + CP_BYTES = OFF_HT_L0 ∧
    OFF_HT_L0 + layerNodeBytes 9 = OFF_HT_L1 ∧
    OFF_HT_L1 + layerNodeBytes 9 = OFF_HT_L2 ∧
    OFF_HT_L2 + layerNodeBytes 9 = OFF_HT_L3 ∧
    OFF_HT_L3 + layerNodeBytes 8 = OFF_HT_L4 ∧
    OFF_HT_L4 + layerNodeBytes 8 = OFF_RHC ∧
    OFF_RHC + RHC_BYTES = OFF_WOTS_CTR ∧
    OFF_WOTS_CTR + HT_LAYERS * WOTS_CTR_BYTES = SIG_BYTES := by
  decide

theorem ht_total_height_eq :
    layerHeight ⟨0, by omega⟩ + layerHeight ⟨1, by omega⟩ +
      layerHeight ⟨2, by omega⟩ + layerHeight ⟨3, by omega⟩ +
      layerHeight ⟨4, by omega⟩ = HT_TOTAL_HEIGHT := by
  decide

/-- Word-aligned digest layout fits: `pos` and the 16-bit PoW field in word 0, three `18`-bit
fields in each of words 1..3. -/
theorem hmsg_layout_fits :
    HT_TOTAL_HEIGHT ≤ 48 ∧ 48 + 16 = 64 ∧ 3 * (CP_A + 1) ≤ 64 ∧ 3 * 3 = CP_K := by decide

theorem t_cpors_lt_ctr : T_CPORS < 2 ^ 26 ∧ 2 ^ 26 ≤ 2 ^ CTR_BITS := by decide
theorem t_wots_lt_u23 : T_WOTS < 2 ^ 23 := by decide
theorem pow_thresh_lt : POW_THRESH < 2 ^ 16 := by decide

theorem compression_constants_exact :
    CP_SIGN_COMPRESSIONS = 458751 ∧
    CP_VERIFY_MAX_COMPRESSIONS = 171 ∧
    WOTS_VERIFY_CHAIN_STEPS = 590 ∧
    WOTS_VERIFY_COMPRESSIONS = 597 ∧
    KEYGEN_COMPRESSIONS = 326911 ∧
    HT_SIGN_DET_COMPRESSIONS = 2615291 ∧
    SIGN_DET_COMPRESSIONS = 3074044 ∧
    HT_VERIFY_MAX_COMPRESSIONS = 3028 ∧
    VERIFY_MAX_COMPRESSIONS = 3200 ∧
    VERIFY_MAX_CYCLES = 787800 := by
  decide

theorem verify_compression_limit_holds :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_COMPRESSIONS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * SIG_BYTES := by
  decide

theorem keygen_within_budget : KEYGEN_COMPRESSIONS ≤ BUDGET_KEYGEN := by
  decide

end ShrincsGolfCandidate.W3.Spec
