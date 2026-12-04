import ShrincsGolf

/-!
# Wave 2A + packed RC (`S = 4,227 B`) Frozen Parameters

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
/-- Height of the six tall FORS trees (`t = 0..5`). -/
def FORS_A : Nat := 14
/-- Height of the two short FORS trees (`t = 6, 7`). -/
def FORS_A_SHORT : Nat := 13
/-- Number of tall FORS trees. -/
def FORS_TALL : Nat := 6

/-- Height of FORS tree `t`: `14` for `t < 6`, `13` for `t = 6, 7`. -/
def forsA (t : Fin 8) : Nat := if t.val < 6 then 14 else 13

/-- `forsA t - 1` (the recursion parameter of `forsTree`). -/
def forsHm1 (t : Fin 8) : Nat := if t.val < 6 then 13 else 12

theorem forsA_eq (t : Fin 8) : forsA t = forsHm1 t + 1 := by
  unfold forsA forsHm1; split <;> rfl

theorem forsHm1_le (t : Fin 8) : forsHm1 t ≤ 13 := by
  unfold forsHm1; split <;> omega

theorem forsA_le (t : Fin 8) : forsA t ≤ 14 := by
  unfold forsA; split <;> omega

theorem forsA_of_lt {t : Fin 8} (h : t.val < 6) : forsA t = 14 := by
  unfold forsA; rw [if_pos h]

theorem forsA_of_ge {t : Fin 8} (h : ¬ t.val < 6) : forsA t = 13 := by
  unfold forsA; rw [if_neg h]

theorem forsHm1_of_lt {t : Fin 8} (h : t.val < 6) : forsHm1 t = 13 := by
  unfold forsHm1; rw [if_pos h]

theorem forsHm1_of_ge {t : Fin 8} (h : ¬ t.val < 6) : forsHm1 t = 12 := by
  unfold forsHm1; rw [if_neg h]

def FORS_LEAVES : Nat := 2 ^ FORS_A
def FORS_PAIRS : Nat := 2 ^ (FORS_A - 1)
def FORS_SHORT_LEAVES : Nat := 2 ^ FORS_A_SHORT
def FORS_SHORT_PAIRS : Nat := 2 ^ (FORS_A_SHORT - 1)
/-- Wire bytes of one tall FORS tree signature (`skVal[16] || auth[14 * 16]`). -/
def FORS_TREE_BYTES : Nat := (1 + FORS_A) * 16
/-- Wire bytes of one short FORS tree signature (`skVal[16] || auth[13 * 16]`). -/
def FORS_SHORT_TREE_BYTES : Nat := (1 + FORS_A_SHORT) * 16
def FORS_BYTES : Nat := FORS_TALL * FORS_TREE_BYTES + (FORS_K - FORS_TALL) * FORS_SHORT_TREE_BYTES

/-- Byte offset of FORS tree `t` inside the FORS wire region: `0, 240, …, 1440, 1664`. -/
def forsTreeOff (t : Fin 8) : Nat := 240 * t.val - (if t.val = 7 then 16 else 0)

/-- Wire bytes of FORS tree `t`: `240` for `t < 6`, `224` for `t = 6, 7`. -/
def forsTreeBytes (t : Fin 8) : Nat := (1 + forsA t) * 16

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

/-- Byte offset of each field in the 4,227-byte signature. -/
def OFF_R : Nat := 0
def OFF_FORS : Nat := 20
def OFF_HT_L0 : Nat := 1908
def OFF_HT_L1 : Nat := 2375
def OFF_HT_L2 : Nat := 2842
def OFF_HT_L3 : Nat := 3309
def OFF_HT_L4 : Nat := 3776

def SIG_BYTES : Nat := 4227

def W2_SIZES : Sizes := ⟨SIG_BYTES⟩

/-! ### Grinding thresholds and retry cutoffs -/

/-- `H_msg` PoW acceptance threshold: `powVal < 149` (probability `149 / 2^24`). -/
def POW_THRESH : Nat := 149

/-- PoW retry cutoff `T_pow = 41,026,688 = 0x2720480 < 2^26` (half failure budget `≤ 2^-129`). -/
def T_POW : Nat := 41026688

/-- WOTS+C retry cutoff `T_wots = 7,000,000 < 2^24` (half failure budget `≤ 2^-129`). -/
def T_WOTS : Nat := 7000000

/-! ### Exact compression counts -/

def R_COMPRESSIONS : Nat := 2
def FORS_TREE_COMPRESSIONS : Nat := FORS_PAIRS + FORS_LEAVES + (FORS_LEAVES - 1)
def FORS_SHORT_TREE_COMPRESSIONS : Nat :=
  FORS_SHORT_PAIRS + FORS_SHORT_LEAVES + (FORS_SHORT_LEAVES - 1)
/-- Exact compressions of building FORS tree `t`: `40,959` (tall) or `20,479` (short). -/
def forsTreeComps (t : Fin 8) : Nat :=
  2 ^ (forsA t - 1) + 2 ^ forsA t + (2 ^ forsA t - 1)
def FORS_ROOTS_COMPRESSIONS : Nat := 3
def FORS_SIGN_COMPRESSIONS : Nat :=
  FORS_TALL * FORS_TREE_COMPRESSIONS + (FORS_K - FORS_TALL) * FORS_SHORT_TREE_COMPRESSIONS +
    FORS_ROOTS_COMPRESSIONS
def FORS_VERIFY_COMPRESSIONS : Nat :=
  FORS_TALL * (1 + FORS_A) + (FORS_K - FORS_TALL) * (1 + FORS_A_SHORT) + FORS_ROOTS_COMPRESSIONS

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
      layerSigBytes 9 + layerSigBytes 8 = SIG_BYTES := by
  decide

theorem layer_offsets_exact :
    OFF_R + RC_BYTES = OFF_FORS ∧
    OFF_FORS + FORS_BYTES = OFF_HT_L0 ∧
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
    FORS_SIGN_COMPRESSIONS = 286715 ∧
    FORS_VERIFY_COMPRESSIONS = 121 ∧
    WOTS_VERIFY_CHAIN_STEPS = 600 ∧
    WOTS_VERIFY_COMPRESSIONS = 607 ∧
    KEYGEN_COMPRESSIONS = 326911 ∧
    HT_SIGN_DET_COMPRESSIONS = 2942203 ∧
    SIGN_DET_COMPRESSIONS = 3228920 ∧
    HT_VERIFY_MAX_COMPRESSIONS = 3079 ∧
    VERIFY_MAX_COMPRESSIONS = 3201 ∧
    VERIFY_MAX_CYCLES = 845400 := by
  decide

theorem verify_compression_limit_holds :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_COMPRESSIONS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * SIG_BYTES := by
  decide

theorem keygen_within_budget : KEYGEN_COMPRESSIONS ≤ BUDGET_KEYGEN := by
  decide

theorem fors_bytes_eq : FORS_BYTES = 1888 := by decide

theorem forsTreeOff_add_bytes (t : Fin 8) (h : t.val < 7) :
    forsTreeOff t + forsTreeBytes t = forsTreeOff ⟨t.val + 1, by omega⟩ := by
  revert t; decide

theorem forsTreeOff_last : forsTreeOff 7 + forsTreeBytes 7 = FORS_BYTES := by decide

theorem forsTreeComps_sum :
    (Finset.univ : Finset (Fin 8)).sum forsTreeComps + FORS_ROOTS_COMPRESSIONS =
      FORS_SIGN_COMPRESSIONS := by
  decide

/-! `forsA` and `forsHm1` are sealed from here on: elaboration (`simp`, `exact`, `whnf`) must never
evaluate a concrete tree height, because that lets a definitional-unfolding check expand a whole
FORS tree. Use `forsA_of_lt/ge`, `forsHm1_of_lt/ge`, `forsA_eq`, or `unfold forsA` explicitly. -/
attribute [irreducible] forsA forsHm1

end ShrincsGolfCandidate.W2.Spec
