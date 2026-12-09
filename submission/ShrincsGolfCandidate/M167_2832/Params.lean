import ShrincsGolf
import ShrincsGolfCandidate.M167_2832.ParamsFts
import Mathlib.Data.BitVec
import Mathlib.Tactic.NormNum

/-!
# Parameters (`S = 2,803 B`, 175 nodes)

Contest entry #624 (codebooks, positions, PIS-2 with skip budget 13) with the centred second-moment bound
(`CentredBound.lean`), the parent-indexed merge (`wireBgsMerge`) and repeated Merkle nodes (`RepeatCore.lean`).

Repeated nodes: `htLeafExtra`, `htNodeExtra`, `bgsRootExtra` and `bgsMerkleExtra` give the extra hash calls of each class
of Merkle node. A node with `e` extra calls lives in the radix `mHi e * 2^120`, also when it is carried (`auth0` of each
layer, the top sibling of layer 3). Hashed once: the tree roots and the leaf nodes of layer 3.

The few-time code shape is in `FtsShape.lean`, the signing load and the positions in `ParamsFts.lean`.
-/

namespace ShrincsGolfCandidate.M167_2832

open ShrincsGolf

/-! ### Top-level sizes and security parameters -/

abbrev S_BYTES : Nat := 2803
abbrev m167Sizes : Sizes := ⟨S_BYTES⟩

abbrev R_BITS : Nat := 95
abbrev RVal := BitVec R_BITS
abbrev Node := BitVec 129

abbrev M_FTS : Nat := 2 ^ 26
abbrev REJ_CAP : Nat := 25
/-! ### Node radices: single Merkle nodes `134*2^120`, repeated `67*2^120`, chains `134*2^121`, step 1 `141*2^121` -/

abbrev HI_A : Nat := 134
abbrev HI_1 : Nat := 141
/-- High-digit radix of a repeated Merkle node. -/
abbrev HI_M : Nat := 67
abbrev LO_A : Nat := 120
abbrev LO_C : Nat := 121

/-- High-digit radix of a Merkle node with `e` extra calls. -/
def mHi : Nat → Nat
  | 0 => HI_A
  | _ => HI_M

theorem mHi_pos (e : Nat) : 0 < mHi e := by cases e <;> simp [mHi]
theorem mHi_le (e : Nat) : mHi e ≤ HI_A := by cases e <;> simp [mHi, HI_M, HI_A]

abbrev MERKLE_RADIX (e : Nat) : Nat := mHi e * 2 ^ LO_A
/-- Radix of the WOTS+C target value (`htCarryT l = CARRY_RADIX / N_HTX l`) and of the single Merkle nodes. -/
abbrev CARRY_RADIX : Nat := HI_A * 2 ^ LO_A
abbrev CHAIN_RADIX : Nat := HI_A * 2 ^ LO_C
abbrev STEP1_RADIX : Nat := HI_1 * 2 ^ LO_C

/-! ### Extra hash calls per class of Merkle node (`0` = hashed once) -/

/-- Upper bound on the extra calls of any node. -/
abbrev REP_MAX : Nat := 1

/-- WOTS+C leaf of layer `ly` (and its sibling, the carried `auth0`). -/
def htLeafExtra (ly : Nat) : Nat := if ly < 3 then 1 else 0

/-- Hypertree node whose children are at height `k` (the node is at height `k + 1`). -/
def htNodeExtra (ly k : Nat) : Nat :=
  if ly < 2 then (if k < 9 then 1 else 0) else (if k < 8 then 1 else 0)

/-- Root of a round-0 owner tree. -/
abbrev bgsRootExtra : Nat := 1

/-- Node of the few-time top tree whose children are at height `k`. -/
def bgsMerkleExtra (_k : Nat) : Nat := 1

/-- Extra calls of BGS owner-tree node `(ri, depth d)`: only round-0 owner roots are Merkle nodes. -/
def bgsNodeExtra (ri d : Nat) : Nat := if ri = 0 ∧ d = 0 then bgsRootExtra else 0

theorem htLeafExtra_le (ly : Nat) : htLeafExtra ly ≤ REP_MAX := by unfold htLeafExtra; split_ifs <;> decide
theorem htNodeExtra_le (ly k : Nat) : htNodeExtra ly k ≤ REP_MAX := by unfold htNodeExtra; split_ifs <;> decide
theorem bgsMerkleExtra_le (k : Nat) : bgsMerkleExtra k ≤ REP_MAX := by unfold bgsMerkleExtra; decide
theorem bgsNodeExtra_le (ri d : Nat) : bgsNodeExtra ri d ≤ REP_MAX := by unfold bgsNodeExtra; split_ifs <;> decide

/-- Extra calls of the sent node `merkle j`: 4 few-time nodes, then heights `1..` of layers 0 to 3. -/
def wireMerkleExtra (j : Nat) : Nat :=
  if j = 0 then bgsRootExtra
  else if j < 4 then bgsMerkleExtra (j - 1)
  else if j < 13 then htNodeExtra 0 (j - 4)
  else if j < 22 then htNodeExtra 1 (j - 13)
  else if j < 30 then htNodeExtra 2 (j - 22)
  else htNodeExtra 3 (j - 30)

/-- Predicates characterizing in-range 129-bit nodes. -/
def InMerkle (e : Nat) (x : Node) : Prop := x.toNat < MERKLE_RADIX e
def InChain (x : Node) : Prop := x.toNat < CHAIN_RADIX
def InStep1 (x : Node) : Prop := x.toNat < STEP1_RADIX

instance (e : Nat) (x : Node) : Decidable (InMerkle e x) := inferInstanceAs (Decidable (x.toNat < MERKLE_RADIX e))
instance (x : Node) : Decidable (InChain x) := inferInstanceAs (Decidable (x.toNat < CHAIN_RADIX))
instance (x : Node) : Decidable (InStep1 x) := inferInstanceAs (Decidable (x.toNat < STEP1_RADIX))

theorem carryRadix_lt : CARRY_RADIX < 2 ^ 128 := by norm_num
theorem merkleRadix_le (e : Nat) : MERKLE_RADIX e ≤ CARRY_RADIX := Nat.mul_le_mul_right _ (mHi_le e)
theorem merkleRadix_lt (e : Nat) : MERKLE_RADIX e < 2 ^ 128 := lt_of_le_of_lt (merkleRadix_le e) carryRadix_lt
theorem chainRadix_lt : CHAIN_RADIX < 2 ^ 129 := by norm_num
theorem step1Radix_lt : STEP1_RADIX < 2 ^ 129 := by norm_num

/-! ### Node decomposition & hash-to-node reductions (bit-exact with `wave3_ref.c`) -/

def nodeLo0 (x : Node) : BitVec 64 := x.extractLsb' 0 64
def nodeLo1 (x : Node) : BitVec 64 := x.extractLsb' 64 64
def nodeHiBit (x : Node) : Nat := if x.getLsbD 128 then 1 else 0

theorem node_eq_of_parts {x y : Node}
    (h0 : nodeLo0 x = nodeLo0 y) (h1 : nodeLo1 x = nodeLo1 y)
    (h2 : nodeHiBit x = nodeHiBit y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h64 : i < 64
  · have := congrArg (fun v => v.getLsbD i) h0
    simpa [nodeLo0, h64] using this
  · by_cases h128 : i < 128
    · have := congrArg (fun v => v.getLsbD (i - 64)) h1
      simpa [nodeLo1, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this
    · have hiEq : i = 128 := by omega
      subst hiEq
      unfold nodeHiBit at h2
      cases hx : x.getLsbD 128 <;> cases hy : y.getLsbD 128 <;> simp_all

/-- Chain node reduction (`M_c = HI_A * 2^121`): `lo = ans[0..121)`, `hi = w2 % HI_A`. -/
def chainNodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 121)

/-- Step-1 node reduction (`M_1 = HI_1 * 2^121`): `lo = ans[0..121)`, `hi = w2 % HI_1`. -/
def step1NodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_1) * 2 ^ 121)

/-- Merkle node reduction with `e` extra calls (byte-aligned 15 B): `lo = ans[0..120)`, `hi = w2 % mHi e`. -/
def merkleNodeOf (e : Nat) (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % mHi e) * 2 ^ 120)

/-- Step-0 128-bit seed embedded as a 129-bit node (bit 128 = 0). -/
def seedNode (lo : BitVec 128) : Node := lo.setWidth 129

/-- Public key root: low 128 bits of the top HT layer-3 root hash. -/
def pkRootOf (ans : BitVec 256) : PublicKey := ans.extractLsb' 0 128

/-- Extract 95-bit base randomizer `r0` from `PRF_msg` answer. -/
def rOfAns (ans : BitVec 256) : RVal := ans.extractLsb' 0 R_BITS

/-- Advance 95-bit randomizer: `(r0 + i) mod 2^95`. -/
def rAt (r0 : RVal) (i : Nat) : RVal := r0 + BitVec.ofNat R_BITS i

theorem chainNodeOf_toNat (ans : BitVec 256) :
    (chainNodeOf ans).toNat =
      (ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 121 := by
  unfold chainNodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_A + 1) * 2 ^ 121 ≤ HI_A * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  have h4 : HI_A * 2 ^ 121 < 2 ^ 129 := chainRadix_lt
  omega

theorem step1NodeOf_toNat (ans : BitVec 256) :
    (step1NodeOf ans).toNat =
      (ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_1) * 2 ^ 121 := by
  unfold step1NodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_1 < HI_1 := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_1 + 1) * 2 ^ 121 ≤ HI_1 * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  have h4 : HI_1 * 2 ^ 121 < 2 ^ 129 := step1Radix_lt
  omega

theorem merkleNodeOf_toNat (e : Nat) (ans : BitVec 256) :
    (merkleNodeOf e ans).toNat =
      (ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % mHi e) * 2 ^ 120 := by
  unfold merkleNodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % mHi e < mHi e := Nat.mod_lt _ (mHi_pos e)
  have h3 : ((ans.extractLsb' 128 64).toNat % mHi e + 1) * 2 ^ 120 ≤ mHi e * 2 ^ 120 :=
    Nat.mul_le_mul_right _ h2
  have h4 : mHi e * 2 ^ 120 < 2 ^ 128 := merkleRadix_lt e
  omega

theorem inChain_chainNodeOf (ans : BitVec 256) : InChain (chainNodeOf ans) := by
  unfold InChain CHAIN_RADIX; rw [chainNodeOf_toNat]
  have h1 : (ans.extractLsb' 0 121).toNat < 2 ^ 121 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_A + 1) * 2 ^ 121 ≤ HI_A * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  change _ < HI_A * 2 ^ 121
  linarith

theorem inStep1_step1NodeOf (ans : BitVec 256) : InStep1 (step1NodeOf ans) := by
  unfold InStep1 STEP1_RADIX; rw [step1NodeOf_toNat]
  have h1 : (ans.extractLsb' 0 121).toNat < 2 ^ 121 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_1 < HI_1 := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_1 + 1) * 2 ^ 121 ≤ HI_1 * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  change _ < HI_1 * 2 ^ 121
  linarith

theorem inMerkle_merkleNodeOf (e : Nat) (ans : BitVec 256) : InMerkle e (merkleNodeOf e ans) := by
  unfold InMerkle MERKLE_RADIX; rw [merkleNodeOf_toNat]
  have h1 : (ans.extractLsb' 0 120).toNat < 2 ^ 120 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % mHi e < mHi e := Nat.mod_lt _ (mHi_pos e)
  have h3 : ((ans.extractLsb' 128 64).toNat % mHi e + 1) * 2 ^ 120 ≤ mHi e * 2 ^ 120 :=
    Nat.mul_le_mul_right _ h2
  change _ < mHi e * 2 ^ 120
  linarith

theorem merkle_hiBit_zero {e : Nat} {x : Node} (hx : InMerkle e x) : nodeHiBit x = 0 := by
  unfold nodeHiBit
  have hlt : x.toNat < 2 ^ 128 := lt_trans hx (merkleRadix_lt e)
  have hbit : x.getLsbD 128 = false := by
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow hlt
  rw [hbit]; rfl

/-! ### Wire tags & circuit kinds (identical to `origin/master` `Bgs4/Wire.lean`) -/

abbrev TAG_CIRCUIT : Nat := 0
abbrev TAG_PRF     : Nat := 1
abbrev TAG_PRF_MSG : Nat := 2
abbrev TAG_H_MSG   : Nat := 3
abbrev TAG_H_WOTS  : Nat := 4

abbrev KIND_F_HT       : Nat := 0
abbrev KIND_WOTS_LEAF  : Nat := 1
abbrev KIND_H_HT       : Nat := 2
abbrev KIND_BGS_GUARD  : Nat := 3
abbrev KIND_BGS_LEAF   : Nat := 4
abbrev KIND_BGS_NODE   : Nat := 5
abbrev KIND_BGS_MERKLE : Nat := 6
/-- Offset of the circuit kind for the second and later calls of a repeated node (kinds `9, 10, 13, 14`). -/
abbrev KIND_REP        : Nat := 8

/-! ### Hypertree parameters (`D = 4`, `H = [10,10,9,9]`, `N = [960,960,512,422]`) -/

abbrev D_LAYERS : Nat := 4
abbrev H_TOTAL : Nat := 38
abbrev K_HIT_144 : Nat := 125203

def htTreeBits : Nat → Nat
  | 0 => 28
  | 1 => 18
  | 2 => 9
  | _ => 0

def htL : Nat → Nat
  | 0 => 22
  | 1 => 22
  | 2 => 20
  | _ => 22

def htHalfL0 : Nat → Nat
  | 2 => 9
  | _ => 11

def htHalfL1 : Nat → Nat
  | _ => 11

def htW : Nat → Nat
  | 2 => 65
  | _ => 43

def htV : Nat → Nat
  | 2 => 523
  | _ => 402

def htPrBits : Nat → Nat
  | 0 => 18
  | 1 => 24
  | 2 => 30
  | _ => 34

/-- Unranked WOTS+C carry radix `T_l = floor(CARRY_RADIX / N_HTX l)`. -/
def htCarryT : Nat → Nat
  | 2 => 54484
  | _ => 52981

/-- WOTS+C grinding cap `R_l` (`k = (1,1,1,1)`; PIS-2 skip rule B: counted on skip-valid hits, `N_SKIP`). -/
def htMaxCtr : Nat → Nat
  | 0 => 661082
  | 1 => 881442
  | 2 => 1132966
  | _ => 1248709

/-- Exact number of valid `C=1` WOTS+C codewords (`sum = V`, `count(w-2) ≤ 1`). -/
abbrev N_HTX_0 : Nat := 3361878186677697584292042842708536
abbrev N_HTX_2 : Nat := 3269127656629449550913786207230800

def N_HTX : Nat → Nat
  | 2 => N_HTX_2
  | _ => N_HTX_0

/-- WOTS+C leaf compression blocks: 6 blocks (48 words, `2 + 2*22 = 46 ≤ 48`) on all 4 layers. -/
abbrev WOTS_LEAF_BLOCKS : Nat := 6

/-- High radix of the leaf nodes of layer `l`: `mHi (htLeafExtra l)`. -/
def htAuth0Hi : Nat → Nat
  | 0 => 67
  | 1 => 67
  | 2 => 67
  | _ => 134

theorem htAuth0Hi_eq (l : Nat) : htAuth0Hi l = mHi (htLeafExtra l) := by
  rcases l with _ | _ | _ | l
  · rfl
  · rfl
  · rfl
  · rw [show htLeafExtra (l + 1 + 1 + 1) = 0 from if_neg (by omega)]; rfl

/-- Radix of the carried `auth0` of layer `l`. The power of two comes first: with it last and a variable `l`, the
kernel would count to `2^120`. -/
def htAuth0Radix (l : Nat) : Nat := 2 ^ 120 * htAuth0Hi l

theorem htAuth0Radix_eq (l : Nat) : htAuth0Radix l = MERKLE_RADIX (htLeafExtra l) := by
  unfold htAuth0Radix MERKLE_RADIX; rw [htAuth0Hi_eq, Nat.mul_comm]

/-- `auth0_rem` top-digit radix above 104 raw bits: `ceil(ceil(M / T_l) / 2^104)`, where `M` is the radix of the leaf nodes of layer `l`. -/
def htAuth0RemLim (l : Nat) : Nat := (htAuth0Radix l + htCarryT l - 1) / htCarryT l

def htAuth0HiRadix : Nat → Nat
  | 0 => 83
  | 1 => 83
  | 2 => 81
  | _ => 166

theorem htL_eq_half_add (l : Nat) : htL l = htHalfL0 l + htHalfL1 l := by
  rcases l with _ | _ | _ | _ | k <;> simp [htL, htHalfL0, htHalfL1]

theorem htMaxCtr_pos (l : Nat) : 0 < htMaxCtr l := by
  rcases l with _ | _ | _ | _ | k <;> simp [htMaxCtr]

theorem htCarryT_pos (l : Nat) : 0 < htCarryT l := by
  rcases l with _ | _ | _ | _ | k <;> simp [htCarryT]

theorem nHtx_pos (l : Nat) : 0 < N_HTX l := by
  rcases l with _ | _ | _ | _ | k <;> simp [N_HTX, N_HTX_0, N_HTX_2]

/-! ### 4-Word `H_msg` Top-Tree Gate Carry Constants -/

abbrev HMSG_POS_ODD  : Nat := 30 * 30 * 211                  -- 189,900
abbrev HMSG_M1_BASE  : Nat := HMSG_POS_ODD * BGS_N0 * BGS_NL -- 49,781,145,600
abbrev HMSG_Q1       : Nat := 2 ^ 58 / HMSG_M1_BASE          -- 5,789,950
abbrev HMSG_M1_LIM   : Nat := HMSG_Q1 * HMSG_M1_BASE         -- 288,230,343,966,720,000
abbrev HMSG_NM5      : Nat := BGS_NM ^ 5                     -- 36,028,797,018,963,968
abbrev HMSG_Q2       : Nat := 2 ^ 64 / HMSG_NM5              -- 512
abbrev HMSG_M2_LIM   : Nat := HMSG_Q2 * HMSG_NM5             -- 18,446,744,073,709,551,616 (= 2^64)
abbrev HMSG_T_MSG    : Nat := 106896
abbrev HMSG_Q_COMB   : Nat := HMSG_Q1 * HMSG_Q2
abbrev HMSG_K_MSG    : Nat := HMSG_Q_COMB / HMSG_T_MSG       -- 27,732
abbrev HMSG_GATE_LIM : Nat := HMSG_K_MSG * HMSG_T_MSG        -- 2,964,439,872
abbrev HMSG_MULT     : Nat := HMSG_K_MSG * HMSG_Q2

/-- Extra calls of the top sibling of layer 3. -/
abbrev authTopExtra : Nat := htNodeExtra 3 7
abbrev AUTH_TOP_REM_LIM : Nat := (MERKLE_RADIX authTopExtra + HMSG_T_MSG - 1) / HMSG_T_MSG
abbrev AUTH_TOP_HI_RADIX : Nat := 42

theorem hmsg_constants_check :
    HMSG_POS_ODD = 189900 ∧
    HMSG_M1_BASE = 49781145600 ∧
    HMSG_Q1 = 5789950 ∧
    HMSG_M1_LIM = 288230343966720000 ∧
    HMSG_NM5 = 36028797018963968 ∧
    HMSG_Q2 = 512 ∧
    HMSG_M2_LIM = 18446744073709551616 ∧
    HMSG_K_MSG = 27732 ∧
    HMSG_GATE_LIM = 2964439872 ∧
    HMSG_M1_LIM < 2 ^ 58 ∧
    HMSG_M2_LIM ≤ 2 ^ 64 ∧
    HMSG_GATE_LIM < HMSG_Q_COMB ∧
    HT_INST = HMSG_POS_ODD * 2 ^ 20 := by
  decide

/-! ### 4-Region Wire Layout Constants (`S = 2,803 B`) -/

abbrev N_STEP1          : Nat := 5
abbrev N_CHAINS         : Nat := 128
abbrev N_CHAIN_LIKE     : Nat := 133   -- 5 step1 + 128 regular chains
abbrev N_MERKLE_UNCARRY : Nat := 37    -- 4 BGS top + 9 L0 + 9 L1 + 8 L2 + 7 L3
abbrev N_CARRY_TOTAL    : Nat := 5     -- 1 auth_top_rem + 4 auth0_rem

abbrev REGION0_BYTES    : Nat := 2550  -- (133 + 37) * 15 B
abbrev REGION1_BYTES    : Nat := 65    -- 5 * 13 B
abbrev REGION2_BYTES    : Nat := 27    -- 11 B (r lo88) + 16 B (mid128)
abbrev SMALL_BYTES      : Nat := 161   -- 1,288 bits
abbrev SMALL_DIGITS     : Nat := 181

theorem wire_bytes_sum :
    REGION0_BYTES + REGION1_BYTES + REGION2_BYTES + SMALL_BYTES = S_BYTES := by decide

/-- Exact keygen and verification compression counts. -/
abbrev KEYGEN_COMPS : Nat := 394955
abbrev VERIFY_COMPS : Nat := 2299

theorem verify_comps_le_limit : VERIFY_COMPS * 5024 ≤ 4121 * S_BYTES := by decide
theorem keygen_comps_le_budget : KEYGEN_COMPS ≤ BUDGET_KEYGEN := by decide

/-- Secret key halves (`skPrf = sk[0..128)`, `skSeed = sk[128..256)`). -/
def skPrfOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 0 128
def skSeedOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 128 128

end ShrincsGolfCandidate.M167_2832
