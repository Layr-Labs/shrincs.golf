import ShrincsGolf
import ShrincsGolfCandidate.S2795.Pos
import Mathlib.Tactic.Linarith

/-!
# Parameters of S = 2,790: nodes, hypertree, digest, wire (`Params.lean`)

Source: `knowledge/raw/experiments/sheet2790/Sheet.lean`; `Sheet.lean` holds the inequalities. The few-time codes are in `Shape.lean`, positions and
load in `Pos.lean`.
-/

namespace ShrincsGolfCandidate.S2795

open ShrincsGolf

abbrev S_BYTES : Nat := 2789
abbrev R_BITS : Nat := 96
abbrev RVal := BitVec R_BITS
abbrev Node := BitVec 129
/-- Digests tried per signature, and rejected positions allowed. -/
abbrev M_FTS : Nat := 2 ^ 26
abbrev REJ_CAP : Nat := 25

/-! ### Node radices: chains `140*2^121`, guard step 1 `155*2^121`, Merkle nodes `140*2^120`, doubled Merkle nodes `70*2^120` -/

abbrev HI_A : Nat := 140
abbrev HI_1 : Nat := 155
abbrev HI_M : Nat := 70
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

/-- Extra hash calls of the hypertree node of layer `l` whose children are at height `k`: 1 at depths 1 to `htDbl l`. -/
def htNodeExtra (l k : Nat) : Nat := if k + 2 ≤ htHeight l ∧ htHeight l ≤ k + 1 + htDbl l then 1 else 0

/-- Extra hash calls of the WOTS leaf of layer `l`: 1 on layers 0 and 2. -/
def htLeafExtra (l : Nat) : Nat := if l = 0 ∨ l = 2 then 1 else 0

/-- Number of shallow leaves on the path of raw position `pos`. -/
def posSh (pos : Nat) : Nat := shallow 1 (htLeaf 1 pos) + shallow 3 (htLeaf 3 pos)

theorem posSh_nat (p : HTPos) : posSh p.nat = p.sh := by
  unfold posSh HTPos.sh
  rw [htLeaf_nat p 1 (by decide), htLeaf_nat p 3 (by decide)]
  rfl

/-- Extra hash calls of a BGS owner-tree node: 1 at the round-0 root when `posSh pos = 0` (`U = 16`). -/
def bgsNodeExtra (pos r d : Nat) : Nat := if r = 0 ∧ d = 0 ∧ posSh pos = 0 then 1 else 0

/-- Extra hash calls of a BGS top-tree Merkle node at height `k`: 1 on the top 4 always-present levels. -/
def bgsMerkleExtra (pos k : Nat) : Nat := if posSh pos ≤ k + 1 then 1 else 0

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

/-- Extract 97-bit base randomizer `r0` from `PRF_msg` answer. -/
def rOfAns (ans : BitVec 256) : RVal := ans.extractLsb' 0 R_BITS

/-- Advance 97-bit randomizer: `(r0 + i) mod 2^97`. -/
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

/-! ### WOTS layers: shape in `Layers.lean` -/

abbrev K_HIT_144 : Nat := 119837
/-- Skips allowed: the 14th word with more than 2 disclosed starts fails the layer. -/
abbrev SKIP_K : Nat := 13
abbrev START_MAX : Nat := 2
abbrev WOTS_LEAF_BLOCKS : Nat := 6
/-! ### Message digest: 80 raw bits, a 58-bit field, a 64-bit and a 54-bit field with six middle words each -/

abbrev HMSG_BASE : Nat := 19 * 551 * 173 * 167 * 143
abbrev HMSG_MID : Nat := 52 ^ 6
abbrev HMSG_Q1 : Nat := 2 ^ 58 / HMSG_BASE
abbrev HMSG_Q2 : Nat := 2 ^ 64 / HMSG_MID
abbrev HMSG_Q3 : Nat := 2 ^ 54 / HMSG_MID
/-- Values of the part of the top sibling that the digest carries. -/
abbrev HMSG_T : Nat := 116484
abbrev HMSG_K : Nat := HMSG_Q1 * HMSG_Q3 / HMSG_T
abbrev AUTH_TOP_HI_RADIX : Nat := 20

theorem hmsg_constants : HMSG_K = 52127756 ∧ HMSG_Q1 * HMSG_BASE < 2 ^ 58 ∧ HMSG_Q2 * HMSG_MID < 2 ^ 64 ∧ HMSG_Q3 * HMSG_MID < 2 ^ 54 := by
  decide +kernel

/-! ### Wire: 169 slots of 15 bytes, 5 carried values of 13, 27 bytes of salt and middle bits, 163 bytes of mixed radix -/

/-- 46 few-time edges, then 21, 22, 21, 22 hypertree chain values. -/
abbrev N_CHAINS : Nat := 132
/-- 6 single Merkle nodes (few-time tree, layers 1 and 3), then 30 doubled ones (8, 8, 8, 6; the 7th of layer 3 is carried). -/
abbrev N_SINGLE : Nat := 2
abbrev N_MERKLE : Nat := 36
def wireMerkleExtra (j : Nat) : Nat := if j < N_SINGLE then 0 else 1
abbrev REGION0_BYTES : Nat := 2535
abbrev REGION1_BYTES : Nat := 65
abbrev REGION2_BYTES : Nat := 27
abbrev SMALL_BYTES : Nat := 162
theorem wire_bytes_sum : (1 + N_CHAINS + N_MERKLE) * 15 = REGION0_BYTES ∧ REGION0_BYTES + REGION1_BYTES + REGION2_BYTES + SMALL_BYTES = S_BYTES := by decide

abbrev KEYGEN_COMPS : Nat := 394595
abbrev VERIFY_COMPS : Nat := 2287
theorem verify_comps_le_limit : VERIFY_COMPS * 5024 ≤ 4121 * S_BYTES := by decide
theorem keygen_comps_le_budget : KEYGEN_COMPS ≤ BUDGET_KEYGEN := by decide

def skPrfOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 0 128
def skSeedOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 128 128

end ShrincsGolfCandidate.S2795
