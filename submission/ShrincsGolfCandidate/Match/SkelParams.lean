import ShrincsGolfCandidate.S2795.Wire
import ShrincsGolfCandidate.S2795.FracCodec

/-!
# Parameters of S = 2,761: matched siblings, folded leaf, 47 middle words, four unsent counters (`SkelParams.lean`)

Every number of the design. Source: `Next62Num.lean`. `SkelNum.lean` and `CovLoad.lean` compare them with the sheet of `NumParam.lean`. Names are those of `S2795/Params.lean`, `Layers.lean` and `Starts.lean`, so that 2,790 proofs port by copying; the
few-time codes (`Shape.lean`) and the query framing (`Wire.lean`) are imported. Nothing here is imported by a heavy table.
-/

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf
export ShrincsGolfCandidate.S2795 (R_BITS RVal Node M_FTS REJ_CAP nodeLo0 nodeLo1 nodeHiBit seedNode pkRootOf rOfAns rAt skPrfOf skSeedOf
  SKIP_K START_MAX WOTS_LEAF_BLOCKS TAG_CIRCUIT TAG_PRF TAG_PRF_MSG TAG_H_MSG TAG_H_WOTS KIND_H_HT KIND_BGS_NODE KIND_BGS_MERKLE
  ROUNDS roundL caps cap roundE roundN digitsOf nOwners child Choice owner Choice.leaf Choice.digits LIFETIME EARLY_CAP)

abbrev S_BYTES : Nat := 2761

/-! ### Trees and one-time codes, layer 0 at the bottom -/

/-- Leaves, deep leaves, height, first address bit. Four divides the deep and the shallow leaves. -/
def htN : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 416
def htDeep : Nat → Nat | 0 => 512 | 1 => 896 | 2 => 512 | _ => 320
def htHeight : Nat → Nat | 1 => 10 | _ => 9
def htBitOffset : Nat → Nat | 0 => 0 | 1 => 9 | 2 => 19 | _ => 28

/-- Chains, chain length, digit sum. -/
def htL : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def htW : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def htV : Nat → Nat | 0 => 442 | 1 => 400 | 2 => 445 | _ => 400
abbrev L_MAX : Nat := 22
def htLeft (l : Nat) : Nat := (htL l + 1) / 2
def htRight (l : Nat) : Nat := htL l / 2

/-- Words with digit sum `htV l`; those that the signer takes (`skipOK`). -/
def N_HTX : Nat → Nat | 0 => 3761825389018849238967643690346265 | 1 => 3375594372784055822939621682083396 | 2 => 4018931963902491075325195238430936 | _ => 3375594372784055822939621682083396
def N_SKIP : Nat → Nat | 0 => 3739219043143903181788509992944466 | 1 => 3337775508287227868247196335987294 | 2 => 3995516591844903312972023404200023 | _ => 3337775508287227868247196335987294
/-- Carry of the counter search, and radix of the top digit of the rest of `auth0`. -/
def htCarryT : Nat → Nat | 0 => 49468 | 1 => 55128 | 2 => 46303 | _ => 55128
def htAuth0HiRadix : Nat → Nat | 0 => 186 | 1 => 167 | 2 => 199 | _ => 167
/-- Counter caps; a leaf has no hit with probability at most `2^-htB l`. **No layer sends a counter**: it is always 0, a digit of radix 1.
The signer tries other top pairs of the tree below instead, at most `mTop` of them; below layer 0 this is the few-time top. -/
def htMaxCtr : Nat → Nat | _ => 1
/-- Top pairs of a tree that the signer offers to the message hash of the leaf above. Tree `l` takes the place of the counter of layer `l + 1`, the few-time top
(tree 4) that of layer 0: `CR` of the sheet plus 100, which leaves room for a tree that runs out of pairs. Tree 3 still takes its first pair. -/
def mTop : Nat → Nat | 0 => 888935 | 1 => 904030 | 2 => 1314029 | 3 => 1 | _ => 655524
def htB : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
def failStrong : Nat → Nat | 0 => 600361 | 1 => 83 | 2 => 3 | _ => 1
def failWeak : Nat → Nat | 0 => 600361 | 1 => 145 | 2 => 13 | _ => 6
/-- `floor (2^24 / HI_A)`. -/
abbrev K_HIT_144 : Nat := 119837

/-! ### Matched trees. Tree kinds 0 to 3: the layers; 4: the few-time top, whose lowest level (round-0 owner roots) depends on the route -/

/-- Equal low bits of two siblings at depth 1, 2, ... Trees 0 to 2 match only 6, 6 and 5 bits at depth 1: an accepted word takes about 56,000, 48,000 and 56,000 top pairs. The two lowest nodes of a pair of nonce nodes never match (`Skel.shape`). -/
def mBits : Nat → List Nat
  | 0 => [6, 8, 8, 6, 6, 5, 4] | 1 => [6, 8, 8, 6, 5, 4, 4, 4] | 2 => [5, 8, 8, 6, 6, 4, 4] | 3 => [19, 7, 6, 5, 4, 3, 4] | _ => [6, 8, 10, 4, 4]
/-- List caps at depth 1, 2, ...; the few-time tops with 16 and 32 owners use the first caps. A search in trees 0 to 2 and in the few-time top may fail, so their lists are short. -/
def mCaps : Nat → List Nat
  | 0 => [8113, 1649, 800, 317, 220, 145, 97] | 1 => [8233, 1676, 818, 327, 173, 107, 92, 88] | 2 => [7226, 1591, 809, 332, 235, 122, 99] | 3 => [7183, 1296, 493, 276, 188, 144, 162] | _ => [6909, 1540, 1487, 231, 115]
/-- Nonce ranges. The nonce sits in the 7-bit `step` field. -/
def mNonce : Nat → Nat | 0 => 11 | 1 => 11 | 2 => 11 | 3 => 14 | _ => 40
theorem mNonce_lt : ∀ t < 5, mNonce t < 128 := by decide

/-- Low bits that two siblings at depth `d` share, if they are not nonce nodes. -/
def mBit (t d : Nat) : Nat := (mBits t).getD (d - 1) 0
def mCap (t d : Nat) : Nat := (mCaps t).getD (d - 1) 1

/-! ### Node radices: chains `140*2^121`, guard step 1 `155*2^121`, Merkle nodes `140*2^120`. Nothing is hashed twice. -/

abbrev HI_A : Nat := 140
abbrev HI_1 : Nat := 155
abbrev MERKLE_RADIX : Nat := HI_A * 2 ^ 120
abbrev CHAIN_RADIX : Nat := HI_A * 2 ^ 121
abbrev STEP1_RADIX : Nat := HI_1 * 2 ^ 121
def InMerkle (x : Node) : Prop := x.toNat < MERKLE_RADIX
def InChain (x : Node) : Prop := x.toNat < CHAIN_RADIX
def InStep1 (x : Node) : Prop := x.toNat < STEP1_RADIX
instance (x : Node) : Decidable (InMerkle x) := inferInstanceAs (Decidable (x.toNat < MERKLE_RADIX))
instance (x : Node) : Decidable (InChain x) := inferInstanceAs (Decidable (x.toNat < CHAIN_RADIX))
instance (x : Node) : Decidable (InStep1 x) := inferInstanceAs (Decidable (x.toNat < STEP1_RADIX))

def chainNodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 121)
def step1NodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_1) * 2 ^ 121)
def merkleNodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 120)

/-! ### Chain starts: one polynomial over a prime field for four neighbouring leaves. Every group has 4 leaves. -/

abbrev P_F : Nat := 140 * 2 ^ 121 - 89
def grpLeaves (l g : Nat) : Nat := min 4 (htN l - 4 * g)
def grpCalls (l g : Nat) : Nat := grpLeaves l g + 1
def grpCoefs (l g : Nat) : Nat := 2 * grpLeaves l g + 1
def nGrps (l : Nat) : Nat := (htN l + 3) / 4
def coefsOf : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, X => X % P_F :: coefsOf n (X / P_F)
def polyAt (x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (c + x * polyAt x cs) % P_F
def startOf (coefs : List Nat) (lf ch : Nat) : Node := BitVec.ofNat 129 (polyAt (L_MAX * (lf % 4) + ch + 1) coefs)

/-! ### Message digest: 85 raw bits and three 57-bit fields; the second and the third hold six middle words each -/

abbrev HMSG_BASE : Nat := 19 * 17 * 173 * 167 * 143
abbrev HMSG_MID : Nat := 47 ^ 6
abbrev HMSG_Q1 : Nat := 2 ^ 57 / HMSG_BASE
abbrev HMSG_Q2 : Nat := 2 ^ 57 / HMSG_MID
abbrev HMSG_Q3 : Nat := 2 ^ 57 / HMSG_MID
/-- Values of the part of the top sibling (without its 19 matched bits) that the digest carries. -/
abbrev HMSG_T : Nat := 138600
abbrev HMSG_K : Nat := HMSG_Q1 * HMSG_Q3 / HMSG_T
/-- Hash answers per digest and carry, for a position of weight 1. -/
abbrev HMSG_MULT : Nat := HMSG_Q2 * HMSG_K
theorem hmsg_constants : HMSG_K = 10417607467 ∧ HMSG_Q1 * HMSG_BASE < 2 ^ 57 ∧ HMSG_Q2 * HMSG_MID < 2 ^ 57 ∧ HMSG_Q3 * HMSG_MID < 2 ^ 57 := by
  decide +kernel

/-! ### Wire

* 1,995 bytes: low 120 bits of the guard value and of 132 chain values;
* 518 bytes: the sent bits of 36 path nodes, one stream of 4,138 bits whose offsets depend on the route; then bit 120 of chain-like values 128 to 132 and bit 88 of the salt;
* 52 bytes: low 104 bits of the rest of `auth0` of layers 0 to 3; 10 bytes: low 80 bits of the rest of the top sibling;
* 11 bytes: low 88 bits of the salt; 16 bytes: bit 120 of chain-like values 0 to 127;
* 159 bytes: one mixed-radix number. -/

/-- 46 few-time edges, then 21, 22, 21, 22 hypertree chain values. -/
abbrev N_CHAINS : Nat := 132
abbrev N_MERKLE : Nat := 36
/-- Bits of the node stream. Every route uses all of them. -/
abbrev STREAM_BITS : Nat := 4138
abbrev SMALL_BYTES : Nat := 159
/-- Radix of the top digit of the rest of the top sibling, above its low 80 bits. -/
abbrev AUTH_TOP_HI : Nat := 177 * 2 ^ 2
abbrev OFF_STREAM : Nat := 120 * (1 + N_CHAINS)
abbrev OFF_CARRY : Nat := OFF_STREAM + STREAM_BITS + 6
abbrev OFF_TOP : Nat := OFF_CARRY + 4 * 104
abbrev OFF_SALT : Nat := OFF_TOP + 80
abbrev OFF_MID : Nat := OFF_SALT + 88
abbrev OFF_SMALL : Nat := OFF_MID + 128
theorem wire_bits : OFF_SMALL + 8 * SMALL_BYTES = 8 * S_BYTES := by decide

/-- Radices: 4 counters (all of radix 1), 5 nonces, 5 top digits of carried remainders, an empty digit (radix 1), the top 8 salt bits, guard, chains, path nodes. -/
def smallRad : List Nat :=
  [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3, mNonce 0, mNonce 1, mNonce 2, mNonce 3, mNonce 4, AUTH_TOP_HI,
   htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, 1, 2 ^ 8, HI_1]
  ++ List.replicate N_CHAINS HI_A ++ List.replicate N_MERKLE HI_A
theorem smallRad_length : smallRad.length = 185 := by decide +kernel
theorem smallRad_prod : smallRad.prod ≤ 2 ^ (8 * SMALL_BYTES) := by decide +kernel
/-- Every remainder fits its low bits and top digit; the top sibling also leaves room for the `k_top = 3` tries. -/
theorem carried_fit : MERKLE_RADIX / 2 ^ mBit 3 1 ≤ 3 * HMSG_T * (AUTH_TOP_HI * 2 ^ 80) ∧
    ∀ l < 4, MERKLE_RADIX ≤ htCarryT l * (htAuth0HiRadix l * 2 ^ 104) := by decide +kernel

/-! ### Budgets -/

abbrev VERIFY_COMPS : Nat := 2264
theorem verify_comps_le_limit : VERIFY_COMPS * 5024 ≤ 4121 * S_BYTES := by decide
/-- Compressions of `keygenIdeal` outside the search. -/
abbrev KEYGEN_LEAVES : Nat := 416 * (22 * 42 + 1) + 104 * 5

end ShrincsGolfCandidate.S2769
