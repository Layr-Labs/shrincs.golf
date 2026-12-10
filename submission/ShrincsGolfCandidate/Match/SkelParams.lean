import ShrincsGolfCandidate.S2795.Wire
import ShrincsGolfCandidate.S2795.FracCodec
import ShrincsGolfCandidate.Match.CodeWBase

/-!
# Parameters of S = 2,760: matched siblings, folded leaf, weighted middle words (255 ranks), no counter sent (`SkelParams.lean`)

Every number of the design. Source: `Next60Num.lean`. `SkelNum.lean` and `CovLoad.lean` compare them with the sheet of `NumParam.lean`. Names are those of `S2795/Params.lean`, `Layers.lean` and `Starts.lean`, so that 2,790 proofs port by copying; the
few-time codes are those of `CodeWBase.lean` (middle rounds: 255 ranks of weighted words), the query framing is that of `Wire.lean`. Nothing here is imported by a heavy table.
-/

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf
export ShrincsGolfCandidate.S2795 (R_BITS RVal Node M_FTS REJ_CAP nodeLo0 nodeLo1 nodeHiBit seedNode pkRootOf rOfAns rAt skPrfOf skSeedOf
  SKIP_K START_MAX WOTS_LEAF_BLOCKS TAG_CIRCUIT TAG_PRF TAG_PRF_MSG TAG_H_MSG TAG_H_WOTS KIND_H_HT KIND_BGS_NODE KIND_BGS_MERKLE LIFETIME EARLY_CAP)
-- The few-time code with weighted middle words: `Choice` has 255 ranks in rounds 2 to 13 (`CodeW.card_choice`).
export ShrincsGolfCandidate.CodeW (ROUNDS roundL caps cap roundE roundN digitsOf nOwners child Choice owner Choice.leaf Choice.digits)

abbrev S_BYTES : Nat := 2759

/-! ### Trees and one-time codes, layer 0 at the bottom -/

/-- Leaves, deep leaves, height, first address bit. Four divides the deep and the shallow leaves. -/
def htN : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def htDeep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def htHeight : Nat → Nat | 1 => 10 | _ => 9
def htBitOffset : Nat → Nat | 0 => 0 | 1 => 9 | 2 => 19 | _ => 28

/-- Chains, chain length, digit sum. -/
def htL : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def htW : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def htV : Nat → Nat | 0 => 444 | 1 => 400 | 2 => 443 | _ => 400
abbrev L_MAX : Nat := 22
def htLeft (l : Nat) : Nat := (htL l + 1) / 2
def htRight (l : Nat) : Nat := htL l / 2

/-- Words with digit sum `htV l`; those that the signer takes (`skipOK`). -/
def N_HTX : Nat → Nat | 0 => 3932138059078085353945536883126920 | 1 => 3375594372784055822939621682083396 | 2 => 3846432559293715549930032874142565 | _ => 3375594372784055822939621682083396
def N_SKIP : Nat → Nat | 0 => 3904133796984096631450854097079323 | 1 => 3329878497838854655930207939266466 | 2 => 3818745528306463654112467580160822 | _ => 3329878497838854655930207939266466
/-- Carry of the counter search, and radix of the top digit of the rest of `auth0`. -/
def htCarryT : Nat → Nat | 0 => 46311 | 1 => 53947 | 2 => 47343 | _ => 53947
def htAuth0HiRadix : Nat → Nat | 0 => 194 | 1 => 167 | 2 => 190 | _ => 167
/-- Counter caps; a leaf has no hit with probability at most `2^-htB l`. **No layer sends a counter**: it is always 0, a digit of radix 1.
The signer tries other top pairs of the tree below instead, at most `mTop` of them. -/
def htMaxCtr : Nat → Nat | _ => 1
/-- Top pairs of a tree that the signer offers to the message hash of the leaf above. Tree `l` takes the place of the counter of layer `l + 1`: `CR (l + 1)` of the
sheet plus 100 (`mT`), which leaves room for a tree that runs out of pairs. The few-time top (kind 4) takes the place of the counter of layer 0:
`CR 0 + 100` (`mF`). Tree 3 still takes its first pair. -/
def mTop : Nat → Nat | 0 => 871952 | 1 => 925608 | 2 => 1288924 | 3 => 1 | _ => 614387
def htB : Nat → Nat | 0 => 19 | 1 => 23 | 2 => 28 | _ => 34
def failStrong : Nat → Nat | 0 => 614408 | 1 => 83 | 2 => 3 | _ => 1
def failWeak : Nat → Nat | 0 => 614408 | 1 => 146 | 2 => 13 | _ => 6
/-- `floor (2^24 / HI_A)`. -/
abbrev K_HIT_144 : Nat := 122461

/-! ### Matched trees. Tree kinds 0 to 3: the layers; 4: the few-time top, whose lowest level (round-0 owner roots) depends on the route -/

/-- Equal low bits of two siblings at depth 1, 2, ... Trees 0 to 2 and the few-time top match only 6, 6, 5 and 6 bits at depth 1: their top pairs are offered
to the message hash above. Tree 4 also matches `mBitTip 4 = 3` bits at the bottom tip-join (`Skel.shape`). -/
def mBits : Nat → List Nat
  | 0 => [6, 8, 8, 7, 6, 5, 4] | 1 => [6, 8, 8, 7, 6, 4, 4, 4] | 2 => [5, 9, 8, 7, 6, 5, 5] | 3 => [19, 8, 7, 6, 4, 4, 4] | _ => [6, 9, 9, 4, 4]
/-- Matched bits at the bottom tip-join (`m = 0` in `shape`): 3 on Tree 4 (few-time top), 0 on HT Trees 0..3. -/
def mBitTip : Nat → Nat | 4 => 3 | _ => 0
/-- List caps at depth 1, 2, ...; the few-time tops with 16 and 32 owners use the first caps. A search in trees 0 to 2 may fail, so their lists are short. -/
def mCaps : Nat → List Nat
  | 0 => [7552, 1464, 683, 348, 189, 110, 69] | 1 => [7785, 1488, 693, 354, 194, 86, 67, 63] | 2 => [6482, 1932, 785, 377, 201, 118, 99] | 3 => [7026, 1488, 540, 272, 134, 114, 110] | _ => [6348, 1898, 1079, 158, 76]
/-- Nonce ranges. The nonce sits in the 7-bit `step` field. -/
def mNonce : Nat → Nat | 0 => 10 | 1 => 10 | 2 => 11 | 3 => 12 | _ => 117
theorem mNonce_lt : ∀ t < 5, mNonce t < 128 := by decide

/-- Low bits that two siblings at depth `d` share, if they are not nonce nodes. -/
def mBit (t d : Nat) : Nat := (mBits t).getD (d - 1) 0
def mCap (t d : Nat) : Nat := (mCaps t).getD (d - 1) 1

/-! ### Node radices: chains `138*2^121`, guard step 1 `150*2^121`, Merkle nodes `138*2^120`. Nothing is hashed twice. -/

abbrev HI_A : Nat := 137
abbrev HI_1 : Nat := 148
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

abbrev P_F : Nat := 137 * 2 ^ 121 - 83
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

/-! ### Message digest: 81 raw bits and fields of 50, 62 and 63 bits (`CodeW.Dig.p60`); the second and the third hold six middle ranks below 255 each -/

/-- Raw bits of the words 1 to 3 of the answer, above which the fields lie. -/
abbrev HMSG_R1 : Nat := 30
abbrev HMSG_R2 : Nat := 4
abbrev HMSG_R3 : Nat := 1
abbrev HMSG_BASE : Nat := 39 * 135 * 143
abbrev HMSG_MID : Nat := 255 ^ 6
abbrev HMSG_Q1 : Nat := 2 ^ 34 / HMSG_BASE
abbrev HMSG_Q2 : Nat := 2 ^ 60 / HMSG_MID
abbrev HMSG_Q3 : Nat := 2 ^ 63 / HMSG_MID
/-- Values of the part of the top sibling (without its 19 matched bits) that the digest carries. -/
abbrev HMSG_T : Nat := 112600
abbrev HMSG_K : Nat := HMSG_Q1 * HMSG_Q3 / HMSG_T
/-- Hash answers per digest and carry, for a position of weight 1. -/
abbrev HMSG_MULT : Nat := HMSG_Q2 * HMSG_K
theorem hmsg_constants : HMSG_K = 6797 ∧ HMSG_Q1 * HMSG_BASE < 2 ^ 34 ∧ HMSG_Q2 * HMSG_MID < 2 ^ 60 ∧ HMSG_Q3 * HMSG_MID < 2 ^ 63 := by
  decide +kernel

/-! ### Wire (the byte layout of the program: every field from the carries on starts on a byte)

* 1,995 bytes: low 120 bits of the guard value and of 132 chain values;
* 517 bytes (4,136 bits): the sent bits of 36 path nodes, one stream of 4,132 bits whose offsets depend on the route; then bit 120 of chain-like values 128 to 131;
* 52 bytes: low 104 bits of the rest of `auth0` of layers 0 to 3; 10 bytes: low 80 bits of the rest of the top sibling;
* 11 bytes: low 88 bits of the salt; 16 bytes: bit 120 of chain-like values 0 to 127;
* 159 bytes: one mixed-radix number.

The sheet (`Next60.rawBits`, `Next60.small`) has 20,822 raw bits; 14 of them (bit 120 of chain-like value 132, the top 9 bits of the salt, the
top 4 raw bits of the rest of the top sibling) go into the mixed-radix number, so that it starts on a byte. -/

/-- 46 few-time edges, then 21, 22, 21, 22 hypertree chain values. -/
abbrev N_CHAINS : Nat := 132
abbrev N_MERKLE : Nat := 36
/-- Bits of the node stream. Every route uses all of them. -/
abbrev STREAM_BITS : Nat := 4124
abbrev SMALL_BYTES : Nat := 159
/-- Low bits of the salt on the wire; the top `R_BITS - SALT_LO` bits are a digit of the mixed-radix number. -/
abbrev SALT_LO : Nat := 88
/-- Radix of the top digit of the rest of the top sibling, above its low 80 bits. -/
abbrev AUTH_TOP_HI : Nat := 160 * 2 ^ 4
abbrev OFF_STREAM : Nat := 120 * (1 + N_CHAINS)
abbrev OFF_CARRY : Nat := OFF_STREAM + STREAM_BITS + 4
abbrev OFF_TOP : Nat := OFF_CARRY + 4 * 104
abbrev OFF_SALT : Nat := OFF_TOP + 80
abbrev OFF_MID : Nat := OFF_SALT + SALT_LO
abbrev OFF_SMALL : Nat := OFF_MID + 128
theorem wire_bits : OFF_SMALL + 8 * SMALL_BYTES = 8 * S_BYTES := by decide
/-- The carries start on byte 2,511, the mixed-radix number on byte 2,600. -/
theorem wire_bytes : OFF_CARRY = 8 * 2511 ∧ OFF_MID = 20672 ∧ OFF_SMALL = 8 * 2600 := by decide

/-- Radices: 4 counters (all of radix 1), 5 nonces, 5 top digits of carried remainders, 1 chain bit (value 132), 9 salt bits, guard, chains, path nodes. -/
def smallRad : List Nat :=
  [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3, mNonce 0, mNonce 1, mNonce 2, mNonce 3, mNonce 4, AUTH_TOP_HI,
   htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, 2 ^ 1, 2 ^ (R_BITS - SALT_LO), HI_1]
  ++ List.replicate N_CHAINS HI_A ++ List.replicate N_MERKLE HI_A
theorem smallRad_length : smallRad.length = 185 := by decide +kernel
theorem smallRad_prod : smallRad.prod ≤ 2 ^ (8 * SMALL_BYTES) := by decide +kernel
/-- Every remainder fits its low bits and top digit. -/
theorem carried_fit : MERKLE_RADIX / 2 ^ mBit 3 1 ≤ HMSG_T * (AUTH_TOP_HI * 2 ^ 80) ∧
    ∀ l < 4, MERKLE_RADIX ≤ htCarryT l * (htAuth0HiRadix l * 2 ^ 104) := by decide +kernel

/-! ### Budgets -/

abbrev VERIFY_COMPS : Nat := 2262
theorem verify_comps_le_limit : VERIFY_COMPS * 5024 ≤ 4121 * S_BYTES := by decide
/-- Compressions of `keygenIdeal` outside the search. -/
abbrev KEYGEN_LEAVES : Nat := 412 * (22 * 42 + 1) + 103 * 5

end ShrincsGolfCandidate.S2769
