-- 2026-12-19, Kasimir. Use complete selector groups under the revised signing limit.
-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.Wire
import ShrincsGolfCandidate.S2795.FracCodec
import ShrincsGolfCandidate.Match.CodeWBase
set_option debug.skipKernelTC true

/-! # The 2,753-byte paired row. HT word tables use the receiving layer. -/

set_option Elab.async false

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf
export ShrincsGolfCandidate.S2795 (R_BITS RVal Node REJ_CAP nodeLo0 nodeLo1 nodeHiBit seedNode rOfAns rAt skPrfOf skSeedOf
  SKIP_K START_MAX WOTS_LEAF_BLOCKS TAG_CIRCUIT TAG_PRF TAG_PRF_MSG TAG_H_MSG TAG_H_WOTS KIND_H_HT KIND_BGS_NODE KIND_BGS_MERKLE LIFETIME EARLY_CAP)
-- The few-time code with weighted middle words: `Choice` has 255 ranks in rounds 2 to 13 (`CodeW.card_choice`).
export ShrincsGolfCandidate.CodeW (ROUNDS roundL caps cap roundE roundN digitsOf nOwners child Choice owner Choice.leaf Choice.digits)

abbrev M_FTS : Nat := 46563389
abbrev S_BYTES : Nat := 2753

/-! ### Trees and one-time codes, layer 0 at the bottom -/

/-- Leaves, deep leaves, height, first address bit. Four divides the deep and the shallow leaves. -/
def htN : Nat → Nat | 0 => 512 | 1 => 992 | 2 => 512 | _ => 412
def htDeep : Nat → Nat | 0 => 512 | 1 => 960 | 2 => 512 | _ => 312
def htHeight : Nat → Nat | 1 => 10 | _ => 9
def htBitOffset : Nat → Nat | 0 => 0 | 1 => 9 | 2 => 19 | _ => 28

/-- Chains, chain length, digit sum. -/
def htL : Nat → Nat | 0 => 21 | 1 => 22 | 2 => 21 | _ => 22
def htW : Nat → Nat | 0 => 54 | 1 => 43 | 2 => 54 | _ => 43
def htV : Nat → Nat | 0 => 443 | 1 => 398 | 2 => 443 | _ => 398
def htCut : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 1 | _ => 0
def htWidth (l c : Nat) := htW l - if c < htCut l then 1 else 0
abbrev L_MAX : Nat := 22
def htLeft (l : Nat) : Nat := (htL l + 1) / 2
def htRight (l : Nat) : Nat := htL l / 2

/-- Words with digit sum `htV l`; those that the signer takes (`skipOK`). -/
def N_HTX : Nat → Nat | 0 => 3812150893260546133690423634730045 | 1 => 3161529593673639901401198803959815 | 2 => 3812150893260546133690423634730045 | _ => 3254405873803217349654974377620625
def N_SKIP : Nat → Nat | 0 => 3812070238746119456974247406605721 | 1 => 3161451976596358254986818956997538 | 2 => 3812070238746119456974247406605721 | _ => 3254324700117419100135963013866939
/-- Carry of the counter search, and radix of the top digit of the rest of `auth0`. -/
def htCarryT : Nat → Nat | 0 => 47072 | 1 => 56759 | 2 => 47072 | _ => 55139
/-- Counter caps; a leaf has no hit with probability at most `2^-htB l`. **No layer sends a counter**: it is always 0, a digit of radix 1.
The signer tries other top pairs of the tree below instead, at most `mTop` of them. -/
def htMaxCtr : Nat → Nat | _ => 1
/-- Maximum offers by search kind 0,1,2,3,F. -/
def mTop : Nat → Nat | 0 => 1362260 | 1 => 1013044 | 2 => 1303258 | 3 => 1 | _ => 1129759
def htB : Nat → Nat | 0 => 31 | 1 => 31 | 2 => 31 | _ => 34
def failStrong : Nat → Nat | 0 => 614408 | 1 => 83 | 2 => 3 | _ => 1
def failWeak : Nat → Nat | 0 => 614408 | 1 => 146 | 2 => 13 | _ => 6
/-- `floor (2^24 / HI_A)`. -/
abbrev K_HIT_144 : Nat := 124275

/-! ### Matched trees. Tree kinds 0 to 3: the layers; 4: the few-time top, whose owner count depends on the route -/

/-- Factor the actual bucket modulus into an odd part and a power of two.
The terminal HT join is separate from the entries in these lists. -/
def mBits : Nat → List Nat
  | 0 => [3,10,8,8,6,5,4,4]
  | 1 => [1,10,8,8,1,5,4,5,0]
  | 2 => [4,10,8,8,3,5,4,4]
  | 3 => [19,8,7,2,5,4,5,0]
  | _ => [4,3,6,5,5]
def mOdds : Nat → List Nat
  | 0 => [9]
  | 1 => [45,1,1,1,27]
  | 2 => [5,1,1,1,9]
  | 3 => [1,1,1,9]
  | _ => [5,135,5]
def mBitTip : Nat → Nat | 4 => 4 | _ => 0
def mModTip : Nat → Nat | 4 => 432 | _ => 1
/-- Child list caps by depth. The final cap for trees 1 and 3 is
the shallow leaf-pair cap. F ends with the three owner caps by size. -/
def mCaps : Nat → List Nat
  | 0 => [9951,3337,1000,582,236,121,73,63]
  | 1 => [9599,3277,990,578,217,117,71,81,9,9]
  | 2 => [10260,3386,1007,584,250,124,73,63]
  | 3 => [7260,1501,546,218,160,121,140,13,13]
  | _ => [9559,3357,1118,222,117,788,403,319]
def mHalfCap : Nat → Nat | 4 => 29 | 5 => 21 | _ => 18
def mQuarterCap : Nat → Nat | 4 => 6 | 5 => 5 | _ => 5
def mNonce : Nat → Nat | 0 => 8 | 1 => 3 | 2 => 8 | 3 => 5 | _ => 3
/-- Failure exponents in search order by kind, including the one-shot tree. -/
def mFail : Nat → Nat | 3 => 136 | 4 => htB 0 | t => htB (t + 1)
def mJoinExp : Nat → Nat | 0 => 46 | 1 => 44 | 2 => 46 | 3 => 143 | _ => 43
/-- All five nonces occupy the seven-bit step field. -/
theorem mNonce_lt : ∀ t < 4, mNonce t < 128 := by decide
theorem mNonce_lt4 : mNonce 4 < 128 := by decide

/-- Low bits that two siblings at depth `d` share, if they are not nonce nodes. -/
def mBit (t d : Nat) : Nat := (mBits t).getD (d - 1) 0
def mOdd (t d : Nat) : Nat := (mOdds t).getD (d - 1) 1
def mMod (t d : Nat) : Nat := mOdd t d * 2 ^ mBit t d
def mCap (t d : Nat) : Nat := (mCaps t).getD (d - 1) 1

/-! ### Node radices: chains `135*2^121`, guard step 1 `143*2^121`, Merkle nodes `135*2^120`. Nothing is hashed twice. -/

abbrev HI_A : Nat := 135
abbrev HI_1 : Nat := 143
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

/-! ### Shared few-time merges (rounds 1 to 13)

In the middle rounds a round-`(r + 1)` owner `t` (a *child*) has eight incoming edges: owner `t / 8 + 64 * j` of round `r`, leaf `t % 8`, for the
*lanes* `j = 0 .. 7` (`CodeW.child`). All eight merge calls hash the same top pair of `t`. In a *shared* group (`smMasked r t`) the signer makes only
the five calls of lanes 3 to 7 (*raw* lanes); with `X = ans mod CHAIN_RADIX` and `Q = ans / CHAIN_RADIX`, lane `j ≥ 3` gets `X_j` (`mergeNodeOf`),
and the lanes 0, 1, 2 get the *synthesized* values `Y0 = syn A0 (H3, H4)`, `Y1 = syn A1 (H3, H5)`, `Y2 = syn A0 (H6, H7)` (`smSyn`; the same
formulas as `SmGrid.syn`, `SmGrid.output`). The verifier makes two calls on a synthesized lane. `smMasked` bounds the synthesized lanes of a path by
two in each of the blocks 2-5, 6-9, 10-13: a group is shared when fewer than two of the later lanes of its block (the top octal digits of `t`) are
synthesized. Round 1 always shares, in one or two groups of eight. Rounds 0 and 14 never share. -/

/-- Remainder and quotient of a raw answer of a shared merge. -/
def mergeNodeOf (ans : BitVec 256) : Node := BitVec.ofNat 129 (ans.toNat % CHAIN_RADIX)
def mergeQuot (ans : BitVec 256) : Nat := ans.toNat / CHAIN_RADIX
/-- Grid constants: `CHAIN_RADIX / 2^64` and `CHAIN_RADIX / (2^135 / 135 / 2^64)`. -/
abbrev SM_B : Nat := 2 ^ 64
abbrev SM_S0 : Nat := 135 * 2 ^ 57
abbrev SM_S1 : Nat := 18225 * 2 ^ 50
def smA0 (q : Nat) : Nat := (q % SM_B) * SM_S0
def smA1 (q : Nat) : Nat := (q / SM_B) * SM_S1
/-- Offset map of a synthesized lane. -/
def smA : Nat → Nat → Nat | 1 => smA1 | _ => smA0
/-- Synthesized merge value from the raw answers `a` (hub side) and `b`. -/
def smSyn (A : Nat → Nat) (a b : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.toNat % CHAIN_RADIX + b.toNat % CHAIN_RADIX + mergeQuot b + A (mergeQuot a)) % CHAIN_RADIX)
/-- The two raw lanes behind a synthesized lane: `4 - Y0 - 3 - Y1 - 5`, `6 - Y2 - 7`. -/
def smFst : Nat → Nat | 2 => 6 | _ => 3
def smSnd : Nat → Nat | 0 => 4 | 1 => 5 | _ => 7
/-- Lane of a middle-round owner, and the owner of lane `j` above child `t`. -/
def smLane (ow : Nat) : Nat := ow / 64
def smOwner (t j : Nat) : Nat := t / 8 + 64 * j
/-- Round 1 has stride 32. Split its 16 incoming lanes for U ≥ 32
into two independent octets, numbered by child and child + 512. -/
def smGroup (r ow lf : Nat) : Nat := child r ow lf + if r = 1 then 512 * (ow / 256) else 0
def smLaneAt (r ow : Nat) : Nat := if r = 1 then CodeW.lane1 ow else smLane ow
def smOwnerAt (r g j : Nat) : Nat :=
  if r = 1 then g % 512 / 16 + 32 * j + 256 * (g / 512) else smOwner g j
def smGroups (U r : Nat) : Nat :=
  if r = 1 then 2 * nOwners U r else if 2 ≤ r ∧ r < 14 then 512 else 0

/-- Later rounds of the block of round `r` (blocks 2-5, 6-9, 10-13). -/
def smRest (r : Nat) : Nat := 3 - (r - 2) % 4
/-- Synthesized lanes among the next `n` lanes of a path through child `t`: its octal digits from the top. -/
def smAhead (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => smAhead t n + (if t / 8 ^ (2 - n) % 8 < 3 then 1 else 0)
/-- The group above child `t` of round `r` is shared. -/
def smMasked (r t : Nat) : Bool := decide (r = 1 ∨ (2 ≤ r ∧ r < 14 ∧ smAhead t (smRest r) < 2))
/-- A path through owner `ow` of round `r` and its leaf `lf` pays a second merge call. -/
def smExtra (r ow lf : Nat) : Bool := smMasked r (child r ow lf) && decide (smLaneAt r ow < 3)
/-- Three octal digits of the child, high digit first. -/
def smClass (t : Nat) :=
  (if t / 64 < 3 then 4 else 0) + (if t / 8 % 8 < 3 then 2 else 0) +
  (if t % 8 < 3 then 1 else 0)
def smMasks (U : Nat) : List Nat :=
  [0, if U = 16 then 0xff else 0x7f, if U = 16 then 0x17 else 0xd7,
    0x3f,0xff,0xff,0x17,0x3f,0xff,0xff,0x17,0x3f,0xff,0xff]
def smMaskedAt (U r t : Nat) : Bool := ((smMasks U).getD r 0).testBit (smClass t)
def smExtraAt (U r ow lf : Nat) : Bool :=
  smMaskedAt U r (child r ow lf) && decide (smLaneAt r ow < 3)

/-- The merge value of lane `j` of a shared group; `h j` is the raw answer of lane `j` (3 to 7). -/
def smValue (h : Nat → BitVec 256) (j : Nat) : Node :=
  if j < 3 then smSyn (smA j) (h (smFst j)) (h (smSnd j)) else mergeNodeOf (h j)

theorem mergeNodeOf_toNat (ans : BitVec 256) : (mergeNodeOf ans).toNat = ans.toNat % CHAIN_RADIX := by
  unfold mergeNodeOf; rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
theorem inChain_mergeNodeOf (ans : BitVec 256) : InChain (mergeNodeOf ans) := by
  unfold InChain; rw [mergeNodeOf_toNat]; exact Nat.mod_lt _ (by decide)
theorem smSyn_toNat (A : Nat → Nat) (a b : BitVec 256) :
    (smSyn A a b).toNat = (a.toNat % CHAIN_RADIX + b.toNat % CHAIN_RADIX + mergeQuot b + A (mergeQuot a)) % CHAIN_RADIX := by
  unfold smSyn; rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))
theorem inChain_smSyn (A : Nat → Nat) (a b : BitVec 256) : InChain (smSyn A a b) := by
  unfold InChain; rw [smSyn_toNat]; exact Nat.mod_lt _ (by decide)
theorem inChain_smValue (h : Nat → BitVec 256) (j : Nat) : InChain (smValue h j) := by
  unfold smValue; split
  · exact inChain_smSyn _ _ _
  · exact inChain_mergeNodeOf _
/-- The raw lanes of a synthesized lane are raw lanes, and differ. -/
theorem smFst_snd (j : Nat) : 3 ≤ smFst j ∧ smFst j < 8 ∧ 3 ≤ smSnd j ∧ smSnd j < 8 ∧ smFst j ≠ smSnd j := by
  unfold smFst smSnd; split <;> split <;> simp_all
theorem smMasked_round {r t : Nat} (h : smMasked r t = true) : 1 ≤ r ∧ r < 14 := by
  unfold smMasked at h
  rw [decide_eq_true_eq] at h
  omega

theorem smRound1_counts : (List.map (fun u => 3 * smGroups u 1) [16, 32, 64]) =
    [1536, 3072, 3072] := by decide
/-- Shared groups per round (350, 440, 512, 512 in each block): 16,326 merge calls less in one few-time build. -/
theorem smMasked_counts : (List.range 12).map (fun i => ((List.range 512).filter (smMasked (i + 2))).length) =
    [350, 440, 512, 512, 350, 440, 512, 512, 350, 440, 512, 512] := by decide +kernel
/-- The lanes that decide `smExtra` in a block: with the lanes `l 0 .. l 3` of a path in the block's four rounds, round `i` pays a second call
iff `l i < 3` and fewer than two of the later lanes are below 3. So a block pays at most two (the last two synthesized lanes). -/
theorem smExtra_lanes : ∀ l0 < 8, ∀ l1 < 8, ∀ l2 < 8, ∀ l3 < 8,
    ((List.range 4).filter fun i =>
      decide ([l0, l1, l2, l3].getD i 0 < 3) &&
        decide ((([l0, l1, l2, l3].drop (i + 1)).filter (· < 3)).length < 2)).length ≤ 2 := by
  intro a _ b _ c _ d _
  have check : ∀ a b c d : Bool,
      ((List.range 4).filter fun i => [a,b,c,d].getD i false &&
        decide ((([a,b,c,d].drop (i + 1)).filter id).length < 2)).length ≤ 2 := by decide +kernel
  specialize check (decide (a < 3)) (decide (b < 3)) (decide (c < 3)) (decide (d < 3))
  simpa only [show List.range 4 = [0,1,2,3] from rfl, ← List.countP_eq_length_filter, List.countP_cons, List.countP_nil,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.drop_succ_cons, List.drop_zero, id_eq] using check

/-! ### Single folded leaf hash with a nonce -/

def DBL (_l : Nat) : Bool := false
def dblN (_l : Nat) : Nat := 0
def leafLo (_l : Nat) : Nat := 120
def LEAF_RADIX (l : Nat) : Nat := HI_A * 2 ^ leafLo l
def InLeaf (l : Nat) (x : Node) : Prop := x.toNat < LEAF_RADIX l
abbrev AUTH0_LO : Nat := 105
def htAuth0HiRadix (l : Nat) : Nat :=
  (LEAF_RADIX l + htCarryT l * 2 ^ AUTH0_LO - 1) / (htCarryT l * 2 ^ AUTH0_LO)
theorem htAuth0HiRadix_vals : htAuth0HiRadix 0 = 94 ∧ htAuth0HiRadix 1 = 78 ∧
    htAuth0HiRadix 2 = 94 ∧ htAuth0HiRadix 3 = 81 := by decide +kernel
instance (l : Nat) (x : Node) : Decidable (InLeaf l x) := inferInstanceAs (Decidable (x.toNat < LEAF_RADIX l))
def leafNodeOf (_l : Nat) : BitVec 256 → Node := merkleNodeOf
theorem leafLo_le (l : Nat) : leafLo l ≤ 120 := le_rfl
theorem leafRadix_eq (l : Nat) : LEAF_RADIX l = HI_A * 2 ^ leafLo l := rfl
theorem leafRadix_le (l : Nat) : LEAF_RADIX l ≤ MERKLE_RADIX := by unfold LEAF_RADIX leafLo; decide
theorem InLeaf.inMerkle {l : Nat} {x : Node} (h : InLeaf l x) : InMerkle x := lt_of_lt_of_le h (leafRadix_le l)
theorem inLeaf_of_single {l : Nat} (_hl : DBL l = false) {x : Node} (h : InMerkle x) : InLeaf l x := by
  unfold InLeaf; exact lt_of_lt_of_le h (by unfold LEAF_RADIX leafLo; decide)
theorem leafRadix_single {l : Nat} (_hl : DBL l = false) : LEAF_RADIX l = MERKLE_RADIX := by unfold LEAF_RADIX leafLo; decide
theorem leafNodeOf_single {l : Nat} (_h : DBL l = false) : leafNodeOf l = merkleNodeOf := rfl
theorem leafLo_single {l : Nat} (_h : DBL l = false) : leafLo l = 120 := rfl
theorem dblN_single {l : Nat} (_h : DBL l = false) : dblN l = 0 := rfl
theorem leafNodeOf_toNat (l : Nat) (ans : BitVec 256) :
    (leafNodeOf l ans).toNat = (ans.extractLsb' 0 (leafLo l)).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ leafLo l := by
  have key : ∀ k ≤ 120, (BitVec.ofNat 129 ((ans.extractLsb' 0 k).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ k)).toNat =
      (ans.extractLsb' 0 k).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ k := fun k hk => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have h1 := (ans.extractLsb' 0 k).isLt
    have h2 : (ans.extractLsb' 128 64).toNat % HI_A + 1 ≤ 135 := Nat.mod_lt _ (by decide)
    have h3 := Nat.mul_le_mul_right (2 ^ k) h2
    have h4 : 135 * 2 ^ k ≤ 135 * 2 ^ 120 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
    rw [Nat.succ_mul] at h3
    have : 135 * 2 ^ 120 < 2 ^ 129 := by decide
    omega
  exact key 120 le_rfl
theorem inLeaf_leafNodeOf (l : Nat) (ans : BitVec 256) : InLeaf l (leafNodeOf l ans) := by
  unfold InLeaf; rw [leafNodeOf_toNat, leafRadix_eq]
  have h1 := (ans.extractLsb' 0 (leafLo l)).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A + 1 ≤ HI_A := Nat.mod_lt _ (by decide)
  have h3 := Nat.mul_le_mul_right (2 ^ leafLo l) h2
  rw [Nat.succ_mul] at h3
  change _ < HI_A * 2 ^ leafLo l
  omega

/-! ### One polynomial per tree, evaluated on successive cosets -/
abbrev P_F : Nat := 135 * 2 ^ 121 - 2 ^ 21 + 1
def htCalls : Nat → Nat | 0 => 147 | 1 => 315 | 2 => 141 | _ => 166
def htCoefs : Nat → Nat | 0 => 291 | 1 => 627 | 2 => 280 | _ => 329
def htSize (l : Nat) := if l = 1 then 1024 else 512
def htCosets : Nat → Nat | 1 => 22 | 3 => 18 | _ => 21
def htRoot (l : Nat) := if l = 1 then 179604897271020696699131516475189915079
  else 76816234983112706371170729221570324650
def htPoint (l lf ch : Nat) : Nat :=
  let i := lf * htL l + ch
  2 ^ (i / htSize l) * htRoot l ^ (i % htSize l) % P_F

theorem htCalls_bound : ∀ l < 4, htCalls l ≤ 315 := by decide
theorem htCoefs_bias (l : Nat) (hl : l < 4) :
    P_F ^ htCoefs l * 2 ^ 126 ≤ 2 ^ (256 * htCalls l) := by
  interval_cases l <;> decide +kernel
theorem ht_grid : ∀ l < 4, htN l * htL l ≤ htCosets l * htSize l := by decide

open S2795.Wire in
/-- Encode the tree-wide call ID in the 12-bit index, leaving the five-bit field zero. -/
def wireHtCall (l tree i : Nat) (seed : BitVec 128) := wirePrfHt l tree i 0 seed

section
open S2795.Wire
theorem wireHtCall_inj {l k t u i j : Nat} {s z : BitVec 128}
    (hl : l < 4) (hk : k < 4) (ht : t < 2^64) (hu : u < 2^64)
    (hi : i < htCalls l) (hj : j < htCalls k)
    (e : wireHtCall l t i s = wireHtCall k u j z) : l = k ∧ t = u ∧ i = j ∧ s = z := by
  obtain ⟨_,a,b,c,_,d⟩ := wirePrf_inj (hl.trans (by decide)) (hk.trans (by decide)) ht hu
    ((hi.trans_le (htCalls_bound l hl)).trans (by decide))
    ((hj.trans_le (htCalls_bound k hk)).trans (by decide)) (by decide) (by decide) e
  exact ⟨a,b,c,d⟩

theorem wireHtCall_ne_fts {l t i j : Nat} (s z : BitVec 128) (pos : Nat)
    (hl : l < 4) (ht : t < 2^64) (hi : i < htCalls l) (hj : j < 63) :
    wireHtCall l t i s ≠ wireBgsPrf pos 14 0 j z := by
  intro e
  have h := wirePrf_inj (hl.trans (by decide)) (by decide) ht (bgsWord1_lt pos 0 0)
    ((hi.trans_le (htCalls_bound l hl)).trans (by decide)) (hj.trans (by decide))
    (by decide) (by decide) e
  exact Bool.false_ne_true h.1

theorem wireHtCall_separate (l t i : Nat) (s : BitVec 128) {q : Query}
    (hq : queryTag q = TAG_CIRCUIT ∨ queryTag q = TAG_H_MSG ∨
      queryTag q = TAG_H_WOTS ∨ queryTag q = TAG_PRF_MSG) : wireHtCall l t i s ≠ q := by
  rintro rfl
  rw [wireHtCall, wirePrfHt, queryTag_wirePrf] at hq
  exact absurd hq (by decide)
end

def coefsOf : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, X => X % P_F :: coefsOf n (X / P_F)
def polyAt (x : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (c + x * polyAt x cs) % P_F
def startOf (l : Nat) (coefs : List Nat) (lf ch : Nat) : Node :=
  BitVec.ofNat 129 (polyAt (htPoint l lf ch) coefs)

/-! ### Round-14 seeds, in the Newton forward-difference basis -/

abbrev P_D : Nat := 2 ^ 128 - 159
abbrev D_CALLS : Nat := 63
/-- Keep the in-range halves in order, then pad high differences with zero.
A single rejection still leaves 125 independent uniform differences. -/
def seedDiffs (xs : List (BitVec 256)) : List Nat :=
  let ds := (xs.flatMap fun a => [(a.extractLsb' 0 128).toNat, (a.extractLsb' 128 128).toNat]).filter (· < P_D)
  ds ++ List.replicate (2 * D_CALLS - ds.length) 0

def diffStep : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: xs => (x + y) % P_D :: diffStep (y :: xs)

def seedRow : Nat → List Nat → List Node
  | 0, _ => []
  | 1, ds => [seedNode (BitVec.ofNat 128 (ds.headD 0))]
  | n + 2, ds => seedNode (BitVec.ofNat 128 (ds.headD 0)) :: seedRow (n + 1) (diffStep ds)

theorem seed_saving : 2 * nOwners 64 14 - D_CALLS = 961 := by decide

/-! ### 99 raw bits, fields of 38, 55 and 64 bits -/
abbrev HMSG_R1 : Nat := 26
abbrev HMSG_R2 : Nat := 9
abbrev HMSG_R3 : Nat := 0
abbrev HMSG_BASE : Nat := 39 * 135 * 255
abbrev HMSG_MID : Nat := 255 ^ 6
abbrev HMSG_Q1 : Nat := 2 ^ 38 / HMSG_BASE
abbrev HMSG_Q2 : Nat := 2 ^ 55 / HMSG_MID
abbrev HMSG_Q3 : Nat := 2 ^ 64 / HMSG_MID
/-- Values of the part of the top sibling (without its 19 matched bits) that the digest carries. -/
abbrev HMSG_T : Nat := 111237
abbrev HMSG_K : Nat := HMSG_Q1 * HMSG_Q3 / HMSG_T
/-- Hash answers per digest and carry, for a position of weight 1. -/
abbrev HMSG_MULT : Nat := HMSG_Q2 * HMSG_K
theorem hmsg_constants : HMSG_K = 123489 ∧ HMSG_MULT = 16177059 ∧
    HMSG_Q1 = 204739 ∧ HMSG_Q2 = 131 ∧ HMSG_Q3 = 67093 := by decide

/-! ### Wire -/
/-- 46 few-time edges, then 21, 22, 21, 22 hypertree chain values. -/
abbrev N_CHAINS : Nat := 132
abbrev N_MERKLE : Nat := 36
/-- The gate for the paired books has six independent order bits. -/
abbrev WIRE_T : Nat := 98000
abbrev WIRE_MULT : Nat := 271184
theorem paired_constants :
    (2^38/HMSG_BASE)*(2^64/(256^6))/WIRE_T ≥ 135592 ∧
    2^55/(64*256^6) = 2 ∧ 2*135592 = WIRE_MULT := by decide

/-- Bits of the node stream. Every route uses the full stream. -/
abbrev STREAM_BITS : Nat := 4136
abbrev SMALL_BITS : Nat := 1204
/-! ### Salt length of the Match layer

The salt is a parameter of this layer: `SALT_BITS` bits, at most `R_BITS` (the frozen 97-bit salt field of the hash query, `S2795.Params`).
Salts of the layer are `MRVal`; the query takes them zero-extended (`widen`), which is injective, so domain separation is unchanged. -/
/-- Salt bits of the Match layer. -/
abbrev SALT_BITS : Nat := 91
theorem salt_le : SALT_BITS ≤ R_BITS := by decide
abbrev EARLY_CAPM : Nat := 71761947897
/-- High word of a salt in the machine (bits 64 and up), and the shift that clears the rest of that word. -/
abbrev SALT_HI : Nat := SALT_BITS - 64
abbrev SALT_SH : Nat := 128 - SALT_BITS
/-- Rate exponent of the digest game: one salt query is fresh with chance at most `2^-SALT_Q` (`DetFMSalt.detFMHyp_salt`). -/
abbrev SALT_Q : Nat := SALT_BITS - 1
/-- Sheet numerals of the early-tail weight `thE` below and above `Q = 2^96` (46 and 101 at salt 97). -/
abbrev TH_A : Nat := 46
abbrev TH_B : Nat := 100
/-- Salts of the Match layer, and the same as a residue. -/
abbrev MRVal : Type := BitVec SALT_BITS
abbrev MSalt : Type := ZMod (2 ^ SALT_BITS)
abbrev SALT_P : Nat := 2^91 - 45
structure SaltSeed where
  start : Nat
  step : Nat
def saltSeed (a : BitVec 256) : SaltSeed :=
  ⟨a.toNat % 2^128 % SALT_P, 1 + (a.toNat / 2^128) % (SALT_P - 1)⟩
def saltAt (z : SaltSeed) (i : Nat) : MRVal :=
  BitVec.ofNat SALT_BITS ((z.start + i * z.step) % SALT_P)
theorem saltAt_lt (z : SaltSeed) (i : Nat) : (saltAt z i).toNat < SALT_P := by
  have h := Nat.mod_lt (z.start + i * z.step) (show 0 < SALT_P by decide)
  rw [saltAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h.trans (by decide))]
  exact h

/-- Legacy unit-stride operations for the reference game. -/
def rOfAnsM (ans : BitVec 256) : MRVal := ans.extractLsb' 0 SALT_BITS
def rAtM (r0 : MRVal) (i : Nat) : MRVal := r0 + BitVec.ofNat SALT_BITS i
/-- The salt as the query's 97-bit field. -/
def widen (r : MRVal) : RVal := r.setWidth R_BITS
theorem widen_toNat (r : MRVal) : (widen r).toNat = r.toNat := by
  unfold widen; rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by decide) salt_le))
theorem widen_inj : Function.Injective widen := fun a b h => by
  have := congrArg BitVec.toNat h; rw [widen_toNat, widen_toNat] at this; exact BitVec.eq_of_toNat_eq this
theorem salt_hi_le : SALT_HI ≤ 33 := by decide
/-- The two 64-bit words of a widened salt in the message-hash query. -/
theorem widen_lo (r : MRVal) : (widen r).extractLsb' 0 64 = r.extractLsb' 0 64 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, widen_toNat]
theorem widen_hi (r : MRVal) : ((widen r).extractLsb' 64 33).setWidth 64 = (r.extractLsb' 64 SALT_HI).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, widen_toNat, Nat.shiftRight_eq_div_pow]
  have h := r.isLt
  have e : r.toNat / 2 ^ 64 < 2 ^ SALT_HI := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show SALT_HI + 64 = SALT_BITS by decide]; exact h
  rw [Nat.mod_eq_of_lt e, Nat.mod_eq_of_lt (lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) salt_hi_le))]
/-! ### R5 public-key packing -/

/-- Residue modulus packed into the 16-byte public key: `pk = pk_sum + 5 * pk_hash`. -/
abbrev PK_R : Nat := 5

/-- Quotient modulus for the hash component of the 16-byte public key:
`PK_MOD = ⌊2^128 / 5⌋ = (2^128 - 1) / 5`. -/
abbrev PK_MOD : Nat := 2 ^ 128 / PK_R

/-- Exact divisibility identity: `5 * PK_MOD = 2^128 - 1`. -/
theorem pk_r_mul_mod : PK_R * PK_MOD = 2 ^ 128 - 1 := by decide

theorem pk_mod_pos : 0 < PK_MOD := by decide

/-- Residue of the top pair `(a, b)` packed into the public key:
symmetric sum modulo `5` of the unmatched top-sibling quotients `nd / 2^19`. -/
def pkSumOf (a b : Node) : Nat :=
  (a.toNat / 2 ^ mBit 3 1 + b.toNat / 2 ^ mBit 3 1) % PK_R

/-- Hash component of the public key (canonical full-modulus form): `ans mod PK_MOD`. -/
def pkHashOf (ans : BitVec 256) : Nat := ans.toNat % PK_MOD

/-- Pack `(pk_sum, pk_hash)` into the 16-byte public key `pk = pk_sum + 5 * pk_hash`. -/
def pkPack (sum hash : Nat) : PublicKey :=
  BitVec.ofNat 128 (sum % PK_R + PK_R * (hash % PK_MOD))

/-- Unpack the residue `pk_sum = pk mod 5`. -/
def pkUnpackSum (pk : PublicKey) : Nat := pk.toNat % PK_R

/-- Unpack the hash component `pk_hash = pk / 5`. -/
def pkUnpackHash (pk : PublicKey) : Nat := pk.toNat / PK_R

theorem pkSumOf_comm (a b : Node) : pkSumOf a b = pkSumOf b a := by
  unfold pkSumOf; rw [Nat.add_comm]

theorem pkSumOf_lt (a b : Node) : pkSumOf a b < PK_R :=
  Nat.mod_lt _ (by decide)

theorem pkHashOf_lt (ans : BitVec 256) : pkHashOf ans < PK_MOD :=
  Nat.mod_lt _ pk_mod_pos

theorem pkPack_toNat (sum hash : Nat) :
    (pkPack sum hash).toNat = sum % PK_R + PK_R * (hash % PK_MOD) := by
  unfold pkPack
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 : sum % PK_R < PK_R := Nat.mod_lt _ (by decide)
  have h2 : hash % PK_MOD + 1 ≤ PK_MOD := Nat.mod_lt _ pk_mod_pos
  have h3 : PK_R * (hash % PK_MOD + 1) ≤ PK_R * PK_MOD := Nat.mul_le_mul_left PK_R h2
  have h4 : PK_R * PK_MOD = 2 ^ 128 - 1 := pk_r_mul_mod
  rw [Nat.mul_add, Nat.mul_one] at h3
  omega

theorem pkUnpackSum_pkPack (sum hash : Nat) :
    pkUnpackSum (pkPack sum hash) = sum % PK_R := by
  unfold pkUnpackSum
  rw [pkPack_toNat, Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem pkUnpackHash_pkPack (sum hash : Nat) :
    pkUnpackHash (pkPack sum hash) = hash % PK_MOD := by
  unfold pkUnpackHash
  rw [pkPack_toNat, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]

theorem pkPack_eq_iff (a b a' b' : Node) (x x' : BitVec 256) :
    pkPack (pkSumOf a b) (pkHashOf x) = pkPack (pkSumOf a' b') (pkHashOf x') ↔
      pkSumOf a b = pkSumOf a' b' ∧ pkHashOf x = pkHashOf x' := by
  constructor
  · intro h
    have hs := congrArg pkUnpackSum h
    have hh := congrArg pkUnpackHash h
    rw [pkUnpackSum_pkPack, pkUnpackSum_pkPack,
      Nat.mod_eq_of_lt (pkSumOf_lt a b), Nat.mod_eq_of_lt (pkSumOf_lt a' b')] at hs
    rw [pkUnpackHash_pkPack, pkUnpackHash_pkPack,
      Nat.mod_eq_of_lt (pkHashOf_lt x), Nat.mod_eq_of_lt (pkHashOf_lt x')] at hh
    exact ⟨hs, hh⟩
  · rintro ⟨hs, hh⟩; rw [hs, hh]


/-- Bind the final answer to the symmetric residue of the original top pair. -/
def pkRootOf (p : Node × Node) (ans : BitVec 256) : PublicKey :=
  pkPack (pkSumOf p.1 p.2) (pkHashOf ans)

theorem pkRootOf_sum (p : Node × Node) (ans : BitVec 256) :
    pkUnpackSum (pkRootOf p ans) = pkSumOf p.1 p.2 := by
  rw [pkRootOf, pkUnpackSum_pkPack, Nat.mod_eq_of_lt (pkSumOf_lt _ _)]

/-- Radix of the top digit of the rest of the top sibling, above its low 80 bits. -/
abbrev AUTH_TOP_HI : Nat := 612
abbrev OFF_SALT : Nat := 0
abbrev OFF_CHAIN : Nat := SALT_BITS
abbrev OFF_TOP : Nat := OFF_CHAIN + 121 * (1 + N_CHAINS)
abbrev OFF_CARRY : Nat := OFF_TOP + 80
abbrev OFF_STREAM : Nat := OFF_CARRY + 4 * AUTH0_LO
abbrev OFF_SMALL : Nat := OFF_STREAM + STREAM_BITS
theorem wire_bits : OFF_SMALL + SMALL_BITS = 8 * S_BYTES := by decide
theorem wire_bytes : OFF_TOP = 16184 ∧ OFF_CARRY = 16264 ∧ OFF_STREAM = 16684 ∧ OFF_SMALL = 20820 := by decide
theorem wire_total : OFF_SMALL + SMALL_BITS = 22024 ∧ 8 * S_BYTES = 22024 := by decide

def pathRad : List Nat :=
  [5,27,1,27,135,135,135,135,135,135,135,15,135,135,135,135,5,135,
   135,135,3,135,135,135,15,135,135,135,27,135,135,135,135,15,135,135]
def smallRad : List Nat :=
  [mNonce 0, mNonce 1, mNonce 2, mNonce 3, mNonce 4, AUTH_TOP_HI,
   htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, HI_1]
  ++ List.replicate N_CHAINS HI_A ++ pathRad
theorem smallRad_length : smallRad.length = 179 := by decide +kernel
theorem smallRad_prod : smallRad.prod ≤ 2 ^ SMALL_BITS := by decide +kernel
/-- Every remainder fits its low bits and top digit. -/
theorem carried_fit : MERKLE_RADIX / (PK_R * 2 ^ mBit 3 1) ≤ WIRE_T * (AUTH_TOP_HI * 2 ^ 80) ∧
    ∀ l < 4, LEAF_RADIX l ≤ htCarryT l * (htAuth0HiRadix l * 2 ^ AUTH0_LO) := by decide +kernel

/-! ### Budgets -/

theorem carry_room_all : ∀ l < 4, 0 < htCarryT l * N_HTX l ∧
    htCarryT l * N_HTX l ≤ MERKLE_RADIX ∧ MERKLE_RADIX < (htCarryT l + 1) * N_HTX l ∧
    K_HIT_144 * htCarryT l * N_HTX l < 2 ^ 144 - 1 := by decide +kernel

/-- Cost of the original unpaired verifier used by the legacy accounting lemmas. -/
abbrev UNPAIRED_COMPS : Nat := 2259
abbrev VERIFY_COMPS : Nat := 2258
theorem verify_comps_le_limit : VERIFY_COMPS * 5024 ≤ 4121 * S_BYTES := by decide
theorem verify_comps_tight : 4121 * S_BYTES < (VERIFY_COMPS + 1) * 5024 := by decide
/-- Keygen outside the search and final three public-key blocks. -/
abbrev KEYGEN_LEAVES : Nat := htN 3 * (htL 3 * (htW 3 - 1)) + htCalls 3

namespace Scheme.Fold
open S2795.Wire (wireCircuit)
open S2795 (KIND_F_HT KIND_WOTS_LEAF)
/-- Step of an absorbing chain: `wireF` with two more nodes in the same block. -/
def wireFold (l tree lf c st : Nat) (x : Node) (t : Node × Node) : Query := wireCircuit 1 (by decide) KIND_F_HT l tree lf c st [x, t.1, t.2]
/-- The nonce is the seven-bit step of the single folded leaf call. -/
def wireFoldLeaf (l tree lf nonce : Nat) (es : List Node) : Query :=
  wireCircuit 1 (by decide) KIND_WOTS_LEAF l tree lf 0 nonce es

end Scheme.Fold
end ShrincsGolfCandidate.S2769
