import ShrincsGolf
import Mathlib.Tactic.IrreducibleDef

/-!
# `S = 2,873 B` (`W10-2873`) Parameters and 129-bit Nodes

Locked parameter set for Wave 10 (`9L5` Butterfly FTS + Wave 9B Hypertree Carry):
- `S = 2,873 B` (`22,984` bits = `SMALL 1,163 b` + `RAW 21,820 b` + `1` zero pad bit), `C_LIMIT = 574,600`;
- `9L5` Butterfly FTS (`r=9, L=5, T=32, u=4, O0=16, Omid=128`, caps `[5,6,7,6,5,8]`, `E = 14`,
  `BGS_N = 6,804`, `BGS_NP = 2,300`), `wireBgsLeaf` restored on Layer 8 (`gtRouteB = 0`,
  `BGS_OWNER7_BLOCKS = 681`, `BGS_SIGN_BLOCKS = 708,254`, `BGS_VERIFY_BLOCKS = 444`);
- hypertree `(h, n, L, w, V)` = `(9,512,20,65,522), (9,512,20,65,522), (10,1024,22,43,402), (9,418,22,43,402)`
  (`inst = 112,206,020,608`), uniform `PR_BITS = 30`, PR counter radices
  `[1151867, 1151867, 1101873, 1101873]`, `REJ_CAP = 15`,
  Unranked WOTS+C B1 digest carry (`C = 1`, `WOTS_HIT_K = 489`, `T = [55393, 55393, 52989, 52989]`,
  carried `auth[l][0]` raw widths `[109, 109, 109, 109]`, `sq = [5, 5, 6, 6]`);
- Joint `X51` `H_msg` top-tree digest carry (`auth[3][8]`, Merkle slot `40`):
  `T_GATE = 59,000,000`, `HMSG_CARRY_T = 91,306`, raw width `108`, `sq38 < 7`, `maxQ = 548,864`;
- radices `M_c = 134·2^121 = 67·2^122`, `M_a = 134·2^120 = 67·2^121`, `M_1 = 141·2^121`;
- `R` raw `97` bits (`R_i = (R_0 + i) mod 2^97`, `i < 2^26 = M_FTS`);
- `KEYGEN_BLOCKS = 394,507 ≤ 395,263`, `VERIFY_MAX_BLOCKS = 2,355 ≤ ⌊4121·2873/5024⌋ = 2,356`.
-/

namespace ShrincsGolfCandidate.Bgs4

open ShrincsGolf

/-! ### Competition objects & layout -/

def S_BYTES : Nat := 2873
def C_LIMIT : Nat := 574600

def LAYOUT_SK  : Nat := 0
def LAYOUT_PK  : Nat := 32
def LAYOUT_MSG : Nat := 48
def LAYOUT_SIG : Nat := 80

def bgs4Sizes : Sizes := ⟨S_BYTES⟩
def PUB_BYTES : Nat := 2873
def pubSizes : Sizes := ⟨PUB_BYTES⟩
def bgs4Layout : Layout :=
  { message := LAYOUT_MSG, secretKey := LAYOUT_SK, publicKey := LAYOUT_PK, signature := LAYOUT_SIG }

/-! ### Hypertree & WOTS+C parameters (`d = 4, H = 37`) -/

def D_LAYERS : Nat := 4
def H_TOTAL  : Nat := 37

def htHeight : Nat → Nat
  | 0 => 9
  | 1 => 9
  | 2 => 10
  | _ => 9

def htBitOffset : Nat → Nat
  | 0 => 0
  | 1 => 9
  | 2 => 18
  | 3 => 28
  | _ => 37

def htTreeBits : Nat → Nat
  | 0 => 28
  | 1 => 19
  | 2 => 9
  | _ => 0

def htTree (l : Nat) (pos : Nat) : Nat := pos / 2 ^ (htBitOffset l + htHeight l)
def htLeaf (l : Nat) (pos : Nat) : Nat := (pos / 2 ^ htBitOffset l) % 2 ^ htHeight l

def htN : Nat → Nat
  | 0 => 512
  | 1 => 512
  | 2 => 1024
  | _ => 418

def HT_INST : Nat := 112206020608

theorem htInst_eq : HT_INST = htN 0 * htN 1 * htN 2 * htN 3 := by decide

def posInRange (pos : Nat) : Bool := (List.range 4).all fun l => decide (htLeaf l pos < htN l)
def htMerged (l : Nat) : Bool := decide (l < 3)

def htL : Nat → Nat
  | 0 => 20
  | 1 => 20
  | 2 => 22
  | _ => 22

/-- Meet-in-the-Middle half length `H = L / 2` (`10` on layers `0, 1`, `11` on layers `2, 3`). -/
def htHalfL (l : Nat) : Nat := htL l / 2

theorem htL_eq_two_mul_half (l : Nat) : htL l = 2 * htHalfL l := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htL, htHalfL]

def htW : Nat → Nat
  | 0 => 65
  | 1 => 65
  | 2 => 43
  | _ => 43

def htV : Nat → Nat
  | 0 => 522
  | 1 => 522
  | 2 => 402
  | _ => 402

def htL0 (l : Nat) : Nat := (htL l + 1) / 2
def htL1 (l : Nat) : Nat := htL l / 2
def htW0 (l : Nat) : Nat := htW l ^ htL0 l
def htW1 (l : Nat) : Nat := htW l ^ htL1 l

/-- `H_wots` hit multiplicity `k = 489 = ⌊32768 / 67⌋` (`489 / 2^136 + 2^-256 ≤ c - 2^-182`):
    Unranked WOTS+C B1 digest carry reads `X136 = ans[0..136) < WOTS_HIT_K * htCarryT l * N_HTX l`. -/
def WOTS_HIT_K : Nat := 489
def WOTS_HIT_E : Nat := 8

/-- Unranked WOTS+C B1 digest carry radix `T_l = ⌊2^136 / (WOTS_HIT_K * N_HTX l)⌋`:
    `[55393, 55393, 52989, 52989]`. -/
def htCarryT : Nat → Nat
  | 0 => 55393
  | 1 => 55393
  | 2 => 52989
  | _ => 52989

/-- Raw bit width of carried `auth[l][0]` (`[109, 109, 109, 109]`). -/
def htCarryRawBits : Nat → Nat
  | 0 => 109
  | 1 => 109
  | 2 => 109
  | _ => 109

/-- `SMALL` quotient radix `sq` of carried `auth[l][0]` (`[5, 5, 6, 6]`). -/
def htCarrySqRadix : Nat → Nat
  | 0 => 5
  | 1 => 5
  | 2 => 6
  | _ => 6

/-- Maximum canonical quotient `q = carry + T_l · sq` for `auth[l][0] < 67 · 2^121`
    (`67 · 2^12 = 274,432` on all 4 layers). -/
def htCarryMaxQ : Nat → Nat
  | 0 => 274432
  | 1 => 274432
  | 2 => 274432
  | _ => 274432

theorem htCarryT_pos (l : Nat) : 0 < htCarryT l := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarryT]

theorem htCarrySqRadix_pos (l : Nat) : 0 < htCarrySqRadix l := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarrySqRadix]

def htWotsLeafBlocks : Nat → Nat
  | 0 | 1 => 6
  | _ => 6

theorem one_le_htWotsLeafBlocks (l : Nat) : 1 ≤ htWotsLeafBlocks l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htWotsLeafBlocks]

theorem htWotsLeafBlocks_words (l : Nat) : 2 + 2 * htL l ≤ 8 * htWotsLeafBlocks l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htWotsLeafBlocks, htL]

/-- Uniform per-layer PR rejection exponent (`30` on all 4 layers). -/
def PR_BITS : Nat := 30
def htPrBits (_l : Nat) : Nat := PR_BITS

def htRadix : Nat → Nat
  | 0 => 1151867
  | 1 => 1151867
  | 2 => 1101873
  | _ => 1101873

def htMaxCtr (l : Nat) : Nat := htRadix l

theorem htMaxCtr_le (l : Nat) : htMaxCtr l ≤ 2 ^ 23 := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp only [htMaxCtr, htRadix]; decide

theorem htMaxCtr_pos (l : Nat) : 0 < htMaxCtr l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp only [htMaxCtr, htRadix]; decide

def HT_CANDS : Nat := 1
def htWireRadix (l : Nat) : Nat := htRadix l

theorem htWireRadix_eq_htMaxCtr (l : Nat) : htWireRadix l = htMaxCtr l := rfl
theorem htWireRadix_pos (l : Nat) : 0 < htWireRadix l := htMaxCtr_pos l
theorem htWireRadix_le (l : Nat) : htWireRadix l ≤ htMaxCtr l := le_rfl

theorem htMaxCtr_le_cands (l : Nat) : htMaxCtr l ≤ HT_CANDS * htWireRadix l := by
  simp [HT_CANDS, htWireRadix, htMaxCtr]

theorem htCand_lt (l : Nat) {c k : Nat} (hc : c < htWireRadix l) (hk : k < HT_CANDS) :
    c + k * htWireRadix l < 2 ^ 23 := by
  have hk0 : k = 0 := by unfold HT_CANDS at hk; omega
  subst hk0
  have hle := htMaxCtr_le l
  have hc' : c < htMaxCtr l := hc
  omega

/-! ### BGS-CC few-time signature parameters (`9L5` butterfly) -/

def BGS_K      : Nat := 1
def BGS_L      : Nat := 5
def BGS_T      : Nat := 32
def BGS_R      : Nat := 9
def BGS_B      : Nat := 2
def BGS_U      : Nat := 4
def BGS_O      : Nat := 16
def BGS_O_MID  : Nat := 128
def BGS_E      : Nat := 14
def BGS_N      : Nat := 6804
def BGS_NP     : Nat := 2300
def BGS_NP5    : Nat := 64363430000000000
def BGS_N5     : Nat := BGS_NP5
def BGS_NP4    : Nat := 27984100000000
def BGS_N4     : Nat := BGS_NP4
def BGS_Q5     : Nat := 286
def BGS_Q4     : Nat := 659186
def BGS_Q64    : Nat := BGS_Q4
def BGS_LIM5   : Nat := 18407940980000000000
def BGS_LIM4   : Nat := 18446726942600000000

/-- Joint `X51` `H_msg` top-tree digest carry parameters (`auth[3][8]`, Merkle slot `40`):
    `W0 = pos_lo28 [0..28) | x51_lo36 [28..64)`,
    `W1 = uIdx [0..4) | leaves [4..49) | x51_hi15 [49..64)`,
    `X51 = x51_lo36 + 2^36 * x51_hi15 < N3 * HMSG_CARRY_T * T_GATE`. -/
def GATE_BITS           : Nat := 40
def T_GATE              : Nat := 59000000
def HMSG_CARRY_T        : Nat := 91306
def HMSG_CARRY_RAW_BITS : Nat := 108
def HMSG_CARRY_SQ_RADIX : Nat := 7
def HMSG_CARRY_MAX_Q    : Nat := 548864
def HMSG_CARRY_SLOT     : Nat := 40
def HMSG_X51_LIM        : Nat := htN 3 * HMSG_CARRY_T * T_GATE
def BGS_NK              : Nat := BGS_NP
def BGS_GATE_B          : Nat := GATE_BITS
def BGS_GATE_T          : Nat := T_GATE

theorem hmsgCarryT_pos : 0 < HMSG_CARRY_T := by decide
theorem hmsgCarrySqRadix_pos : 0 < HMSG_CARRY_SQ_RADIX := by decide
theorem hmsgX51Lim_lt : HMSG_X51_LIM < 2 ^ 51 := by decide

def FTS_CTR_BITS : Nat := 26
def CTR_FTS_BITS : Nat := FTS_CTR_BITS
def M_FTS        : Nat := 67108864   -- 2 ^ 26
def SKIP_TOP_LAYER : Nat := 3
def R_BITS : Nat := 97

def bgsCap : Nat → Nat
  | 0 => 5
  | 1 => 6
  | 2 => 7
  | 3 => 6
  | 4 => 5
  | _ => 8

def bgsLayerOwners (s : Nat) : Nat := if s = 0 then BGS_O else BGS_O_MID
def BGS_LEAF_GUARD_TOP_LAYER : Nat := BGS_R - 1
def FTS_NODES : Nat := 58
def BGS_NODES : Nat := FTS_NODES
def TOTAL_NODES : Nat := 179

/-! ### Split signature layout (`S = 2,873 B = 22,984` bits, `1` zero pad bit) -/

def FRAC_C        : Nat := 134
def FRAC_1        : Nat := 141
def FRAC_D        : Nat := FRAC_C
def FRAC_HI       : Nat := 134
def STEP1_HI      : Nat := 141
def CHAIN_LO_BITS  : Nat := 121
def MERKLE_LO_BITS : Nat := 120
def STEP1_LO_BITS  : Nat := 121
def M_CHAIN       : Nat := FRAC_C * 2 ^ CHAIN_LO_BITS
def M_MERKLE      : Nat := FRAC_C * 2 ^ MERKLE_LO_BITS
def M_SLOT        : Nat := FRAC_1 * 2 ^ CHAIN_LO_BITS
def T_FTS         : Nat := 2 ^ 26
def CHAIN_RADIX  : Nat := 134 * 2 ^ 121
def MERKLE_RADIX : Nat := 134 * 2 ^ 120
def STEP1_RADIX  : Nat := 141 * 2 ^ 121

theorem chainRadix_eq_mChain : CHAIN_RADIX = M_CHAIN := by decide

def WIRE_HI        : Nat := 67
def CHAIN_WIRE_LO  : Nat := 122
def MERKLE_WIRE_LO : Nat := 121
def STEP1_WIRE_LO  : Nat := 121

theorem wire_split : CHAIN_RADIX = WIRE_HI * 2 ^ CHAIN_WIRE_LO ∧
    MERKLE_RADIX = WIRE_HI * 2 ^ MERKLE_WIRE_LO ∧ STEP1_RADIX = STEP1_HI * 2 ^ STEP1_WIRE_LO := by decide

def STEP1_SLOTS  : Nat := 13
def CHAIN_SLOTS  : Nat := 125
def MERKLE_SLOTS : Nat := 41

theorem htCarryMaxQ_mul (l : Nat) : htCarryMaxQ l * 2 ^ htCarryRawBits l = MERKLE_RADIX := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarryMaxQ, htCarryRawBits, MERKLE_RADIX]

theorem htCarryMaxQ_le_prod (l : Nat) : htCarryMaxQ l ≤ htCarryT l * htCarrySqRadix l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htCarryMaxQ, htCarryT, htCarrySqRadix]

theorem hmsgCarryMaxQ_mul : HMSG_CARRY_MAX_Q * 2 ^ HMSG_CARRY_RAW_BITS = MERKLE_RADIX := by decide
theorem hmsgCarryMaxQ_le_prod : HMSG_CARRY_MAX_Q ≤ HMSG_CARRY_T * HMSG_CARRY_SQ_RADIX := by decide

/-- Bit offsets (`S = 2,873 B = 22,984` bits, `1` zero pad bit):
    `SMALL` `[0, 1163)` (`37 × 32` limbs, top 11 bits; `4` counters + `4` carried HT `sq` + `1` carried `sq38`
      + `13` base-`141` + `161` base-`67`),
    slot `lo121` `[1163, 2736)`, `R` `97b` `[2736, 2833)`, chain `lo122` `[2833, 18083)`,
    Merkle `RAW` `[18083, 22983)` (`36 × 121 + 4 × 109 + 108 = 4,900b`),
    `1` zero pad bit at `[22983, 22984)`. -/
def SMALL_BITS          : Nat := 1163
def BIT_STEP1           : Nat := 1163
def BIT_R               : Nat := 2736
def BIT_CHAIN_LO        : Nat := 2833
def BIT_MERKLE_LO       : Nat := 18083
def BIT_PAD             : Nat := 22983
def SMALL_DIGITS        : Nat := 183
def SMALL_LIMBS         : Nat := 37
def SMALL_ACTIVE_LIMBS  : Nat := 37
def SMALL_TOP_LIMB_BITS : Nat := 11
def BIT_RAW             : Nat := SMALL_BITS
def PAD_BITS            : Nat := 1
def N_WIRE_NODES        : Nat := 180
def N_WIRE_SLOT         : Nat := 13
def N_WIRE_CHAIN        : Nat := 125
def N_WIRE_MERKLE       : Nat := 41

/-- Layer index if Merkle slot `k < 41` is a carried `auth[l][0]` (`4, 13, 22, 32`), else `none`. -/
def merkleCarryLayer : Nat → Option Nat
  | 4 => some 0
  | 13 => some 1
  | 22 => some 2
  | 32 => some 3
  | _ => none

/-- True iff Merkle slot `k < 41` is the `H_msg`-carried top-tree auth node `auth[3][8]` (slot `40`). -/
def merkleIsHMsgCarry (k : Nat) : Bool := decide (k = HMSG_CARRY_SLOT)

/-- Raw bit width of Merkle slot `k < 41` (`109` for `auth[0..3][0]`, `108` for `auth[3][8]` = slot `40`,
    `121` elsewhere). -/
def merkleRawBits (k : Nat) : Nat :=
  match merkleCarryLayer k with
  | some l => htCarryRawBits l
  | none => if k = HMSG_CARRY_SLOT then HMSG_CARRY_RAW_BITS else MERKLE_WIRE_LO

/-- Bit offset in signature of Merkle slot `k ≤ 41`. -/
def merkleBitOff (k : Nat) : Nat :=
  BIT_MERKLE_LO + ((List.range k).map merkleRawBits).sum

theorem wire_bits : BIT_RAW + 121 * N_WIRE_SLOT + R_BITS + 122 * N_WIRE_CHAIN +
    (36 * 121 + 4 * 109 + 108) = BIT_PAD ∧ BIT_PAD + PAD_BITS = 8 * S_BYTES := by decide

theorem wire_bits_ext : BIT_RAW + STEP1_WIRE_LO * STEP1_SLOTS + R_BITS + CHAIN_WIRE_LO * CHAIN_SLOTS +
    ((List.range MERKLE_SLOTS).map merkleRawBits).sum = BIT_PAD ∧ BIT_PAD + PAD_BITS = 8 * S_BYTES ∧
    BIT_STEP1 + STEP1_WIRE_LO * STEP1_SLOTS = BIT_R ∧ BIT_R + R_BITS = BIT_CHAIN_LO ∧
    BIT_CHAIN_LO + CHAIN_WIRE_LO * CHAIN_SLOTS = BIT_MERKLE_LO ∧
    merkleBitOff MERKLE_SLOTS = BIT_PAD ∧
    32 * (SMALL_LIMBS - 1) + SMALL_TOP_LIMB_BITS = SMALL_BITS := by decide

def bgsLayerSigBase (s : Nat) : Nat := (BGS_R - 1 - s) * (BGS_L + 1)
def BGS_OTREE_SIG_BASE : Nat := 54

def htSigBase : Nat → Nat
  | 0 => 58
  | 1 => 87
  | 2 => 116
  | 3 => 148
  | _ => 179

def htOthBase : Nat → Nat
  | 0 => 45
  | 1 => 64
  | 2 => 83
  | 3 => 104
  | _ => 125

def htAuthBase : Nat → Nat
  | 0 => 4
  | 1 => 13
  | 2 => 22
  | 3 => 32
  | _ => 41

theorem htOthBase_step (l : Nat) (hl : l < D_LAYERS) : htOthBase l + (htL l - 1) = htOthBase (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem htAuthBase_step (l : Nat) (hl : l < D_LAYERS) : htAuthBase l + htHeight l = htAuthBase (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

def TAG_CIRCUIT : Nat := 0
def TAG_PRF     : Nat := 1
def TAG_PRF_MSG : Nat := 2
def TAG_H_MSG   : Nat := 3
def TAG_H_WOTS  : Nat := 4

def KIND_F_HT       : Nat := 0
def KIND_WOTS_LEAF  : Nat := 1
def KIND_H_HT       : Nat := 2
def KIND_BGS_GUARD  : Nat := 3
def KIND_BGS_LEAF   : Nat := 4
def KIND_BGS_NODE   : Nat := 5
def KIND_BGS_MERKLE : Nat := 6

/-- Layer-8 `wireBgsLeaf` restored (`gtRouteB = 0`): all 9 layers use `681` blocks per owner tree. -/
def BGS_OWNER_BLOCKS  : Nat := 681
def BGS_OWNER7_BLOCKS : Nat := 681
def BGS_GRAPH_BLOCKS  : Nat := 708255
def BGS_SIGN_BLOCKS   : Nat := 708254
def BGS_VERIFY_BLOCKS : Nat := 444
def FTS_VERIFY_BLOCKS : Nat := 445
def KEYGEN_BLOCKS     : Nat := 394507
def htTreeCost : Nat → Nat
  | 0 => 664062
  | 1 => 664062
  | 2 => 964606
  | _ => 0
def SIGN_FIXED_BLOCKS : Nat := 3396025
def VERIFY_MAX_BLOCKS : Nat := 2355

theorem keygen_blocks_le : KEYGEN_BLOCKS ≤ BUDGET_KEYGEN := by decide
theorem verify_blocks_le :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_BLOCKS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * PUB_BYTES := by decide
theorem verify_cycles_limit : C_LIMIT ≤ PUB_BYTES * VERIFICATION_CYCLES_PER_BYTE := by decide

abbrev Node := BitVec 129
def CHAIN_RADIX_VAL : Nat := CHAIN_RADIX

def nodeLo (x : Node) : BitVec 128 := x.extractLsb' 0 128
def nodeLo0 (x : Node) : BitVec 64 := x.extractLsb' 0 64
def nodeLo1 (x : Node) : BitVec 64 := x.extractLsb' 64 64
def nodeHi (x : Node) : Bool := x.getLsbD 128
def nodeHiBit (x : Node) : Nat := if nodeHi x then 1 else 0

def mkNode (lo : BitVec 128) (hi : Bool) : Node :=
  BitVec.ofBool hi ++ lo

def mkNodeWords (lo0 lo1 : BitVec 64) (hi : Bool) : Node :=
  BitVec.cast (by decide) (BitVec.ofBool hi ++ (lo1 ++ lo0))

def seedNode (lo : BitVec 128) : Node := mkNode lo false
def ansNode (a : BitVec 256) : Node := a.extractLsb' 0 129

theorem nodeLo_mkNode (lo : BitVec 128) (hi : Bool) : nodeLo (mkNode lo hi) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [nodeLo, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
  simp [hi']

theorem nodeHi_mkNode (lo : BitVec 128) (hi : Bool) : nodeHi (mkNode lo hi) = hi := by
  simp only [nodeHi, mkNode, BitVec.getLsbD_append]
  simp

theorem mkNode_eta (x : Node) : mkNode (nodeLo x) (nodeHi x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [mkNode, nodeLo, nodeHi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    Nat.zero_add]
  by_cases h : i < 128
  · simp [h]
  · have h128 : i = 128 := by omega
    simp [h128]

theorem node_ext {x y : Node} (hlo : nodeLo x = nodeLo y) (hhi : nodeHi x = nodeHi y) : x = y := by
  rw [← mkNode_eta x, ← mkNode_eta y, hlo, hhi]

theorem node_ext_words {x y : Node}
    (h0 : nodeLo0 x = nodeLo0 y) (h1 : nodeLo1 x = nodeLo1 y) (hhi : nodeHi x = nodeHi y) :
    x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  by_cases hlt64 : i < 64
  · have := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
    simpa [nodeLo0, hlt64] using this
  · by_cases hlt128 : i < 128
    · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 64)) h1
      have hsub : 64 + (i - 64) = i := by omega
      simpa [nodeLo1, show i - 64 < 64 by omega, hsub] using this
    · have h128 : i = 128 := by omega
      simpa [nodeHi, h128] using hhi

theorem nodeLo0_mkNodeWords (lo0 lo1 : BitVec 64) (hi : Bool) :
    nodeLo0 (mkNodeWords lo0 lo1 hi) = lo0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [nodeLo0, mkNodeWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, Nat.zero_add]
  simp [hi', show i < 128 by omega]

theorem nodeLo1_mkNodeWords (lo0 lo1 : BitVec 64) (hi : Bool) :
    nodeLo1 (mkNodeWords lo0 lo1 hi) = lo1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [nodeLo1, mkNodeWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append]
  have h1 : 64 + i < 128 := by omega
  have h2 : ¬ (64 + i < 64) := by omega
  have h3 : 64 + i - 64 = i := by omega
  simp [hi', h1, h2, h3]

theorem nodeHi_mkNodeWords (lo0 lo1 : BitVec 64) (hi : Bool) :
    nodeHi (mkNodeWords lo0 lo1 hi) = hi := by
  simp only [nodeHi, mkNodeWords, BitVec.getLsbD_cast, BitVec.getLsbD_append]
  simp

theorem mkNodeWords_eta (x : Node) : mkNodeWords (nodeLo0 x) (nodeLo1 x) (nodeHi x) = x :=
  node_ext_words (nodeLo0_mkNodeWords _ _ _) (nodeLo1_mkNodeWords _ _ _) (nodeHi_mkNodeWords _ _ _)

theorem nodeLo0_ansNode (a : BitVec 256) : nodeLo0 (ansNode a) = a.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [nodeLo0, ansNode, hi']

theorem nodeLo1_ansNode (a : BitVec 256) : nodeLo1 (ansNode a) = a.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [nodeLo1, ansNode, hi']

theorem nodeHi_ansNode (a : BitVec 256) : nodeHi (ansNode a) = (a.extractLsb' 128 64 &&& 1 == 1) := by
  simp only [nodeHi, ansNode, BitVec.getLsbD_extractLsb', show (128 : Nat) < 129 by decide,
    decide_true, Bool.true_and, Nat.zero_add]
  have h1 : (a.extractLsb' 128 64 &&& 1).getLsbD 0 = a.getLsbD 128 := by simp
  have hhi : ∀ j, j < 64 → j ≠ 0 → (a.extractLsb' 128 64 &&& 1).getLsbD j = false := by
    intro j hj hne
    simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hne]
  cases ha : a.getLsbD 128
  · have hzero : a.extractLsb' 128 64 &&& 1 = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      by_cases hne : j = 0
      · subst hne; rw [h1, ha]; simp
      · rw [hhi j hj hne]; simp
    rw [hzero]; rfl
  · have hone : a.extractLsb' 128 64 &&& 1 = 1 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      by_cases hne : j = 0
      · subst hne; rw [h1, ha]; simp
      · rw [hhi j hj hne]; simp [BitVec.getLsbD_one, hne]
    rw [hone]; rfl

irreducible_def node129Of (a : BitVec 256) : Node := a.extractLsb' 0 129
irreducible_def chainNodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 121)
irreducible_def merkleNodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 120).toNat + ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 120)
irreducible_def step1NodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 141) * 2 ^ 121)

theorem node129Of_eq_ansNode (a : BitVec 256) : node129Of a = ansNode a := by
  rw [node129Of_def]; rfl

theorem seedNode_toNat (lo : BitVec 128) : (seedNode lo).toNat = lo.toNat := by
  simp only [seedNode, mkNode, BitVec.ofBool_false]
  rw [BitVec.toNat_append]
  simp

theorem seedNode_eq_setWidth (lo : BitVec 128) : seedNode lo = lo.setWidth 129 := by
  apply BitVec.eq_of_toNat_eq
  rw [seedNode_toNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans lo.isLt (by decide))]

theorem chainNodeOf_toNat (a : BitVec 256) :
    (chainNodeOf a).toNat = (a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 121 := by
  rw [chainNodeOf_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 134 ≤ 133 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 121 ≤ 133 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  calc _ < 2 ^ 121 + 133 * 2 ^ 121 := by omega
    _ ≤ 2 ^ 129 := by norm_num

theorem merkleNodeOf_toNat (a : BitVec 256) :
    (merkleNodeOf a).toNat = (a.extractLsb' 0 120).toNat + ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 120 := by
  rw [merkleNodeOf_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (a.extractLsb' 0 120).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 134 ≤ 133 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 120 ≤ 133 * 2 ^ 120 := Nat.mul_le_mul_right _ h2
  calc _ < 2 ^ 120 + 133 * 2 ^ 120 := by omega
    _ ≤ 2 ^ 129 := by norm_num

def InChain (x : Node) : Prop := x.toNat < CHAIN_RADIX
def InMerkle (x : Node) : Prop := x.toNat < MERKLE_RADIX

theorem inChain_chainNodeOf (a : BitVec 256) : InChain (chainNodeOf a) := by
  unfold InChain CHAIN_RADIX
  rw [chainNodeOf_toNat]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 134 ≤ 133 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 121 ≤ 133 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  omega

theorem inMerkle_merkleNodeOf (a : BitVec 256) : InMerkle (merkleNodeOf a) := by
  unfold InMerkle MERKLE_RADIX
  rw [merkleNodeOf_toNat]
  have h1 := (a.extractLsb' 0 120).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 134 ≤ 133 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 120 ≤ 133 * 2 ^ 120 := Nat.mul_le_mul_right _ h2
  omega

theorem inChain_seedNode (lo : BitVec 128) : InChain (seedNode lo) := by
  unfold InChain CHAIN_RADIX
  rw [seedNode_toNat]
  exact lt_trans lo.isLt (by norm_num)

theorem step1NodeOf_toNat (a : BitVec 256) :
    (step1NodeOf a).toNat = (a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 141) * 2 ^ 121 := by
  rw [step1NodeOf_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 141 ≤ 140 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 141) * 2 ^ 121 ≤ 140 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  calc _ < 2 ^ 121 + 140 * 2 ^ 121 := by omega
    _ ≤ 2 ^ 129 := by norm_num

def InStep1 (x : Node) : Prop := x.toNat < STEP1_RADIX

theorem inStep1_step1NodeOf (a : BitVec 256) : InStep1 (step1NodeOf a) := by
  unfold InStep1 STEP1_RADIX
  rw [step1NodeOf_toNat]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 141 ≤ 140 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 141) * 2 ^ 121 ≤ 140 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  omega

theorem inStep1_of_inChain {x : Node} (h : InChain x) : InStep1 x := by
  unfold InChain CHAIN_RADIX at h; unfold InStep1 STEP1_RADIX; omega

theorem inStep1_seedNode (lo : BitVec 128) : InStep1 (seedNode lo) :=
  inStep1_of_inChain (inChain_seedNode lo)

theorem inStep1_zero : InStep1 (0 : Node) := by unfold InStep1 STEP1_RADIX; simp

abbrev RVal := BitVec 97

def rOfAns (a : BitVec 256) : RVal := a.extractLsb' 0 97
def rAt (r0 : RVal) (i : Nat) : RVal := r0 + BitVec.ofNat 97 i

theorem rAt_toNat (r0 : RVal) (i : Nat) : (rAt r0 i).toNat = (r0.toNat + i) % 2 ^ 97 := by
  unfold rAt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

theorem rAt_inj {r0 : RVal} {i j : Nat} (hi : i < 2 ^ 27) (hj : j < 2 ^ 27) (h : rAt r0 i = rAt r0 j) :
    i = j := by
  have h1 := congrArg BitVec.toNat h
  rw [rAt_toNat, rAt_toNat] at h1
  have := Nat.ModEq.add_left_cancel' r0.toNat h1
  unfold Nat.ModEq at this
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 97), Nat.mod_eq_of_lt (by omega : j < 2 ^ 97)] at this
  exact this

theorem inChain_zero : InChain (0 : Node) := by unfold InChain CHAIN_RADIX; simp
theorem inMerkle_zero : InMerkle (0 : Node) := by unfold InMerkle MERKLE_RADIX; simp

end ShrincsGolfCandidate.Bgs4
