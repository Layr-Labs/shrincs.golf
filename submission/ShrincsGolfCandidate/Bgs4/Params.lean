import ShrincsGolf
import Mathlib.Tactic.IrreducibleDef

/-!
# `S = 2,899 B` (`s180_c8u3_r97_rho9_4_n180`) Parameters and 129-bit Nodes (EXT-6 Stage 1A core)

Source of truth: `wave_e_redteam/runs/s180_c8u3_r97_rho9_4_n180.json` (first entry, `ok: true`).
Port of the Wave D 2,925 B `Params.lean`; the node section is Wave D's with the radices changed.
Pinned to `ext5_rv64_2899/CONTRACT_2899.md` (FROZEN v1): 40-bit `H_msg` gate (`T_GATE = ⌊Tmax41/2⌋`),
zero-leaf padding of the partial top tree, `skip_top` in sign, `WIRE_WALK` (§8) and the base-67 / base-141
split SMALL codec (§7).

Delta vs Wave D 2,925 B:
- hypertree `(h, n, L, w, V)` = `(9,512,20,65,515), (9,512,20,65,515), (10,1024,22,43,395),
  (9,416,22,43,395)` (`inst = 2^36.700`), PR counter ranges `[1298432, 1298432, 1249280, 1249280]`
  (`PR 2^-30`: a path whose HT counter search fails is rejected and `H_msg` retried),
  `H_wots` hit `489 / 2^136` (72-bit `w1'`), merged `H_wots` (forest root and layer `0..2` roots not hashed);
- forest `D180` (`c8_np5352`: caps `[3,4,5,6,7,7,8]`, `E = 16`, `N = 27,567`, `N' = 5,352` UNRANKED via
  the select table), `u = 3` (`O = 8`), `m_cut = 10`, bottom forest leaf = guard top;
- radices `M_c = 134·2^121`, `M_a = 134·2^120`, true-width step-1 `M_1 = 141·2^121`;
- `R` raw 97 bits (`R_i = (R_0 + i) mod 2^97`, `i < 2^27`);
- `S = 2899` (`23,192` bits: SMALL 1,186 + raw 22,005 = 23,191, one zero pad bit).
-/

namespace ShrincsGolfCandidate.Bgs4

open ShrincsGolf

/-! ### Competition objects & layout -/

def S_BYTES : Nat := 2880
/-- Claimed verification-cycle bound: `200` cycles per transmitted byte (`PUB_BYTES`). -/
def C_LIMIT : Nat := 576000

def LAYOUT_SK  : Nat := 0
def LAYOUT_PK  : Nat := 32
def LAYOUT_MSG : Nat := 48
def LAYOUT_SIG : Nat := 80

def bgs4Sizes : Sizes := ⟨S_BYTES⟩

/-- Transmitted signature bytes (`PUB_BYTES = S_BYTES = 2,880`: no separate compaction needed). -/
def PUB_BYTES : Nat := 2880

def pubSizes : Sizes := ⟨PUB_BYTES⟩
def bgs4Layout : Layout :=
  { message := LAYOUT_MSG, secretKey := LAYOUT_SK, publicKey := LAYOUT_PK, signature := LAYOUT_SIG }

/-! ### Hypertree & WOTS+C parameters (`d = 4, H = 37`) -/

def D_LAYERS : Nat := 4
def H_TOTAL  : Nat := 37

/-- Height of hypertree layer `l` (bottom-to-top: `[9, 9, 10, 9]`). -/
def htHeight : Nat → Nat
  | 0 => 9
  | 1 => 9
  | 2 => 10
  | _ => 9

/-- Cumulative bit offset of layer `l` inside the 37-bit leaf position `pos`. -/
def htBitOffset : Nat → Nat
  | 0 => 0
  | 1 => 9
  | 2 => 18
  | 3 => 28
  | _ => 37

/-- Remaining tree-index bits above layer `l` inside the 37-bit position (`[28, 19, 9, 0]`). -/
def htTreeBits : Nat → Nat
  | 0 => 28
  | 1 => 19
  | 2 => 9
  | _ => 0

/-- Tree index at layer `l` for a 37-bit global position `pos`. -/
def htTree (l : Nat) (pos : Nat) : Nat := pos / 2 ^ (htBitOffset l + htHeight l)

/-- Leaf index within layer `l`'s tree for a 37-bit global position `pos`. -/
def htLeaf (l : Nat) (pos : Nat) : Nat := (pos / 2 ^ htBitOffset l) % 2 ^ htHeight l

/-- Present leaves of every layer-`l` tree (`[512, 512, 1024, 416]`); leaf `i ≥ htN l` is the zero
    node (zero-leaf padding, all `2^h - 1` internal nodes hashed). -/
def htN : Nat → Nat
  | 0 => 512
  | 1 => 512
  | 2 => 1024
  | _ => 416

/-- `inst = Π htN l = 512 · 512 · 1024 · 416` (accepted `H_msg` positions). -/
def HT_INST : Nat := 111669149696

theorem htInst_eq : HT_INST = htN 0 * htN 1 * htN 2 * htN 3 := by decide

/-- `decodeHMsg` accepts a position only if every layer's leaf is present (only layer 3 is partial). -/
def posInRange (pos : Nat) : Bool := (List.range 4).all fun l => decide (htLeaf l pos < htN l)

/-- Layers whose tree root is NOT hashed (its two children go into the next layer's merged `H_wots`). -/
def htMerged (l : Nat) : Bool := decide (l < 3)

/-- Per-layer WOTS+C chain count `L`. -/
def htL : Nat → Nat
  | 0 => 20
  | 1 => 20
  | 2 => 22
  | _ => 22

/-- Per-layer WOTS+C radix `w`. -/
def htW : Nat → Nat
  | 0 => 64
  | 1 => 64
  | 2 => 43
  | _ => 43

/-- Per-layer WOTS+C digit sum `V`. -/
def htV : Nat → Nat
  | 0 => 538
  | 1 => 538
  | 2 => 408
  | _ => 408

/-- Number of base-`w` digits unpacked from the first 64-bit word (`⌈L/2⌉`: `10, 10, 11, 11`). -/
def htL0 (l : Nat) : Nat := (htL l + 1) / 2

/-- Number of base-`w` digits unpacked from the second (72-bit) word (`⌊L/2⌋`: `10, 10, 11, 11`). -/
def htL1 (l : Nat) : Nat := htL l / 2

/-- `W0 = w^L0` (first-word digit-box size). -/
def htW0 (l : Nat) : Nat := htW l ^ htL0 l

/-- `W1 = w^L1` (second-word digit-box size). -/
def htW1 (l : Nat) : Nat := htW l ^ htL1 l

/-- `H_wots` hit multiplicity `k = 489` and extra second-word bits `e = 8` (`489 / 2^136`):
    second word `w1' : BitVec 72` (`ans[64, 136)`), accept `w1' < 489 · W1`. -/
def WOTS_HIT_K : Nat := 489
def WOTS_HIT_E : Nat := 8

/-- Per-layer WOTS leaf compression blocks `[6, 6, 6, 6]` (`2 + 2·L` words: `42, 42, 46, 46`). -/
def htWotsLeafBlocks : Nat → Nat
  | 0 => 6
  | 1 => 6
  | 2 => 6
  | _ => 6

theorem one_le_htWotsLeafBlocks (l : Nat) : 1 ≤ htWotsLeafBlocks l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htWotsLeafBlocks]

theorem htWotsLeafBlocks_words (l : Nat) : 2 + 2 * htL l ≤ 8 * htWotsLeafBlocks l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htWotsLeafBlocks, htL]

/-- PR counter radix of hypertree layer `l` (`ctr_ht l ∈ [0, 1081344)`): a counter search exhausting
    its range rejects the path (`PR 2^-30`). -/
def htRadix : Nat → Nat
  | 0 => 1081344
  | 1 => 1081344
  | 2 => 1081344
  | _ => 1081344

/-- Search counter cap of hypertree layer `l` (= its radix). -/
def htMaxCtr (l : Nat) : Nat := htRadix l

theorem htMaxCtr_le (l : Nat) : htMaxCtr l ≤ 2 ^ 23 := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp only [htMaxCtr, htRadix]; decide

theorem htMaxCtr_pos (l : Nat) : 0 < htMaxCtr l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp only [htMaxCtr, htRadix]; decide

/-- Counter candidates the verifier tries per hypertree layer. -/
def HT_CANDS : Nat := 3

/-- Transmitted radix of the hypertree counters (`0x58000 = 360,448`, the same for every layer `l`).
    The signer sends its counter modulo this radix; the verifier tries `c + k * htWireRadix l` for
    `k < HT_CANDS` in order and takes the first whose `H_wots` answer decodes. -/
def htWireRadix (_l : Nat) : Nat := 360448

theorem htWireRadix_eq (l : Nat) : htWireRadix l = 360448 := rfl

theorem htWireRadix_pos (l : Nat) : 0 < htWireRadix l := by
  rw [htWireRadix_eq]; decide

theorem htWireRadix_le (l : Nat) : htWireRadix l ≤ htMaxCtr l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp only [htWireRadix, htMaxCtr, htRadix]; decide

theorem htMaxCtr_le_cands (l : Nat) : htMaxCtr l ≤ HT_CANDS * htWireRadix l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp only [htWireRadix, htMaxCtr, htRadix, HT_CANDS]; decide

/-- Every candidate counter fits the 24-bit counter field of the `H_wots` header. -/
theorem htCand_lt (l : Nat) {c k : Nat} (hc : c < htWireRadix l) (hk : k < HT_CANDS) :
    c + k * htWireRadix l < 2 ^ 23 := by
  have hr : htWireRadix l = 360448 := rfl
  have hk' : k * htWireRadix l ≤ 2 * htWireRadix l := Nat.mul_le_mul_right _ (by unfold HT_CANDS at hk; omega)
  omega

/-- Path rejection exponent: a path fails with probability `≤ 4 · 2^-30` (`PR 2^-30`). -/
def PR_BITS : Nat := 30

/-! ### BGS-CC few-time signature parameters (`K = 1, L = 5, r = 9, b = 0, u = 4, F = 4`) -/

def BGS_K      : Nat := 1
def BGS_L      : Nat := 5
def BGS_T      : Nat := 32       -- 2 ^ BGS_L
def BGS_R      : Nat := 9
def BGS_B      : Nat := 0
def BGS_U      : Nat := 4
def BGS_O      : Nat := 16       -- 2 ^ BGS_U (layer-0 owner trees)
def BGS_F      : Nat := 4        -- De Bruijn fan-in multiplier (`O_{s+1} = F * T = 128`)
def BGS_OWNERS_NEXT : Nat := 128 -- BGS_F * BGS_T (owners at layers `1..8`)
def BGS_E      : Nat := 12
/-- Full codebook size `#{e ≤ caps, Σ e = 12}` (lexicographic `bgsUnrank` domain). -/
def BGS_N      : Nat := 3962
/-- Unranked kept codebook size (`pcwUnrank : Fin 1120 → BgsDigits`). -/
def BGS_NP     : Nat := 1120
def BGS_NP5    : Nat := 1762341683200000             -- 1120 ^ 5
def BGS_N5     : Nat := BGS_NP5
def BGS_Q5     : Nat := 10467                        -- ⌊2^64 / 1120^5⌋
def BGS_LIM5   : Nat := 18446430398054400000         -- BGS_Q5 * BGS_N5
def BGS_NP4    : Nat := 1573519360000                -- 1120 ^ 4
def BGS_N4     : Nat := BGS_NP4
def BGS_Q4     : Nat := 11723239                     -- ⌊2^64 / 1120^4⌋
def BGS_Q64    : Nat := BGS_Q4
def BGS_LIM4   : Nat := 18446743528407040000         -- BGS_Q4 * BGS_N4
/-- 42-bit gate `gate42 = gate_lo27 + 2^27 * gate_hi15` (`w0[0,27)`, `w1[49,64)`); accept iff
    `gate42 < T_GATE` (unsigned, `0x33e1000 = 54,398,976 < 2^27`), together with
    `W2 < BGS_LIM5`, `W3 < BGS_LIM4` and `posInRange (w0 >> 27)`. -/
def GATE_BITS  : Nat := 42
def T_GATE     : Nat := 54398976
/-- Number of BGS-CC codewords kept by the mask (all reachable by unranking). -/
def BGS_NK     : Nat := BGS_NP
def BGS_GATE_B : Nat := GATE_BITS
def BGS_GATE_T : Nat := T_GATE

/-- Forest trial cap `2^25` (`R_i = (R_0 + i) mod 2^97`, `i < 2^25`). -/
def FTS_CTR_BITS : Nat := 25
def CTR_FTS_BITS : Nat := FTS_CTR_BITS
def M_FTS        : Nat := 2 ^ FTS_CTR_BITS   -- 33,554,432

/-- Layer whose signer skips the target's tails, WOTS leaf and ancestors (`skip_top`). -/
def SKIP_TOP_LAYER : Nat := 3

/-- Raw randomizer width (`rmode = r97`). -/
def R_BITS : Nat := 97

/-- Guard chain length cap `c_d` at depth `d ∈ 0..5`: `[4, 5, 6, 6, 5, 9]`. -/
def bgsCap : Nat → Nat
  | 0 => 4
  | 1 => 5
  | 2 => 6
  | 3 => 6
  | 4 => 5
  | _ => 9

/-- Number of owner trees at BGS layer `s`: `BGS_O = 16` at layer `0`, `BGS_OWNERS_NEXT = 128` at layers `1..8`. -/
def bgsLayerOwners (s : Nat) : Nat := if s = 0 then BGS_O else BGS_OWNERS_NEXT

/-- Total number of BGS signature nodes: `r * (L + 1) + u + b = 9 * 6 + 4 + 0 = 58`. -/
def FTS_NODES : Nat := 58
def BGS_NODES : Nat := FTS_NODES

/-! ### Split signature layout (`S = 2880` B = `23,040` bits) -/

/-- Logical node count (`58` BGS + `121` HT = `179`). -/
def TOTAL_NODES : Nat := 179

/-- FRAC radices (node values): chain-type `134·2^121`, Merkle-type `134·2^120`, step-1 `141·2^121`. -/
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
def T_FTS         : Nat := 2 ^ 25
def CHAIN_RADIX  : Nat := 134 * 2 ^ 121
def MERKLE_RADIX : Nat := 134 * 2 ^ 120
def STEP1_RADIX  : Nat := 141 * 2 ^ 121

theorem chainRadix_eq_mChain : CHAIN_RADIX = M_CHAIN := by decide

/-- Wire split (`CONTRACT_2899.md` §7, all factors of two raw): chain `67·2^122`, Merkle `67·2^121`,
    slot `141·2^121`. -/
def WIRE_HI       : Nat := 67
def CHAIN_WIRE_LO  : Nat := 122
def MERKLE_WIRE_LO : Nat := 121
def STEP1_WIRE_LO  : Nat := 121

theorem wire_split : CHAIN_RADIX = WIRE_HI * 2 ^ CHAIN_WIRE_LO ∧
    MERKLE_RADIX = WIRE_HI * 2 ^ MERKLE_WIRE_LO ∧ STEP1_RADIX = STEP1_HI * 2 ^ STEP1_WIRE_LO := by decide

/-- Slot counts: `13` step-1 slots (`9` BGS leaf guards, `4` HT step-1 chains, radix `141·2^121`),
    `125` chain-type (`45` BGS edge guards, `80` HT non-step-1 chains), `41` Merkle-type
    (`4` BGS forest auth, `37` HT auth). -/
def STEP1_SLOTS  : Nat := 13
def CHAIN_SLOTS  : Nat := 125
def MERKLE_SLOTS : Nat := 41

/-- Bit offsets: `SMALL` `[0, 1174)` (`4` counters + `13` base-141 slot + `166`
    base-67 chain/Merkle hi digits), slot `lo121` `[1174, 2747)`, `R` `[2747, 2844)`, chain `lo122`
    `[2844, 18094)`, Merkle `lo121` `[18094, 23039)` (the last Merkle slot `40` = `auth[3][8]` sends `node >> 16` as a
    `105`-bit `lo` under its `SMALL` digit: its low `16` bits ride in the `H_msg` gate, see `GC_SLOT`), zero pad bit `23039`. -/
def SMALL_BITS     : Nat := 1174
def BIT_STEP1      : Nat := 1174
def BIT_R          : Nat := 2747
def BIT_CHAIN_LO   : Nat := 2844
def BIT_MERKLE_LO  : Nat := 18094
def BIT_PAD        : Nat := 23039

def SMALL_DIGITS : Nat := 183
def SMALL_LIMBS  : Nat := 37
def SMALL_TOP_LIMB_BITS : Nat := 22
def BIT_RAW     : Nat := SMALL_BITS
def PAD_BITS    : Nat := 1
/-- Wire nodes: `13` slots, `R`, `125` chain-type, `41` Merkle-type. -/
def N_WIRE_NODES : Nat := 180
def N_WIRE_SLOT   : Nat := 13
def N_WIRE_CHAIN  : Nat := 125
def N_WIRE_MERKLE : Nat := 41

/-- Gate carry: Merkle slot `40` = `auth[3][8]` (the level-`8` sibling of the top tree, the last Merkle slot) sends
    `node >> 16` (`< 67 · 2^105`: a `MERKLE_GC_LO = 105`-bit `lo` under its `SMALL` digit, which equals `node >> 121`);
    its low `GC_BITS = 16` bits are the `H_msg` gate bits `gate40 >> 26`. -/
def GC_SLOT : Nat := 40
def GC_BITS : Nat := 16
def GC_LEVEL : Nat := 8
def MERKLE_GC_LO : Nat := 105

theorem gc_slot_last : GC_SLOT + 1 = MERKLE_SLOTS ∧ MERKLE_GC_LO + GC_BITS = MERKLE_WIRE_LO := by decide

/-- Wire bit budget check. -/
theorem wire_bits : BIT_RAW + 121 * N_WIRE_SLOT + R_BITS + 122 * N_WIRE_CHAIN +
    (121 * (N_WIRE_MERKLE - 1) + MERKLE_GC_LO) = BIT_PAD ∧ BIT_PAD + PAD_BITS = 8 * S_BYTES := by decide

theorem wire_bits_ext : BIT_RAW + STEP1_WIRE_LO * STEP1_SLOTS + R_BITS + CHAIN_WIRE_LO * CHAIN_SLOTS +
    (MERKLE_WIRE_LO * (MERKLE_SLOTS - 1) + MERKLE_GC_LO) = BIT_PAD ∧ BIT_PAD + PAD_BITS = 8 * S_BYTES ∧
    BIT_STEP1 + STEP1_WIRE_LO * STEP1_SLOTS = BIT_R ∧ BIT_R + R_BITS = BIT_CHAIN_LO ∧
    BIT_CHAIN_LO + CHAIN_WIRE_LO * CHAIN_SLOTS = BIT_MERKLE_LO ∧
    32 * (SMALL_LIMBS - 1) + SMALL_TOP_LIMB_BITS = SMALL_BITS := by decide

/-- Starting node index for BGS layer `s` in the logical `58`-node BGS array (`s = 8` first). -/
def bgsLayerSigBase (s : Nat) : Nat := (BGS_R - 1 - s) * (BGS_L + 1)

/-- Starting node index for the `u = 4` layer-0 O-tree auth nodes (`9 * 6 = 54`). -/
def BGS_OTREE_SIG_BASE : Nat := 54

/-- Starting node index in the logical 179-node signature array for HT layer `l`
(`58 + Σ_{i<l} (htL i + htHeight i)`). -/
def htSigBase : Nat → Nat
  | 0 => 58
  | 1 => 87
  | 2 => 116
  | 3 => 148
  | _ => 179

/-- Base index of HT layer `l`'s `htL l - 1` non-step-1 chains in the `125` chain-type slots
    (`45 + Σ_{i<l} (htL i - 1)` = `45, 64, 83, 104`, end `125`). -/
def htOthBase : Nat → Nat
  | 0 => 45
  | 1 => 64
  | 2 => 83
  | 3 => 104
  | _ => 125

/-- Base index of HT layer `l`'s `htHeight l` auth nodes in the `41` Merkle-type slots
    (`4 + Σ_{i<l} htHeight i` = `4, 13, 22, 32`, end `41`). -/
def htAuthBase : Nat → Nat
  | 0 => 4
  | 1 => 13
  | 2 => 22
  | 3 => 32
  | _ => 41

theorem htOthBase_step (l : Nat) (hl : l < D_LAYERS) : htOthBase l + (htL l - 1) = htOthBase (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem gc_slot_eq : GC_SLOT = htAuthBase 3 + GC_LEVEL := by decide

theorem htAuthBase_step (l : Nat) (hl : l < D_LAYERS) : htAuthBase l + htHeight l = htAuthBase (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

/-! ### Wire tags and circuit sub-kinds -/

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

/-! ### Compression counts & keygen/verify bounds -/

/-- One owner tree: `16` PRF + `32·9` leaf-guard steps + `32` leaf nodes + `332` edge guards + `31` nodes. -/
def BGS_OWNER_BLOCKS  : Nat := 699
/-- Bottom-layer (`s = 8`) owner tree also hashes `wireBgsLeaf` (`rNext = none`): identical `699` blocks. -/
def BGS_OWNER7_BLOCKS : Nat := 699
/-- Full (unmerged) BGS graph `(16 + 8·128)·699 + 15`. -/
def BGS_GRAPH_BLOCKS  : Nat := 726975
/-- Sign-side forest: `1040` owner trees + `14` layer-0 Merkle nodes (root merged): `1040·699 + 14`. -/
def BGS_SIGN_BLOCKS   : Nat := 726974
/-- `r·(E + Σ edge caps + 1 + L) + (u - 1) = 9·44 + 3 = 399` (all layers hash `wireBgsLeaf`, merged root). -/
def BGS_VERIFY_BLOCKS : Nat := 399
def FTS_VERIFY_BLOCKS : Nat := 400   -- 1 (H_msg) + BGS_VERIFY_BLOCKS

/-- Top tree: `416 · 941` leaves + all `511` internal nodes (unpadded count; padded is `KEYGEN_PAD_BLOCKS = 392639`). -/
def KEYGEN_BLOCKS     : Nat := 391967
/-- `1` (`PRF_msg`) + `726,974` (BGS graph) + `2,664,466` (HT trees `653822 + 653822 + 964606 + 392216`). -/
def SIGN_FIXED_BLOCKS : Nat := 3391441
/-- `400 + (555 + 555 + 426 + 426)`: each layer may hash three counter candidates;
    cap `⌊4121·2880/5024⌋ = 2362`. -/
def VERIFY_MAX_BLOCKS : Nat := 2362

theorem keygen_blocks_le : KEYGEN_BLOCKS ≤ BUDGET_KEYGEN := by decide
theorem verify_blocks_le :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_BLOCKS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * PUB_BYTES := by decide
theorem verify_cycles_limit : C_LIMIT ≤ PUB_BYTES * VERIFICATION_CYCLES_PER_BYTE := by decide

/-! ### 129-bit internal nodes -/

abbrev Node := BitVec 129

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

/-! ### 2,899 B hash → node reductions (Wave D §2 with radix `134`, plus true-width step-1 `141`) -/

/-! The three reductions are `irreducible_def`s: the kernel never unfolds them while checking the
large functional-correctness proofs (unfolding exposes `Nat.mod` on symbolic `2^129`-sized terms and
recurses deeply); their values are available through `*_def`. -/

/-- Raw 129-bit node (`ans[0..128]`, WOTS step-1 / BGS leaf guard). -/
irreducible_def node129Of (a : BitVec 256) : Node := a.extractLsb' 0 129

/-- Chain-type FRAC node (`M_c = 134·2^121`): `lo = ans[0..120]`, `hi = ans[128..191] % 134`. -/
irreducible_def chainNodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 121)

/-- Merkle-type FRAC node (`M_a = 134·2^120`): `lo = ans[0..119]`, `hi = ans[128..191] % 134`. -/
irreducible_def merkleNodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 120).toNat + ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 120)

theorem node129Of_eq_ansNode (a : BitVec 256) : node129Of a = ansNode a := by
  rw [node129Of_def]; rfl

theorem seedNode_toNat (lo : BitVec 128) : (seedNode lo).toNat = lo.toNat := by
  simp only [seedNode, mkNode, BitVec.ofBool_false]
  rw [BitVec.toNat_append]
  simp

/-- `seedNode s = s.zeroExtend 129` (the contract's definition). -/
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

/-- Chain-type range `x < 134·2^121`. -/
def InChain (x : Node) : Prop := x.toNat < CHAIN_RADIX
/-- Merkle-type range `x < 134·2^120`. -/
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

/-- True-width step-1 node (`M_1 = 141·2^121`): `lo = ans[0..120]`, `hi = ans[128..191] % 141`. Used by the
    WOTS chain step `start = 0` and the BGS leaf-guard step `st = 0` (every layer), `CONTRACT_2899.md` §2. -/
irreducible_def step1NodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 141) * 2 ^ 121)

theorem step1NodeOf_toNat (a : BitVec 256) :
    (step1NodeOf a).toNat = (a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 141) * 2 ^ 121 := by
  rw [step1NodeOf_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 141 ≤ 140 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 141) * 2 ^ 121 ≤ 140 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  calc _ < 2 ^ 121 + 140 * 2 ^ 121 := by omega
    _ ≤ 2 ^ 129 := by norm_num

/-- Step-1 range `x < 141·2^121`. -/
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

/-- Raw 97-bit randomizer (`rmode = r97`). -/
abbrev RVal := BitVec 97

/-- `R_0 = ans[0, 97)` of the `PRF_msg` answer. -/
def rOfAns (a : BitVec 256) : RVal := a.extractLsb' 0 97

/-- Counter-mode randomizer `R_i = (R_0 + i) mod 2^97`. -/
def rAt (r0 : RVal) (i : Nat) : RVal := r0 + BitVec.ofNat 97 i

theorem rAt_toNat (r0 : RVal) (i : Nat) : (rAt r0 i).toNat = (r0.toNat + i) % 2 ^ 97 := by
  unfold rAt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

/-- Distinct trial indices below `2^27` give distinct `R_i` (`2^27 < 2^97`). -/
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
