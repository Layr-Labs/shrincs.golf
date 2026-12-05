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
- hypertree `(h, n, L, w, V)` = `(9,512,20,65,524), (9,512,20,65,524), (10,1024,22,43,402),
  (9,416,22,43,402)` (`inst = 2^36.700`), PR counter ranges `[1114882, 1114882, 1101883, 1101883]`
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

def S_BYTES : Nat := 2890
/-- Claimed verification-cycle bound: `200` cycles per transmitted byte (`PUB_BYTES`). -/
def C_LIMIT : Nat := 577800

def LAYOUT_SK  : Nat := 0
def LAYOUT_PK  : Nat := 32
def LAYOUT_MSG : Nat := 48
def LAYOUT_SIG : Nat := 80

def bgs4Sizes : Sizes := ⟨S_BYTES⟩

/-- Transmitted signature bytes. The wire `Bytes S_BYTES` above is the format the programs work on
    internally; when its `SMALL` value is below `2^1176` byte `147` is zero, and the transmitted signature
    stores the last wire byte there (`PublicWire`). -/
def PUB_BYTES : Nat := 2889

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
  | 0 => 65
  | 1 => 65
  | 2 => 43
  | _ => 43

/-- Per-layer WOTS+C digit sum `V`. -/
def htV : Nat → Nat
  | 0 => 524
  | 1 => 524
  | 2 => 402
  | _ => 402

/-- Number of base-`w` digits unpacked from the first 64-bit word (`10` on every layer; last digit `d_{L-1} = V - sum`). -/
def htL0 (_l : Nat) : Nat := 10

/-- Number of base-`w` digits unpacked from the second (72-bit) word (`9, 9, 11, 11`; `L0 + L1 = L - 1`). -/
def htL1 : Nat → Nat
  | 0 => 9
  | 1 => 9
  | 2 => 11
  | _ => 11

/-- `W0 = w^L0` (first-word digit-box size). -/
def htW0 (l : Nat) : Nat := htW l ^ htL0 l

/-- `W1 = w^L1` (second-word digit-box size). -/
def htW1 (l : Nat) : Nat := htW l ^ htL1 l

/-- `H_wots` hit multiplicity `k = 489` and extra second-word bits `e = 8` (`489 / 2^136`):
    direct rank accepts `A = ans[0, 136) < T · 489 · N_HTX`. -/
def WOTS_HIT_K : Nat := 489
def WOTS_HIT_E : Nat := 8

/-- Direct-rank digest carry radix `T = ⌊2^136 / (489 · N_HTX l)⌋ = [53614, 53614, 52989, 52989]`
    (`T0`; the factor `T1 = 1` keeps the two-factor plumbing), total `T = T0 · T1`. -/
def htCarryT0 : Nat → Nat
  | 0 => 53614
  | 1 => 53614
  | 2 => 52989
  | _ => 52989

def htCarryT1 : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | _ => 1

def htCarryT (l : Nat) : Nat := htCarryT0 l * htCarryT1 l

/-- Raw bit width of carried `auth[l][0]` (`[109, 109, 108, 108]`). -/
def htCarryRawBits : Nat → Nat
  | 0 => 109
  | 1 => 109
  | 2 => 108
  | _ => 108

/-- `SMALL` quotient radix `sq` of carried `auth[l][0]` (`[6, 6, 11, 11]`). -/
def htCarrySqRadix : Nat → Nat
  | 0 => 6
  | 1 => 6
  | 2 => 11
  | _ => 11

/-- Maximum canonical quotient `q = carry + T_l · sq` for `auth[l][0] < 66 · 2^121` (`[270336, 270336, 540672, 540672]`). -/
def htCarryMaxQ : Nat → Nat
  | 0 => 270336
  | 1 => 270336
  | 2 => 540672
  | _ => 540672

theorem htCarryT0_pos (l : Nat) : 0 < htCarryT0 l := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarryT0]

theorem htCarryT1_pos (l : Nat) : 0 < htCarryT1 l := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarryT1]

theorem htCarryT_pos (l : Nat) : 0 < htCarryT l :=
  Nat.mul_pos (htCarryT0_pos l) (htCarryT1_pos l)

theorem htCarrySqRadix_pos (l : Nat) : 0 < htCarrySqRadix l := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarrySqRadix]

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

/-- PR counter radix of hypertree layer `l` (`ctr_ht l ∈ [0, ⌊30·ln2/p_l⌋ + 1)`, mixed-radix packed in
    `SMALL`): a counter search exhausting its range rejects the path (`PR 2^-30`). -/
def htRadix : Nat → Nat
  | 0 => 1114882
  | 1 => 1114882
  | 2 => 1101883
  | _ => 1101883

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

/-- Path rejection exponent: a path fails with probability `≤ 4 · 2^-30` (`PR 2^-30`). -/
def PR_BITS : Nat := 30

/-! ### BGS-CC few-time signature parameters (`K = 1, L = 6, r = 8, b = 0, u = 3`, `D180`) -/

def BGS_K      : Nat := 1
def BGS_L      : Nat := 6
def BGS_T      : Nat := 64       -- 2 ^ BGS_L
def BGS_R      : Nat := 8
def BGS_B      : Nat := 0
def BGS_U      : Nat := 3
def BGS_O      : Nat := 8        -- 2 ^ BGS_U (layer-0 owner trees; `≠ BGS_T`)
def BGS_E      : Nat := 16
/-- Full codebook size `#{e ≤ caps, Σ e = 16}` (lexicographic `bgsUnrank` domain). -/
def BGS_N      : Nat := 27567
/-- Unranked kept codebook size (`D180` mask, `pcwUnrank : Fin 5352 → BgsDigits`). -/
def BGS_NP     : Nat := 5352
def BGS_NP4    : Nat := 820473236361216  -- 5352 ^ 4
def BGS_N4     : Nat := BGS_NP4
def BGS_Q4     : Nat := 22483                        -- ⌊2^64 / 5352^4⌋
def BGS_Q64    : Nat := BGS_Q4
def BGS_LIM4   : Nat := 18446699773109219328         -- BGS_Q4 * BGS_N4 = 0xffffd7b576743000
/-- 40-bit gate `gate40 = gate_lo27 + 2^27 * gate_hi13` (`w0[0,27)`, `w1[51,64)`); accept iff
    `gate40 < T_GATE` (unsigned), together with `W2, W3 < LIM4` and `posInRange (w0 >> 27)`.
    `T_GATE = ⌊Tmax41 / 2⌋` with `Tmax41 = 30,883,669` (`wel_mf.py`, Q_MAX = 100). -/
def GATE_BITS  : Nat := 40
def T_GATE     : Nat := 12517376
/-- Number of BGS-CC codewords kept by the `D180` mask (all of them reachable by unranking). -/
def BGS_NK     : Nat := BGS_NP
def BGS_GATE_B : Nat := GATE_BITS
def BGS_GATE_T : Nat := T_GATE

/-- Forest trial cap `2^25` (`R_i = (R_0 + i) mod 2^97`, `i < 2^25`; SIGN-CAP, was `2^27`). -/
def FTS_CTR_BITS : Nat := 25
def CTR_FTS_BITS : Nat := FTS_CTR_BITS
def M_FTS        : Nat := 38633472   -- 0x24D8000 (completeness at T_GATE 0xBF0000)

/-- Layer whose signer skips the target's tails, WOTS leaf and ancestors (`skip_top`, §5.4). -/
def SKIP_TOP_LAYER : Nat := 3

/-- Raw randomizer width (`rmode = r97`). -/
def R_BITS : Nat := 94

/-- Guard chain length cap `c_d` at depth `d ∈ 0..6`: `[3, 4, 5, 6, 7, 7, 8]`. -/
def bgsCap : Nat → Nat
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 7
  | _ => 8

/-- Number of owner trees at BGS layer `s`: `BGS_O = 8` at layer `0` (opened by `uIdx`),
    `BGS_T = 64` at layers `1..7` (opened by `leaves (s - 1)`). -/
def bgsLayerOwners (s : Nat) : Nat := if s = 0 then BGS_O else BGS_T

/-- Bottom forest leaf = guard top: on BGS layer `BGS_R - 1` the leaf node is the leaf guard's top (a
    `chainNodeOf` output, since only `st = 0` is a step-1 reduction); no `wireBgsLeaf` there. -/
def BGS_LEAF_GUARD_TOP_LAYER : Nat := BGS_R - 1

/-- Total number of BGS signature nodes: `r * (L + 1) + u + b = 8 * 7 + 3 + 0 = 59`. -/
def FTS_NODES : Nat := 59
def BGS_NODES : Nat := FTS_NODES

/-! ### Split signature layout (`S = 2899` B = `23,192` bits) -/

/-- Logical node count (`59` BGS + `121` HT). -/
def TOTAL_NODES : Nat := 180

/-- FRAC radices (node values): chain-type `134·2^121`, Merkle-type `134·2^120`, step-1 `141·2^121`. -/
def FRAC_C        : Nat := 132
def FRAC_1        : Nat := 137
def FRAC_D        : Nat := FRAC_C
def FRAC_HI       : Nat := 132
def STEP1_HI      : Nat := 137
def CHAIN_LO_BITS  : Nat := 121
def MERKLE_LO_BITS : Nat := 120
def STEP1_LO_BITS  : Nat := 121
def M_CHAIN       : Nat := FRAC_C * 2 ^ CHAIN_LO_BITS
def M_MERKLE      : Nat := FRAC_C * 2 ^ MERKLE_LO_BITS
def M_SLOT        : Nat := FRAC_1 * 2 ^ CHAIN_LO_BITS
def T_FTS         : Nat := 2 ^ 25
def CHAIN_RADIX  : Nat := 132 * 2 ^ 121
def MERKLE_RADIX : Nat := 132 * 2 ^ 120
def STEP1_RADIX  : Nat := 137 * 2 ^ 121

theorem chainRadix_eq_mChain : CHAIN_RADIX = M_CHAIN := by decide

/-- Wire split (`CONTRACT_2899.md` §7, all factors of two raw): chain `67·2^122`, Merkle `67·2^121`,
    slot `141·2^121`. -/
def WIRE_HI       : Nat := 66
def CHAIN_WIRE_LO  : Nat := 122
def MERKLE_WIRE_LO : Nat := 121
def STEP1_WIRE_LO  : Nat := 121

theorem wire_split : CHAIN_RADIX = WIRE_HI * 2 ^ CHAIN_WIRE_LO ∧
    MERKLE_RADIX = WIRE_HI * 2 ^ MERKLE_WIRE_LO ∧ STEP1_RADIX = STEP1_HI * 2 ^ STEP1_WIRE_LO := by decide

/-- Slot counts: `12` step-1 slots (`8` BGS leaf guards, `4` HT step-1 chains, radix `141·2^121`),
    `128` chain-type (`48` BGS edge guards, `80` HT non-step-1 chains), `40` Merkle-type
    (`3` BGS forest auth, `37` HT auth). -/
def STEP1_SLOTS  : Nat := 12
def CHAIN_SLOTS  : Nat := 128
def MERKLE_SLOTS : Nat := 40

theorem htCarryMaxQ_mul (l : Nat) : htCarryMaxQ l * 2 ^ htCarryRawBits l = MERKLE_RADIX := by
  match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarryMaxQ, htCarryRawBits, MERKLE_RADIX]

theorem htCarryMaxQ_le_prod (l : Nat) : htCarryMaxQ l ≤ htCarryT l * htCarrySqRadix l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htCarryMaxQ, htCarryT, htCarryT0, htCarryT1, htCarrySqRadix]

/-- Bit offsets (`S = 2,890 B = 23,120` bits, `0` pad bits):
    `SMALL` `[0, 1184)` (`37 × 32` exact; `4` counters + `4` carried `sq` + `12` base-141 + `164` base-67),
    slot `lo121` `[1184, 2636)`, `R` `94b` `[2636, 2730)`, chain `lo122` `[2730, 18346)`,
    Merkle `RAW` `[18346, 23120)` (`35 × 121 + 105 + 2 × 109 + 2 × 108 = 4,774b`; the last slot `39` =
    `auth[3][8]` carries only `105` raw bits: its low `16` bits ride in the `H_msg` gate, see `GC_SLOT`). -/
def SMALL_BITS     : Nat := 1184
def BIT_STEP1      : Nat := 1184
def BIT_R          : Nat := 2636
def BIT_CHAIN_LO   : Nat := 2730
def BIT_MERKLE_LO  : Nat := 18346
def BIT_PAD        : Nat := 23120

def SMALL_DIGITS : Nat := 184
def SMALL_LIMBS  : Nat := 38
def SMALL_ACTIVE_LIMBS : Nat := 37
def SMALL_TOP_LIMB_BITS : Nat := 0
def BIT_RAW     : Nat := SMALL_BITS
def PAD_BITS    : Nat := 0
/-- Wire nodes: `12` slots, `R`, `128` chain-type, `40` Merkle-type. -/
def N_WIRE_NODES : Nat := 181
def N_WIRE_SLOT   : Nat := 12
def N_WIRE_CHAIN  : Nat := 128
def N_WIRE_MERKLE : Nat := 40

/-- Layer index if Merkle slot `k < 40` is a carried `auth[l][0]` (`3, 12, 21, 31`), else `none`. -/
def merkleCarryLayer : Nat → Option Nat
  | 3 => some 0
  | 12 => some 1
  | 21 => some 2
  | 31 => some 3
  | _ => none

/-- Gate carry: Merkle slot `39` = `auth[3][8]` (the level-`8` sibling of the top tree) sends only its
    `node >> 16` (`< 67 · 2^105`); its low `GC_BITS = 16` bits are the `H_msg` gate bits `gate40 >> 24`. -/
def GC_SLOT : Nat := 39
def GC_BITS : Nat := 16
def GC_LEVEL : Nat := 8
def MERKLE_GC_LO : Nat := 105

/-- Raw bit width of Merkle slot `k < 40` (`109` for `auth[0..1][0]`, `108` for `auth[2..3][0]`, `105` for
    the gate-carry slot `39`, `121` else). -/
def merkleRawBits (k : Nat) : Nat :=
  match merkleCarryLayer k with
  | some l => htCarryRawBits l
  | none => if k = GC_SLOT then MERKLE_GC_LO else MERKLE_WIRE_LO

/-- Bit offset in signature of Merkle slot `k ≤ 40`. -/
def merkleBitOff (k : Nat) : Nat :=
  BIT_MERKLE_LO + ((List.range k).map merkleRawBits).sum

theorem wire_bits : BIT_RAW + 121 * N_WIRE_SLOT + R_BITS + 122 * N_WIRE_CHAIN +
    (35 * 121 + 105 + 2 * 109 + 2 * 108) = BIT_PAD ∧ BIT_PAD + PAD_BITS = 8 * S_BYTES := by decide

theorem wire_bits_ext : BIT_RAW + STEP1_WIRE_LO * STEP1_SLOTS + R_BITS + CHAIN_WIRE_LO * CHAIN_SLOTS +
    ((List.range MERKLE_SLOTS).map merkleRawBits).sum = BIT_PAD ∧ BIT_PAD + PAD_BITS = 8 * S_BYTES ∧
    BIT_STEP1 + STEP1_WIRE_LO * STEP1_SLOTS = BIT_R ∧ BIT_R + R_BITS = BIT_CHAIN_LO ∧
    BIT_CHAIN_LO + CHAIN_WIRE_LO * CHAIN_SLOTS = BIT_MERKLE_LO ∧
    merkleBitOff MERKLE_SLOTS = BIT_PAD ∧
    32 * SMALL_ACTIVE_LIMBS = SMALL_BITS := by decide

/-- Starting node index for BGS layer `s` in the logical `59`-node BGS array (`s = 7` first). -/
def bgsLayerSigBase (s : Nat) : Nat := (BGS_R - 1 - s) * (BGS_L + 1)

/-- Starting node index for the `u = 3` layer-0 O-tree auth nodes (`8 * 7 = 56`). -/
def BGS_OTREE_SIG_BASE : Nat := 56

/-- Starting node index in the logical 180-node signature array for HT layer `l`
(`59 + Σ_{i<l} (htL i + htHeight i)`). -/
def htSigBase : Nat → Nat
  | 0 => 59
  | 1 => 88
  | 2 => 117
  | 3 => 149
  | _ => 180

/-- Base index of HT layer `l`'s `htL l - 1` non-step-1 chains in the `128` chain-type slots
    (`48 + Σ_{i<l} (htL i - 1)` = `48, 67, 86, 107`, end `128`). -/
def htOthBase : Nat → Nat
  | 0 => 48
  | 1 => 67
  | 2 => 86
  | 3 => 107
  | _ => 128

/-- Base index of HT layer `l`'s `htHeight l` auth nodes in the `40` Merkle-type slots
    (`3 + Σ_{i<l} htHeight i` = `3, 12, 21, 31`, end `40`). -/
def htAuthBase : Nat → Nat
  | 0 => 3
  | 1 => 12
  | 2 => 21
  | 3 => 31
  | _ => 40

theorem htOthBase_step (l : Nat) (hl : l < D_LAYERS) : htOthBase l + (htL l - 1) = htOthBase (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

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

/-- One owner tree: `32` PRF + `64·8` leaf-guard steps + `64` leaf nodes + `830` edge guards + `63` nodes. -/
def BGS_OWNER_BLOCKS  : Nat := 1501
/-- Bottom-layer (`s = 7`) owner tree: no `wireBgsLeaf` (leaf = guard top): `1501 - 64`. -/
def BGS_OWNER7_BLOCKS : Nat := 1437
/-- Full (unmerged) BGS graph `(O + 7·T)·1501 + 7` (`CONTRACT_2899.md` §9). -/
def BGS_GRAPH_BLOCKS  : Nat := 684463
/-- Sign-side forest: `(O + 6·T)` owner trees + `T` bottom owners (leaf = guard top, `-64` each) +
    `O - 2` layer-0 Merkle nodes (root merged): `684,463 - 4,096 - 1 = 392·1501 + 64·1437 + 6`. -/
def BGS_SIGN_BLOCKS   : Nat := 680366
/-- `r·(E + Σ edge caps + 7) - 1 + (u - 1) = 8·55 - 1 + 2` (guard-top bottom leaf, merged root). -/
def BGS_VERIFY_BLOCKS : Nat := 441
def FTS_VERIFY_BLOCKS : Nat := 442   -- 1 (H_msg) + BGS_VERIFY_BLOCKS

/-- Top tree: `416 · 941` leaves + all `511` internal nodes (zero-leaf padding). -/
def KEYGEN_BLOCKS     : Nat := 391967
/-- `1` (`PRF_msg`) + `680,366` (BGS graph) + `2,684,280` (HT trees `664062 + 664062 + 964606 + 391550`,
    layer 3 = `391,967 - 417` with `skip_top`). -/
def SIGN_FIXED_BLOCKS : Nat := 3364647
/-- `442 + (539 + 539 + 418 + 418)`; cap `⌊4121·2889/5024⌋ = 2369`. -/
def VERIFY_MAX_BLOCKS : Nat := 2356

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

/-- Chain-type FRAC node (`M_c = 134·2^121`): `lo = ans[0..120]`, `hi = ans[128..191] % 132`. -/
irreducible_def chainNodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 132) * 2 ^ 121)

/-- Merkle-type FRAC node (`M_a = 134·2^120`): `lo = ans[0..119]`, `hi = ans[128..191] % 132`. -/
irreducible_def merkleNodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 120).toNat + ((a.extractLsb' 128 64).toNat % 132) * 2 ^ 120)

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
    (chainNodeOf a).toNat = (a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 132) * 2 ^ 121 := by
  rw [chainNodeOf_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 132 ≤ 131 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 132) * 2 ^ 121 ≤ 131 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  calc _ < 2 ^ 121 + 131 * 2 ^ 121 := by omega
    _ ≤ 2 ^ 129 := by norm_num

theorem merkleNodeOf_toNat (a : BitVec 256) :
    (merkleNodeOf a).toNat = (a.extractLsb' 0 120).toNat + ((a.extractLsb' 128 64).toNat % 132) * 2 ^ 120 := by
  rw [merkleNodeOf_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (a.extractLsb' 0 120).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 132 ≤ 131 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 132) * 2 ^ 120 ≤ 131 * 2 ^ 120 := Nat.mul_le_mul_right _ h2
  calc _ < 2 ^ 120 + 131 * 2 ^ 120 := by omega
    _ ≤ 2 ^ 129 := by norm_num

/-- Chain-type range `x < 134·2^121`. -/
def InChain (x : Node) : Prop := x.toNat < CHAIN_RADIX
/-- Merkle-type range `x < 134·2^120`. -/
def InMerkle (x : Node) : Prop := x.toNat < MERKLE_RADIX

theorem inChain_chainNodeOf (a : BitVec 256) : InChain (chainNodeOf a) := by
  unfold InChain CHAIN_RADIX
  rw [chainNodeOf_toNat]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 132 ≤ 131 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 132) * 2 ^ 121 ≤ 131 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  omega

theorem inMerkle_merkleNodeOf (a : BitVec 256) : InMerkle (merkleNodeOf a) := by
  unfold InMerkle MERKLE_RADIX
  rw [merkleNodeOf_toNat]
  have h1 := (a.extractLsb' 0 120).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 132 ≤ 131 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 132) * 2 ^ 120 ≤ 131 * 2 ^ 120 := Nat.mul_le_mul_right _ h2
  omega


theorem inChain_seedNode (lo : BitVec 128) : InChain (seedNode lo) := by
  unfold InChain CHAIN_RADIX
  rw [seedNode_toNat]
  exact lt_trans lo.isLt (by norm_num)

/-- True-width step-1 node (`M_1 = 141·2^121`): `lo = ans[0..120]`, `hi = ans[128..191] % 137`. Used by the
    WOTS chain step `start = 0` and the BGS leaf-guard step `st = 0` (every layer), `CONTRACT_2899.md` §2. -/
irreducible_def step1NodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 137) * 2 ^ 121)

theorem step1NodeOf_toNat (a : BitVec 256) :
    (step1NodeOf a).toNat = (a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 137) * 2 ^ 121 := by
  rw [step1NodeOf_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 137 ≤ 136 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 137) * 2 ^ 121 ≤ 136 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  calc _ < 2 ^ 121 + 136 * 2 ^ 121 := by omega
    _ ≤ 2 ^ 129 := by norm_num

/-- Step-1 range `x < 141·2^121`. -/
def InStep1 (x : Node) : Prop := x.toNat < STEP1_RADIX

theorem inStep1_step1NodeOf (a : BitVec 256) : InStep1 (step1NodeOf a) := by
  unfold InStep1 STEP1_RADIX
  rw [step1NodeOf_toNat]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 137 ≤ 136 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 137) * 2 ^ 121 ≤ 136 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  omega

theorem inStep1_of_inChain {x : Node} (h : InChain x) : InStep1 x := by
  unfold InChain CHAIN_RADIX at h; unfold InStep1 STEP1_RADIX; omega

theorem inStep1_seedNode (lo : BitVec 128) : InStep1 (seedNode lo) :=
  inStep1_of_inChain (inChain_seedNode lo)

theorem inStep1_zero : InStep1 (0 : Node) := by unfold InStep1 STEP1_RADIX; simp

/-- Raw 94-bit randomizer. -/
abbrev RVal := BitVec 94

/-- `R_0 = ans[0, 94)` of the `PRF_msg` answer. -/
def rOfAns (a : BitVec 256) : RVal := a.extractLsb' 0 94

/-- Counter-mode randomizer `R_i = (R_0 + i) mod 2^94`. -/
def rAt (r0 : RVal) (i : Nat) : RVal := r0 + BitVec.ofNat 94 i

theorem rAt_toNat (r0 : RVal) (i : Nat) : (rAt r0 i).toNat = (r0.toNat + i) % 2 ^ 94 := by
  unfold rAt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

/-- Distinct trial indices below `2^27` give distinct `R_i` (`2^27 < 2^94`). -/
theorem rAt_inj {r0 : RVal} {i j : Nat} (hi : i < 2 ^ 27) (hj : j < 2 ^ 27) (h : rAt r0 i = rAt r0 j) :
    i = j := by
  have h1 := congrArg BitVec.toNat h
  rw [rAt_toNat, rAt_toNat] at h1
  have := Nat.ModEq.add_left_cancel' r0.toNat h1
  unfold Nat.ModEq at this
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 94), Nat.mod_eq_of_lt (by omega : j < 2 ^ 94)] at this
  exact this

theorem inChain_zero : InChain (0 : Node) := by unfold InChain CHAIN_RADIX; simp
theorem inMerkle_zero : InMerkle (0 : Node) := by unfold InMerkle MERKLE_RADIX; simp

end ShrincsGolfCandidate.Bgs4
