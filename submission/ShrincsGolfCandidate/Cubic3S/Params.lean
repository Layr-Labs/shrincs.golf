import ShrincsGolf
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.NormNum

/-!
# FROZEN `Cubic3S` (`C2+`, `S = 2,851 B`) Parameters & 129-bit Nodes

Frozen v1 contract (`scratch/spec/CUBIC3S_SPEC.md`, verified by `cubic3s_frozen_check.py`):
- `S_BYTES = 2851` (`-41 B` below live Yukon #1 `2,892 B`), `C_LIMIT = 570200 = 200 * S_BYTES`.
- `d = 4` hypertree, heights `(9, 10, 9, 9)`, `N = (512, 1024, 512, 480)`, `HT_INST = 480 · 2^28`,
  merged roots on layers `0..2`, `skip_top` on layer `3`, `EXT-PAD` 1-block secret pad leaves `480..511`.
- 2-line heterogeneous WOTS+C (`l = [21, 22, 20, 23]`, `w_lo = [53, 42, 65, 35]`,
  `l_hi = [11, 19, 1, 22]`, `V = [448, 399, 520, 359]`), `wotsStep1Count ≤ 1`,
  3-word + threshold `H_wots` (`W0..W2 ≤ MAX_k`, `W3 < T_HIT`).
- 3-step Cubic De Bruijn FTS (`u = 3`, `R_MID = 16` seedless `L = 3` rows `W = 8 → 64 → 512×14`
  + `1` terminal `SdT2` `L = 2` row `W = 512`, `fts_drop_term_step = false`):
  - Mid codebook: `CAPS_MID = (7, 7, 6)`, `W_MID = 8`, `N_MID = 40`, physical guard caps `(7, 7, 7)`.
  - Term codebook: `CAPS_TERM = (7, 7, 11)`, `W_TERM = 12`, `N_TERM = 60`.
  - 4-word `H_msg`: `path53`, `gate38 < T_GATE = 4473972` (`g_fts = 16.000000 b`),
    `W2 < Q2 · 40^8`, `W3 < Q3 · 40^8 · 60`, `leaf_3 < 480`.
- FRAC radices (identical to `Bgs4`): `M_c = 134·2^121`, `M_a = 134·2^120`, `M_1 = 141·2^121`;
  reduced wire split `WIRE_HI = 67` (`ch_lo = 122`, `mk_lo = 121`), `WIRE_S1 = 141` (`s1_lo = 121`).
- Memoized all-layer `BAD_LIST` (`PR_BITS = 36`, `REJ_CAP = 11`), monotonic shared `M_FTS = 2^26`.
-/

namespace ShrincsGolfCandidate.Cubic3S

open ShrincsGolf

/-! ### Competition objects & fixed memory layout -/

def S_BYTES : Nat := 2851
def C_LIMIT : Nat := 570200

def LAYOUT_PK  : Nat := 0x0000
def LAYOUT_SK  : Nat := 0x0010
def LAYOUT_MSG : Nat := 0x0030
def LAYOUT_SIG : Nat := 0x0050

def cubicSizes : Sizes := ⟨S_BYTES⟩

def cubicLayout : Layout :=
  { message := LAYOUT_MSG, secretKey := LAYOUT_SK, publicKey := LAYOUT_PK, signature := LAYOUT_SIG }

theorem verify_cycles_limit : C_LIMIT ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE := by decide

/-! ### Hypertree & WOTS+C parameters (`d = 4`, `H = 37`) -/

def D_LAYERS : Nat := 4
def H_TOTAL  : Nat := 37

/-- Height of hypertree layer `l` (bottom-to-top: `[9, 10, 9, 9]`). -/
def htHeight : Nat → Nat
  | 0 => 9
  | 1 => 10
  | 2 => 9
  | _ => 9

/-- Cumulative bit offset of layer `l` inside the 37-bit global leaf position `pos`. -/
def htBitOffset : Nat → Nat
  | 0 => 0
  | 1 => 9
  | 2 => 19
  | 3 => 28
  | _ => 37

/-- Remaining tree-index bits above layer `l` inside the 37-bit position (`[28, 18, 9, 0]`). -/
def htTreeBits : Nat → Nat
  | 0 => 28
  | 1 => 18
  | 2 => 9
  | _ => 0

/-- Tree index at layer `l` for a 37-bit global position `pos`. -/
def htTree (l : Nat) (pos : Nat) : Nat := pos / 2 ^ (htBitOffset l + htHeight l)

/-- Leaf index within layer `l`'s tree for a 37-bit global position `pos`. -/
def htLeaf (l : Nat) (pos : Nat) : Nat := (pos / 2 ^ htBitOffset l) % 2 ^ htHeight l

/-- Node identifier `(pos >> htBitOffset l)` for all-layer `BAD_LIST` memoization. -/
def htNodeId (l : Nat) (pos : Nat) : Nat := pos / 2 ^ htBitOffset l

/-- Present leaves per tree (`[512, 1024, 512, 480]`); leaves `480..511` on layer 3 use `EXT-PAD`. -/
def htN : Nat → Nat
  | 0 => 512
  | 1 => 1024
  | 2 => 512
  | _ => 480

/-- Total valid positions `∏ htN l = 512 · 1024 · 512 · 480 = 480 · 2^28`. -/
def HT_INST : Nat := 128849018880

theorem htInst_eq : HT_INST = htN 0 * htN 1 * htN 2 * htN 3 := by decide

/-- Layer `l` leaf count is positive and `≤ 2^(htHeight l)`. -/
theorem htN_le_pow (l : Nat) (hl : l < D_LAYERS) : htN l ≤ 2 ^ htHeight l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- `posInRange` checks `leaf_3 < 480` (layers `0..2` are full powers of 2). -/
def posInRange (pos : Nat) : Bool := decide (htLeaf 3 pos < htN 3)

/-- Layers whose tree root is NOT hashed (children feed the next layer's merged `H_wots`). -/
def htMerged (l : Nat) : Bool := decide (l < 3)

/-- Layer whose signer skips the target's tails, WOTS leaf, and ancestors (`skip_top`). -/
def SKIP_TOP_LAYER : Nat := 3

/-- Per-layer WOTS+C chain count `l` (`[21, 22, 20, 23]`, sum `86`). -/
def htL : Nat → Nat
  | 0 => 21
  | 1 => 22
  | 2 => 20
  | _ => 23

/-- Per-layer lower Winternitz base `w_lo` (`[53, 42, 65, 35]`). -/
def htWLo : Nat → Nat
  | 0 => 53
  | 1 => 42
  | 2 => 65
  | _ => 35

/-- Number of high-base chains (`base = w_lo + 1`) at indices `0 .. l_hi - 1` (`[11, 19, 1, 22]`). -/
def htLHi : Nat → Nat
  | 0 => 11
  | 1 => 19
  | 2 => 1
  | _ => 22

/-- Base of WOTS chain `ci` at layer `l`: `w_lo + 1` if `ci < l_hi`, else `w_lo`. -/
def htBase (l ci : Nat) : Nat := htWLo l + if ci < htLHi l then 1 else 0

/-- Maximum step count `base - 1` of WOTS chain `ci` at layer `l`. -/
def htMaxStep (l ci : Nat) : Nat := htBase l ci - 1

/-- Per-layer WOTS+C constant verify-step sum `V` (`[448, 399, 520, 359]`). -/
def htV : Nat → Nat
  | 0 => 448
  | 1 => 399
  | 2 => 520
  | _ => 359

/-- Per-layer WOTS leaf compression blocks (`6` blocks = `384 B` for all `l ≤ 23`). -/
def htWotsLeafBlocks (_l : Nat) : Nat := 6

theorem one_le_htWotsLeafBlocks (l : Nat) : 1 ≤ htWotsLeafBlocks l := by
  simp [htWotsLeafBlocks]

theorem htWotsLeafBlocks_words (l : Nat) (hl : l < D_LAYERS) :
    2 + 2 * htL l ≤ 8 * htWotsLeafBlocks l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Per-layer 3-word `H_wots` digit counts `(cnt0, cnt1, cnt2)` summing to `htL l`. -/
def htCnt0 : Nat → Nat | 0 => 7 | 1 => 8 | 2 => 7 | _ => 8
def htCnt1 : Nat → Nat | 0 => 7 | 1 => 7 | 2 => 7 | _ => 8
def htCnt2 : Nat → Nat | 0 => 7 | 1 => 7 | 2 => 6 | _ => 7

theorem htCnt_sum (l : Nat) (hl : l < D_LAYERS) :
    htCnt0 l + htCnt1 l + htCnt2 l = htL l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Product of chain bases in word `k ∈ {0, 1, 2}` of `H_wots` for layer `l`. -/
def htWordRadix (l k : Nat) : Nat :=
  let start := if k = 0 then 0 else if k = 1 then htCnt0 l else htCnt0 l + htCnt1 l
  let len   := if k = 0 then htCnt0 l else if k = 1 then htCnt1 l else htCnt2 l
  (List.range len).foldl (fun acc j => acc * htBase l (start + j)) 1

/-- Exact `Q_k = ⌊2^64 / R_k⌋` multiplier for word `k ∈ {0, 1, 2}` of `H_wots`. -/
def htWordQ (l k : Nat) : Nat := 2 ^ 64 / htWordRadix l k

/-- Exact accepted bound `LIM_k = Q_k * R_k ≤ 2^64` for word `k` of `H_wots`. -/
def htWordLim (l k : Nat) : Nat := htWordQ l k * htWordRadix l k

/-- Inclusive 64-bit upper bound `MAX_k = LIM_k - 1 < 2^64` (check `W_k ≤ MAX_k`). -/
def htWordMax (l k : Nat) : Nat := htWordLim l k - 1

/-- Exact 64-bit threshold `T_HIT` (`W3 < T_HIT`) satisfying `1/M_a^2 + Q0·Q1·Q2·T_HIT / 2^256 ≤ 1/M_a`. -/
def htTHit : Nat → Nat
  | 0 => 206208015640942203
  | 1 => 83342037099347724
  | 2 => 190595797289364549
  | _ => 62796944199584416

/-- Exact `H_wots` single-codeword acceptance fiber size `Q0 · Q1 · Q2 · T_HIT`. -/
def htFiber (l : Nat) : Nat := htWordQ l 0 * htWordQ l 1 * htWordQ l 2 * htTHit l

theorem htWordRadix_pos (l k : Nat) (hl : l < D_LAYERS) (hk : k < 3) : 0 < htWordRadix l k := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases ‹l = _ ∨ _› with rfl | rfl | rfl | rfl <;>
    rcases ‹k = _ ∨ _› with rfl | rfl | rfl <;> decide

theorem htWordRadix_lt (l k : Nat) (hl : l < D_LAYERS) (hk : k < 3) : htWordRadix l k < 2 ^ 64 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases ‹l = _ ∨ _› with rfl | rfl | rfl | rfl <;>
    rcases ‹k = _ ∨ _› with rfl | rfl | rfl <;> decide

theorem htTHit_lt (l : Nat) (hl : l < D_LAYERS) : htTHit l < 2 ^ 64 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Per-layer HT counter cap (= mixed-radix wire radix; `K = 1`, no implicit search). -/
def htRadix : Nat → Nat
  | 0 => 1156169
  | 1 => 1456196
  | 2 => 1417804
  | _ => 1423595

def htMaxCtr (l : Nat) : Nat := htRadix l

theorem htMaxCtr_pos (l : Nat) : 0 < htMaxCtr l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htMaxCtr, htRadix]

theorem htMaxCtr_lt (l : Nat) : htMaxCtr l < 2 ^ 24 := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htMaxCtr, htRadix]

/-- Memoized all-layer path rejection parameters (`PR_BITS = 36`, `REJ_CAP = 11` → `12` attempts). -/
def PR_BITS : Nat := 36
def REJ_CAP : Nat := 11

/-! ### 3-Step Cubic De Bruijn FTS (`u = 3`, `R_MID = 16`, `SdT2`, `40 × 60`) -/

def U_TOP       : Nat := 3
def O_TOP       : Nat := 8        -- 2 ^ U_TOP
def R_MID       : Nat := 16       -- seedless L=3 rows s = 0..15
def S_TERM      : Nat := 16       -- terminal SdT2 row index
def S_UPPER     : Nat := 17       -- upper u=3 Merkle row tag
def L_MID       : Nat := 3        -- 8 leaves per mid tree
def L_TERM      : Nat := 2        -- 4 leaves per SdT2 tree
def W_FULL      : Nat := 512      -- 8^3 full De Bruijn width

/-- Number of owner trees at FTS row `s ∈ 0..16` (`8, 64, 512, ..., 512`). -/
def ftsRowWidth : Nat → Nat
  | 0 => 8
  | 1 => 64
  | _ => 512

/-- Logical codeword caps for mid rows (`(7, 7, 6)`) and terminal `SdT2` (`(7, 7, 11)`). -/
def CAPS_MID_0  : Nat := 7
def CAPS_MID_1  : Nat := 7
def CAPS_MID_2  : Nat := 6
def W_MID       : Nat := 8
def N_MID       : Nat := 40

/-- Physical guard chain lengths for seedless mid rows (`(7, 7, 7)`): `+1` at bottom `j = 2`
    ensures `start = 7 - d_2 ≥ 1`, never exposing the raw child row root `st = 0`. -/
def PHYS_MID_0  : Nat := 7
def PHYS_MID_1  : Nat := 7
def PHYS_MID_2  : Nat := 7

def midPhysCap : Nat → Nat
  | 0 => PHYS_MID_0
  | 1 => PHYS_MID_1
  | _ => PHYS_MID_2

def CAPS_TERM_0 : Nat := 7
def CAPS_TERM_1 : Nat := 7
def CAPS_TERM_2 : Nat := 11
def W_TERM      : Nat := 12
def N_TERM      : Nat := 60

def termCap : Nat → Nat
  | 0 => CAPS_TERM_0
  | 1 => CAPS_TERM_1
  | _ => CAPS_TERM_2

/-- 4-word `H_msg` constants (`path53`, `gate38 < T_GATE`, `W2 < LIM2`, `W3 < LIM3`). -/
def PATH_BITS : Nat := 53
def GATE_BITS : Nat := 38
def T_GATE    : Nat := 4473972

def R2_HMSG   : Nat := N_MID ^ 8              -- 6,553,600,000,000
def Q2_HMSG   : Nat := 2814749                -- ⌊2^64 / 40^8⌋
def LIM2_HMSG : Nat := 18446739046400000000   -- Q2_HMSG * R2_HMSG

def R3_HMSG   : Nat := N_MID ^ 8 * N_TERM     -- 393,216,000,000,000
def Q3_HMSG   : Nat := 46912                  -- ⌊2^64 / (40^8 · 60)⌋
def LIM3_HMSG : Nat := 18446548992000000000   -- Q3_HMSG * R3_HMSG

theorem hmsg_lims_eq :
    Q2_HMSG = 2 ^ 64 / R2_HMSG ∧ LIM2_HMSG = Q2_HMSG * R2_HMSG ∧ LIM2_HMSG ≤ 2 ^ 64 ∧
    Q3_HMSG = 2 ^ 64 / R3_HMSG ∧ LIM3_HMSG = Q3_HMSG * R3_HMSG ∧ LIM3_HMSG ≤ 2 ^ 64 ∧
    T_GATE < 2 ^ GATE_BITS := by decide

/-- Monotonically shared `H_msg` trial cap `M_FTS = 2^26` across all `REJ_CAP + 1 = 12` attempts. -/
def FTS_CTR_BITS : Nat := 26
def M_FTS        : Nat := 2 ^ FTS_CTR_BITS    -- 67,108,864
def R_BITS       : Nat := 97

/-! ### Split signature layout (`S = 2,851 B = 22,808` bits, `177` logical nodes) -/

def FTS_NODES    : Nat := 54   -- 3 upper + 16*3 mid + 3 term
def HT_WOTS_NODES : Nat := 86  -- 21 + 22 + 20 + 23
def HT_AUTH_NODES : Nat := 37  -- 9 + 10 + 9 + 9
def TOTAL_NODES  : Nat := 177  -- 54 + 86 + 37

/-- FRAC radices (identical to `Bgs4`): `M_c = 134·2^121`, `M_a = 134·2^120`, `M_1 = 141·2^121`. -/
def FRAC_HI        : Nat := 134
def STEP1_HI       : Nat := 141
def CHAIN_LO_BITS  : Nat := 121
def MERKLE_LO_BITS : Nat := 120
def STEP1_LO_BITS  : Nat := 121

def M_CHAIN  : Nat := FRAC_HI * 2 ^ CHAIN_LO_BITS
def M_MERKLE : Nat := FRAC_HI * 2 ^ MERKLE_LO_BITS
def M_STEP1  : Nat := STEP1_HI * 2 ^ STEP1_LO_BITS

/-- Exact `WaveDKernel` `.chainSeed` check: `1/2^128 + 1/M_STEP1 ≤ 1/M_MERKLE`. -/
theorem step1_chainSeed_ok : M_MERKLE * (M_STEP1 + 2 ^ 128) ≤ M_STEP1 * 2 ^ 128 := by decide

/-- Exact `WaveDKernel` `.hWots` check: `1/M_MERKLE^2 + htFiber l / 2^256 ≤ 1/M_MERKLE`. -/
theorem hwots_fiber_ok (l : Nat) (hl : l < D_LAYERS) :
    2 ^ 256 + htFiber l * M_MERKLE ^ 2 ≤ M_MERKLE * 2 ^ 256 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Reduced wire split (all powers of 2 in raw bit stream): `WIRE_HI = 67`, `WIRE_S1 = 141`. -/
def WIRE_HI        : Nat := 67
def WIRE_S1        : Nat := 141
def CHAIN_WIRE_LO  : Nat := 122
def MERKLE_WIRE_LO : Nat := 121
def STEP1_WIRE_LO  : Nat := 121

theorem wire_split :
    M_CHAIN = WIRE_HI * 2 ^ CHAIN_WIRE_LO ∧
    M_MERKLE = WIRE_HI * 2 ^ MERKLE_WIRE_LO ∧
    M_STEP1 = WIRE_S1 * 2 ^ STEP1_WIRE_LO := by decide

/-- Wire node class counts (`5 + 132 + 40 = 177`). -/
def STEP1_SLOTS  : Nat := 5    -- 4 HT step1 + 1 SdT2 leaf guard
def CHAIN_SLOTS  : Nat := 132  -- 2 SdT2 edge + 48 mid edge + 82 HT other WOTS
def MERKLE_SLOTS : Nat := 40   -- 3 FTS upper + 37 HT auth

/-- `NARR` slot bases (`0..176`, matching `CUBIC3S_SPEC.md` §2 & `rv64-builder`). -/
def NARR_SDT2_LEAF : Nat := 4
def NARR_SDT2_EDGE : Nat := 5    -- 5 (j=1), 6 (j=0)
def NARR_MID_BASE  : Nat := 7    -- 7..54 (16*3, s=15 down to 0, j=2,1,0)
def NARR_HT_OTH_BASE : Nat → Nat
  | 0 => 55
  | 1 => 75
  | 2 => 96
  | 3 => 115
  | _ => 137
def NARR_FTS_UPPER : Nat := 137  -- 137..139 (3 upper auth)
def NARR_HT_AUTH_BASE : Nat → Nat
  | 0 => 140
  | 1 => 149
  | 2 => 159
  | 3 => 168
  | _ => 177

/-- Exact signature bit offsets (`SMALL = 1161 b`, `R97 = 97 b`, raw `lo` = `21549 b`, `pad = 1 b`). -/
def SMALL_BITS          : Nat := 1161
def SMALL_LIMBS         : Nat := 37
def SMALL_TOP_LIMB_BITS : Nat := 9
def BIT_R               : Nat := SMALL_BITS
def BIT_STEP1_LO        : Nat := BIT_R + R_BITS
def BIT_CHAIN_LO        : Nat := BIT_STEP1_LO + STEP1_WIRE_LO * STEP1_SLOTS
def BIT_MERKLE_LO       : Nat := BIT_CHAIN_LO + CHAIN_WIRE_LO * CHAIN_SLOTS
def BIT_PAD             : Nat := BIT_MERKLE_LO + MERKLE_WIRE_LO * MERKLE_SLOTS
def PAD_BITS            : Nat := 1

theorem wire_bits_exact :
    STEP1_SLOTS + CHAIN_SLOTS + MERKLE_SLOTS = TOTAL_NODES ∧
    BIT_PAD = 22807 ∧
    BIT_PAD + PAD_BITS = 8 * S_BYTES ∧
    32 * (SMALL_LIMBS - 1) + SMALL_TOP_LIMB_BITS = SMALL_BITS := by decide

/-- Mixed-radix digit list for `SMALL`: `4` HT counters + `5` base-`141` + `172` base-`67`. -/
def smallRadices : List Nat :=
  [htRadix 0, htRadix 1, htRadix 2, htRadix 3] ++
  List.replicate STEP1_SLOTS WIRE_S1 ++
  List.replicate (CHAIN_SLOTS + MERKLE_SLOTS) WIRE_HI

theorem smallRadices_prod_eq :
    smallRadices.prod =
      (htRadix 0 * htRadix 1 * htRadix 2 * htRadix 3) *
        WIRE_S1 ^ STEP1_SLOTS * WIRE_HI ^ (CHAIN_SLOTS + MERKLE_SLOTS) := by
  simp only [smallRadices, List.prod_append, List.prod_cons, List.prod_nil, List.prod_replicate]
  ring

theorem smallRadices_prod_lt : smallRadices.prod < 2 ^ SMALL_BITS := by
  rw [smallRadices_prod_eq]; decide +kernel

theorem smallRadices_prod_ge : 2 ^ (SMALL_BITS - 1) ≤ smallRadices.prod := by
  rw [smallRadices_prod_eq]; decide +kernel

/-! ### Domain-separation tags (`w0[0..7]`, Tags `0..10`) -/

def TAG_PRF_MSG   : Nat := 0
def TAG_H_MSG     : Nat := 1
def TAG_FTS_PRF   : Nat := 2
def TAG_FTS_GUARD : Nat := 3
def TAG_FTS_NODE  : Nat := 4
def TAG_FTS_LEAF  : Nat := 5
def TAG_WOTS_PRF  : Nat := 6
def TAG_WOTS_CH   : Nat := 7
def TAG_WOTS_PK   : Nat := 8
def TAG_HT_NODE   : Nat := 9
def TAG_H_WOTS    : Nat := 10

/-! ### Compression block counts & budget bounds -/

/-- Exact FTS build blocks: `6` upper + `7240 · 105` mid (`phys=(7,7,7)`) + `512 · 95` `SdT2`. -/
def FTS_MID_TREE_BLOCKS  : Nat := 105  -- 2*7 + 4*7 + 8*7 + 7 merges = 105
def FTS_TERM_TREE_BLOCKS : Nat := 95   -- 2 PRF + 4*11 leaf_g + 4 leaf + 4*7 + 2*7 + 3 merges = 95
def FTS_SIGN_BLOCKS      : Nat := 808846
def FTS_VERIFY_BLOCKS    : Nat := 543  -- (3-1) + 16*(3*7 + 3 + 8) + (11 + 1 + 7 + 7 + 2 + 1)? = 2 + 16*32 + 29 = 543

theorem fts_sign_blocks_eq :
    FTS_SIGN_BLOCKS = (O_TOP - 2) + (8 + 64 + 14 * 512) * FTS_MID_TREE_BLOCKS +
      512 * FTS_TERM_TREE_BLOCKS := by decide

/-- Exact top-tree keygen blocks (`480 · 822 + 511 + 32 · 2 = 395,135 ≤ 395,263`). -/
def KEYGEN_BLOCKS     : Nat := 395135
def SIGN_FIXED_BLOCKS : Nat := 3403666
def VERIFY_MAX_BLOCKS : Nat := 2332

theorem keygen_blocks_le : KEYGEN_BLOCKS ≤ BUDGET_KEYGEN := by decide
theorem verify_blocks_le :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_BLOCKS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * S_BYTES := by decide

/-! ### 129-bit internal nodes & site-exact reductions -/

abbrev Node := BitVec 129

def nodeLo (x : Node) : BitVec 128 := x.extractLsb' 0 128
def nodeLo0 (x : Node) : BitVec 64 := x.extractLsb' 0 64
def nodeLo1 (x : Node) : BitVec 64 := x.extractLsb' 64 64
def nodeHi (x : Node) : Bool := x.getLsbD 128
def nodeHiBit (x : Node) : Nat := if nodeHi x then 1 else 0

def mkNode (lo : BitVec 128) (hi : Bool) : Node :=
  BitVec.ofBool hi ++ lo

def seedNode (lo : BitVec 128) : Node := mkNode lo false

theorem seedNode_toNat (lo : BitVec 128) : (seedNode lo).toNat = lo.toNat := by
  unfold seedNode mkNode
  rw [BitVec.toNat_append]
  simp

theorem node_eq_of_parts {x y : Node}
    (h0 : nodeLo0 x = nodeLo0 y) (h1 : nodeLo1 x = nodeLo1 y) (hb : nodeHi x = nodeHi y) :
    x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h64 : i < 64
  · have := congrArg (fun v => v.getLsbD i) h0
    simpa [nodeLo0, h64] using this
  · by_cases h128 : i < 128
    · have := congrArg (fun v => v.getLsbD (i - 64)) h1
      have hsub : 64 + (i - 64) = i := by omega
      have hlt : i - 64 < 64 := by omega
      simpa [nodeLo1, hlt, hsub] using this
    · have hi128 : i = 128 := by omega
      subst hi128
      exact hb

/-- Chain-type reduction `M_c = 134·2^121`: `lo = ans[0..120]`, `hi = ans[128..191] % 134`. -/
irreducible_def chainNodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % FRAC_HI) * 2 ^ 121)

/-- Merkle-type reduction `M_a = 134·2^120`: `lo = ans[0..119]`, `hi = ans[128..191] % 134`. -/
irreducible_def merkleNodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 120).toNat + ((a.extractLsb' 128 64).toNat % FRAC_HI) * 2 ^ 120)

/-- True-width step-1 reduction `M_1 = 141·2^121`: `lo = ans[0..120]`, `hi = ans[128..191] % 141`. -/
irreducible_def step1NodeOf (a : BitVec 256) : Node :=
  BitVec.ofNat 129 ((a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % STEP1_HI) * 2 ^ 121)

/-- Public key root extraction (`ans[0..127]`, 16 bytes). -/
def pkRootOf (a : BitVec 256) : PublicKey := a.extractLsb' 0 128

theorem chainNodeOf_toNat (a : BitVec 256) :
    (chainNodeOf a).toNat = (a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 121 := by
  rw [chainNodeOf_def, BitVec.toNat_ofNat]
  change ((a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 121) % 2 ^ 129 = _
  rw [Nat.mod_eq_of_lt]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 134 ≤ 133 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 121 ≤ 133 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  calc _ < 2 ^ 121 + 133 * 2 ^ 121 := by omega
    _ ≤ 2 ^ 129 := by norm_num

theorem merkleNodeOf_toNat (a : BitVec 256) :
    (merkleNodeOf a).toNat = (a.extractLsb' 0 120).toNat + ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 120 := by
  rw [merkleNodeOf_def, BitVec.toNat_ofNat]
  change ((a.extractLsb' 0 120).toNat + ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 120) % 2 ^ 129 = _
  rw [Nat.mod_eq_of_lt]
  have h1 := (a.extractLsb' 0 120).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 134 ≤ 133 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 120 ≤ 133 * 2 ^ 120 := Nat.mul_le_mul_right _ h2
  calc _ < 2 ^ 120 + 133 * 2 ^ 120 := by omega
    _ ≤ 2 ^ 129 := by norm_num

theorem step1NodeOf_toNat (a : BitVec 256) :
    (step1NodeOf a).toNat = (a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 141) * 2 ^ 121 := by
  rw [step1NodeOf_def, BitVec.toNat_ofNat]
  change ((a.extractLsb' 0 121).toNat + ((a.extractLsb' 128 64).toNat % 141) * 2 ^ 121) % 2 ^ 129 = _
  rw [Nat.mod_eq_of_lt]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 141 ≤ 140 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 141) * 2 ^ 121 ≤ 140 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  calc _ < 2 ^ 121 + 140 * 2 ^ 121 := by omega
    _ ≤ 2 ^ 129 := by norm_num

def InChain  (x : Node) : Prop := x.toNat < M_CHAIN
def InMerkle (x : Node) : Prop := x.toNat < M_MERKLE
def InStep1  (x : Node) : Prop := x.toNat < M_STEP1

theorem inChain_chainNodeOf (a : BitVec 256) : InChain (chainNodeOf a) := by
  unfold InChain M_CHAIN FRAC_HI CHAIN_LO_BITS
  rw [chainNodeOf_toNat]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 134 ≤ 133 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 121 ≤ 133 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  omega

theorem inMerkle_merkleNodeOf (a : BitVec 256) : InMerkle (merkleNodeOf a) := by
  unfold InMerkle M_MERKLE FRAC_HI MERKLE_LO_BITS
  rw [merkleNodeOf_toNat]
  have h1 := (a.extractLsb' 0 120).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 134 ≤ 133 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 134) * 2 ^ 120 ≤ 133 * 2 ^ 120 := Nat.mul_le_mul_right _ h2
  omega

theorem inStep1_step1NodeOf (a : BitVec 256) : InStep1 (step1NodeOf a) := by
  unfold InStep1 M_STEP1 STEP1_HI STEP1_LO_BITS
  rw [step1NodeOf_toNat]
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 141 ≤ 140 := Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have : ((a.extractLsb' 128 64).toNat % 141) * 2 ^ 121 ≤ 140 * 2 ^ 121 := Nat.mul_le_mul_right _ h2
  omega

theorem inChain_seedNode (lo : BitVec 128) : InChain (seedNode lo) := by
  unfold InChain M_CHAIN FRAC_HI CHAIN_LO_BITS
  rw [seedNode_toNat]
  exact lt_trans lo.isLt (by norm_num)

theorem inStep1_of_inChain {x : Node} (h : InChain x) : InStep1 x := by
  unfold InChain M_CHAIN FRAC_HI CHAIN_LO_BITS at h
  unfold InStep1 M_STEP1 STEP1_HI STEP1_LO_BITS
  omega

theorem inStep1_seedNode (lo : BitVec 128) : InStep1 (seedNode lo) :=
  inStep1_of_inChain (inChain_seedNode lo)

theorem inChain_of_inMerkle {x : Node} (h : InMerkle x) : InChain x := by
  unfold InMerkle M_MERKLE FRAC_HI MERKLE_LO_BITS at h
  unfold InChain M_CHAIN FRAC_HI CHAIN_LO_BITS
  omega

theorem inMerkle_zero : InMerkle (0 : Node) := by unfold InMerkle M_MERKLE FRAC_HI MERKLE_LO_BITS; simp
theorem inChain_zero  : InChain (0 : Node)  := inChain_of_inMerkle inMerkle_zero
theorem inStep1_zero  : InStep1 (0 : Node)  := inStep1_of_inChain inChain_zero

/-- Raw 97-bit randomizer (`r97`). -/
abbrev RVal := BitVec 97

def rOfAns (a : BitVec 256) : RVal := a.extractLsb' 0 97
def rAt (r0 : RVal) (i : Nat) : RVal := r0 + BitVec.ofNat 97 i

theorem rAt_toNat (r0 : RVal) (i : Nat) : (rAt r0 i).toNat = (r0.toNat + i) % 2 ^ 97 := by
  unfold rAt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

theorem rAt_inj_of_lt {r0 : RVal} {i j : Nat} (hi : i < 2 ^ 97) (hj : j < 2 ^ 97)
    (h : rAt r0 i = rAt r0 j) : i = j := by
  have h1 : BitVec.ofNat 97 i = BitVec.ofNat 97 j := by
    have := congrArg (fun x => x - r0) h
    simpa [rAt] using this
  have h2 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  exact h2

end ShrincsGolfCandidate.Cubic3S
