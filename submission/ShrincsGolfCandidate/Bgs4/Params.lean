import ShrincsGolf

/-!
# Bgs4-S1 (`Bgs4_S1_H37_b0_2982`) Parameters and 129-bit Nodes

Mode-0 parameter set for `shrincspl-us`:
- Signature size `S = 2982` bytes (`183` 129-bit nodes + `16` B `R` + `120`-bit power-of-2 counter tuple, one unused high-node bit)
- Verification cycle ceiling `C = 596400 = 200 * S`
- Hypertree: `d = 4`, `H = 37`, heights `[10, 10, 9, 8]` bottom-to-top, heterogeneous Method-B WOTS+C:
  - layers `0, 1`: `(L, w, V) = (23, 37, 379)` (`12 + 11` base-37 digits in two 64-bit words)
  - layer `2`: `(L, w, V) = (20, 67, 607)` (`10 + 10` base-67 digits)
  - layer `3` (top): `(L, w, V) = (19, 80, 684)` (`10 + 9` base-80 digits)
  Constant `6`-block `wireWotsLeaf` across all four layers (`2 + 2·23 = 48 ≤ 48` words).
- Few-time signature: BGS-CC (`K = 1, L = 6, r = 8, b = 0, u = 6`, caps `c = [2, 3, 4, 4, 5, 4, 5]`,
  `E = 11`, `N = 4604` codewords, `1`-block `H_msg` with `gate27 < 2254`, `Q64 = 41056`).
-/

namespace ShrincsGolfCandidate.Bgs4

open ShrincsGolf

/-! ### Competition objects & layout -/

def S_BYTES : Nat := 2982
def C_LIMIT : Nat := 596400

def LAYOUT_SK  : Nat := 0
def LAYOUT_PK  : Nat := 32
def LAYOUT_MSG : Nat := 48
def LAYOUT_SIG : Nat := 80

def bgs4Sizes : Sizes := ⟨S_BYTES⟩
def bgs4Layout : Layout :=
  { message := LAYOUT_MSG, secretKey := LAYOUT_SK, publicKey := LAYOUT_PK, signature := LAYOUT_SIG }

/-! ### Hypertree & WOTS+C parameters (`d = 4, H = 37`) -/

def D_LAYERS : Nat := 4
def H_TOTAL  : Nat := 37

/-- Height of hypertree layer `l` (bottom-to-top: `[10, 10, 9, 8]`). -/
def htHeight : Nat → Nat
  | 0 => 10
  | 1 => 10
  | 2 => 9
  | _ => 8

/-- Cumulative bit offset of layer `l` inside the 37-bit leaf position `pos`. -/
def htBitOffset : Nat → Nat
  | 0 => 0
  | 1 => 10
  | 2 => 20
  | 3 => 29
  | _ => 37

/-- Remaining tree-index bits above layer `l` inside the 37-bit position (`[27, 17, 8, 0]`). -/
def htTreeBits : Nat → Nat
  | 0 => 27
  | 1 => 17
  | 2 => 8
  | _ => 0

/-- Tree index at layer `l` for a 37-bit global position `pos`. -/
def htTree (l : Nat) (pos : Nat) : Nat := pos / 2 ^ (htBitOffset l + htHeight l)

/-- Leaf index within layer `l`'s tree for a 37-bit global position `pos`. -/
def htLeaf (l : Nat) (pos : Nat) : Nat := (pos / 2 ^ htBitOffset l) % 2 ^ htHeight l

/-- Per-layer WOTS+C parameters:
    layers 0, 1: `(23, 37, 379)`; layer 2: `(20, 67, 607)`; layer 3: `(19, 80, 684)`. -/
def htL : Nat → Nat
  | 0 => 22
  | 1 => 22
  | 2 => 20
  | _ => 20

def htW : Nat → Nat
  | 0 => 44
  | 1 => 44
  | 2 => 66
  | _ => 68

def htV : Nat → Nat
  | 0 => 444
  | 1 => 444
  | 2 => 588
  | _ => 578

/-- Number of base-`w` digits unpacked from the first 64-bit word (`⌈L/2⌉`: `12, 12, 10, 10`). -/
def htL0 (l : Nat) : Nat := (htL l + 1) / 2

/-- Number of base-`w` digits unpacked from the second 64-bit word (`⌊L/2⌋`: `11, 11, 10, 9`). -/
def htL1 (l : Nat) : Nat := htL l / 2

/-- Constant 6-block WOTS leaf compression across all 4 layers (`L ≤ 23`, `2 + 2·23 = 48` words). -/
def HT_WOTS_LEAF_BLOCKS : Nat := 6

/-- Counter bit-width of hypertree layer `l`: `(23, 23, 24, 24)`. -/
def htCtrBits (l : Nat) : Nat := if l < 2 then 23 else 24

/-- Search counter cap of hypertree layer `l`: `2^23` on layers 0, 1 and `2^24` on layers 2, 3. -/
def htMaxCtr (l : Nat) : Nat := 2 ^ htCtrBits l

/-! ### BGS-CC few-time signature parameters (`K = 1, L = 6, r = 8, b = 0, u = 6`) -/

def BGS_K      : Nat := 1
def BGS_L      : Nat := 6
def BGS_T      : Nat := 64       -- 2 ^ BGS_L
def BGS_R      : Nat := 8
def BGS_B      : Nat := 0
def BGS_U      : Nat := 6
def BGS_O      : Nat := 64       -- 2 ^ BGS_U
def BGS_E      : Nat := 11
def BGS_N      : Nat := 4604
def BGS_N4     : Nat := 449305008537856      -- 4604 ^ 4
def BGS_Q4     : Nat := 41056                -- ⌊2^64 / 4604^4⌋
def BGS_Q64    : Nat := BGS_Q4
def BGS_LIM4   : Nat := 18446666430530215936 -- BGS_Q4 * BGS_N4
def GATE_BITS  : Nat := 27
def T_GATE     : Nat := 2254                 -- accept iff gate27 < 2254
def BGS_GATE_B : Nat := GATE_BITS
def BGS_GATE_T : Nat := T_GATE

def FTS_CTR_BITS : Nat := 26
def CTR_FTS_BITS : Nat := FTS_CTR_BITS
def M_FTS        : Nat := 2 ^ FTS_CTR_BITS   -- 67,108,864

/-- Guard chain length cap `c_d` at depth `d ∈ 0..6`: `[2, 3, 4, 4, 5, 4, 5]`. -/
def bgsCap : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 4
  | 4 => 5
  | 5 => 4
  | _ => 5

/-- Total number of BGS signature nodes: `r * (L + 1) + u + b = 8 * 7 + 6 + 0 = 62`. -/
def FTS_NODES : Nat := 62
def BGS_NODES : Nat := FTS_NODES

/-! ### Signature layout constants (`S = 2982` B, one unused high-node bit) -/

def TOTAL_NODES : Nat := 183
def HI_BYTES    : Nat := 23     -- ceil(183 / 8)

def OFF_R       : Nat := 0
def OFF_NODES   : Nat := 16     -- 183 * 16 = 2928 B -> [16, 2944)
def OFF_HI      : Nat := 2944   -- 23 B -> [2944, 2967)
def OFF_CTR     : Nat := 2967   -- 15 B = 120 bits -> [2967, 2982)
def OFF_CTRS    : Nat := OFF_CTR
def BIT_HI      : Nat := 8 * OFF_HI          -- 23552

/-- Bit offset of each counter inside the 23,984-bit (`2982`-byte) signature:
    - `ctrFts` (`26` b): `[23736, 23762)`
    - `ctrHt 0` (`23` b): `[23762, 23785)`
    - `ctrHt 1` (`23` b): `[23785, 23808)`
    - `ctrHt 2` (`24` b): `[23808, 23832)` (exact bytes `2992..2994`)
    - `ctrHt 3` (`24` b): `[23832, 23856)` (exact bytes `2995..2997`) -/
def BIT_CTR_FTS     : Nat := 23736
def OFF_CTR_FTS_BIT : Nat := BIT_CTR_FTS

def htCtrBitOffset : Nat → Nat
  | 0 => 23762
  | 1 => 23785
  | 2 => 23808
  | 3 => 23832
  | _ => 23856

/-- Starting node index for BGS layer `s` (`s = BGS_R - 1` down to `0` stored bottom-up,
    so layer `s` sits at `(BGS_R - 1 - s) * (BGS_L + 1)`). -/
def bgsLayerSigBase (s : Nat) : Nat := (BGS_R - 1 - s) * (BGS_L + 1)

/-- Starting node index for the `u = 6` layer-0 O-tree auth nodes (`8 * 7 = 56`). -/
def BGS_OTREE_SIG_BASE : Nat := 56

/-- Starting node index in the 183-node signature array for HT layer `l`
(`62 + Σ_{i<l} (htL i + htHeight i)`). -/
def htSigBase : Nat → Nat
  | 0 => 62
  | 1 => 94
  | 2 => 126
  | 3 => 155
  | _ => 183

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

def BGS_OWNER_BLOCKS  : Nat := 1007
def BGS_GRAPH_BLOCKS  : Nat := 515647
def BGS_SIGN_BLOCKS   : Nat := BGS_GRAPH_BLOCKS
def BGS_VERIFY_BLOCKS : Nat := 326
def FTS_VERIFY_BLOCKS : Nat := 327   -- 1 (H_msg) + BGS_VERIFY_BLOCKS

def KEYGEN_BLOCKS     : Nat := 347391
def SIGN_FIXED_BLOCKS : Nat := 3511612
def VERIFY_MAX_BLOCKS : Nat := 2446

theorem keygen_blocks_le : KEYGEN_BLOCKS ≤ BUDGET_KEYGEN := by decide
theorem verify_blocks_le :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_BLOCKS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * S_BYTES := by decide
theorem verify_cycles_limit : C_LIMIT ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE := by decide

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

end ShrincsGolfCandidate.Bgs4
