import ShrincsGolf

/-!
# WCT5-H43 (`M2-3424`) Parameters and Bipartite 128/129-bit Nodes

Wave 4B Mode-2 parameter set for `shrincspl-us`:
- Signature size `S = 3424` bytes (`211` 128-bit node lows + 16 B `R` + 116 bipartite high bits
  + 5 × 23-bit packed `ctr_ht` + 25-bit packed `ctr_fts`, zero wasted bits)
- Verification cycle ceiling `C = 684800 = 200 * S`
- Hypertree: `d = 5`, `H = 43`, heights `[9, 9, 9, 8, 8]` bottom-to-top, Mode-2 WOTS+C
  (`L = 20`, `w = 72`, `htV = [496, 496, 496, 497, 495]`, `wotsOddCount ≤ 12`,
  `w0 < 3 * 72^10`, `w1 < 72^10`, `w2[0] = 0`, `w2 ||| w3 ≠ 0`, `M_WOTS = 8,000,000`)
- Few-time signature: 2-Shape WCT-Forest (`k = 5`, all `h_c = 9`, `g = 39 / 2^19`, `M_FTS = 30,000,000`):
  - Shape A (`j < 2`): `L_c = 4, w_c = 32, V_c = 43, r_b = 14, M_A = 13,724, hiCap = 3`
  - Shape B (`j ≥ 2`): `L_c = 5, w_c = 24, V_c = 35, r_b = 17, M_B = 75,426, hiCap = 4`
- Bipartite internal widths: even chain steps, leaf hashes (`lvl = 0`), even Merkle levels, and `PK`
  are 128-bit (`hi = false`); odd chain steps, odd Merkle levels (`1, 3, 5, 7`), and WCT tree roots
  (`h_c = 9`) are 129-bit; `forestRoot` and HT `childRoot` inputs to `H_wots` are full 256-bit.
-/

namespace ShrincsGolfCandidate.Wct5

open ShrincsGolf

/-! ### Competition objects & layout -/

def S_BYTES : Nat := 3424
def C_LIMIT : Nat := 684800

def LAYOUT_SK  : Nat := 0
def LAYOUT_PK  : Nat := 32
def LAYOUT_MSG : Nat := 48
def LAYOUT_SIG : Nat := 80

def wct5Sizes : Sizes := ⟨S_BYTES⟩
def wct5Layout : Layout :=
  { message := LAYOUT_MSG, secretKey := LAYOUT_SK, publicKey := LAYOUT_PK, signature := LAYOUT_SIG }

/-! ### Hypertree & Mode-2 WOTS+C parameters -/

def D_LAYERS : Nat := 5
def H_TOTAL  : Nat := 43

/-- Height of hypertree layer `l` (bottom-to-top: `[9, 9, 9, 8, 8]`). -/
def htHeight (l : Nat) : Nat := if l < 3 then 9 else 8

/-- Cumulative bit offset of layer `l` inside the 43-bit leaf position `pos`. -/
def htBitOffset : Nat → Nat
  | 0 => 0
  | 1 => 9
  | 2 => 18
  | 3 => 27
  | 4 => 35
  | _ => 43

/-- Tree index at layer `l` for a 43-bit global position `pos`. -/
def htTree (l : Nat) (pos : Nat) : Nat := pos / 2 ^ (htBitOffset l + htHeight l)

/-- Leaf index within layer `l`'s tree for a 43-bit global position `pos`. -/
def htLeaf (l : Nat) (pos : Nat) : Nat := (pos / 2 ^ htBitOffset l) % 2 ^ htHeight l

def HT_L        : Nat := 20
def HT_W        : Nat := 72
def WOTS_MAX_OC : Nat := 12
def M_WOTS      : Nat := 8000000

/-- Per-layer WOTS+C verifier-step sum `V_l`: `[496, 496, 496, 497, 495]`. -/
def htV : Nat → Nat
  | 0 => 496
  | 1 => 496
  | 2 => 496
  | 3 => 497
  | 4 => 495
  | _ => 496

/-- Per-layer HT chain hi-bit budget: `[12, 12, 12, 11, 11]` (sum = 58). -/
def htHiCap (l : Nat) : Nat := if l < 3 then 12 else 11

/-! ### 2-Shape WCT-Forest parameters -/

def WCT_K  : Nat := 5
def WCT_HC : Nat := 9
def WCT_C  : Nat := 512

def WCT_LC_A     : Nat := 4
def WCT_WC_A     : Nat := 32
def WCT_VC_A     : Nat := 43
def WCT_RB_A     : Nat := 14
def WCT_M_A      : Nat := 13724
def WCT_HI_CAP_A : Nat := 3

def WCT_LC_B     : Nat := 5
def WCT_WC_B     : Nat := 24
def WCT_VC_B     : Nat := 35
def WCT_RB_B     : Nat := 17
def WCT_M_B      : Nat := 75426
def WCT_HI_CAP_B : Nat := 4

def wctLc (j : Nat)    : Nat := if j < 2 then WCT_LC_A else WCT_LC_B
def wctWc (j : Nat)    : Nat := if j < 2 then WCT_WC_A else WCT_WC_B
def wctVc (j : Nat)    : Nat := if j < 2 then WCT_VC_A else WCT_VC_B
def wctRb (j : Nat)    : Nat := if j < 2 then WCT_RB_A else WCT_RB_B
def wctM  (j : Nat)    : Nat := if j < 2 then WCT_M_A  else WCT_M_B
def wctHiCap (j : Nat) : Nat := if j < 2 then WCT_HI_CAP_A else WCT_HI_CAP_B

def G_V   : Nat := 19
def G_NUM : Nat := 39
def M_FTS : Nat := 30000000

/-- Number of chains in a leaf (`WCT-A: 4`, `WCT-B: 5`, `HT: 20`). -/
def treeL (isWct : Bool) (layer : Nat) : Nat := if isWct then wctLc layer else HT_L

/-- Maximum chain step index (`WCT-A: 31`, `WCT-B: 23`, `HT: 71`; all odd). -/
def treeMaxStep (isWct : Bool) (layer : Nat) : Nat := if isWct then wctWc layer - 1 else HT_W - 1

/-! ### Signature layout constants (`S = 3424` B, zero wasted bits) -/

def TOTAL_NODES : Nat := 211
def HI_BITS     : Nat := 116

def OFF_R             : Nat := 0
def OFF_NODES         : Nat := 16
def OFF_HI            : Nat := 3392
def OFF_TAIL          : Nat := 3392
def OFF_CTR_HT_BIT    : Nat := 8 * OFF_HI + HI_BITS
def OFF_CTR_FTS_BIT   : Nat := OFF_CTR_HT_BIT + 23 * D_LAYERS
def OFF_CTR_FTS_ALIGN : Nat := 3416

/-- Starting node index in the 211-node signature array for WCT tree `j`. -/
def wctSigBase : Nat → Nat
  | 0 => 0
  | 1 => 13
  | 2 => 26
  | 3 => 40
  | 4 => 54
  | _ => 68

/-- Starting node index in the 211-node signature array for HT layer `l`. -/
def htSigBase : Nat → Nat
  | 0 => 68
  | 1 => 97
  | 2 => 126
  | 3 => 155
  | 4 => 183
  | _ => 211

/-- Starting bit index inside the 116-bit `hiBits` vector for WCT tree `j` odd auth levels `[0..19]`. -/
def wctAuthHiBase (j : Nat) : Nat := 4 * j

/-- Starting bit index inside the 116-bit `hiBits` vector for HT layer `l` odd auth levels `[20..39]`. -/
def htAuthHiBase (l : Nat) : Nat := 20 + 4 * l

/-- Starting bit index inside `hiBits` for WCT tree `j` odd-start chain nodes `[40..57]`. -/
def wctChainHiBase : Nat → Nat
  | 0 => 40
  | 1 => 43
  | 2 => 46
  | 3 => 50
  | 4 => 54
  | _ => 58

/-- Starting bit index inside `hiBits` for HT layer `l` odd-start chain nodes `[58..115]`. -/
def htChainHiBase : Nat → Nat
  | 0 => 58
  | 1 => 70
  | 2 => 82
  | 3 => 94
  | 4 => 105
  | _ => 116

/-! ### Wire tags and circuit sub-kinds -/

def TAG_CIRCUIT : Nat := 0
def TAG_PRF     : Nat := 1
def TAG_PRF_MSG : Nat := 2
def TAG_H_MSG   : Nat := 3
def TAG_H_WOTS  : Nat := 4

def KIND_F_HT        : Nat := 0
def KIND_WOTS_LEAF   : Nat := 1
def KIND_H_HT        : Nat := 2
def KIND_F_WCT       : Nat := 3
def KIND_WCT_LEAF    : Nat := 4
def KIND_H_WCT       : Nat := 5
def KIND_FOREST_ROOT : Nat := 6

/-! ### Compression counts & keygen/verify bounds -/

def KEYGEN_BLOCKS      : Nat := 367871
def SIGN_FIXED_BLOCKS  : Nat := 3260921
def VERIFY_MAX_BLOCKS  : Nat := 2807

theorem keygen_blocks_le : KEYGEN_BLOCKS ≤ BUDGET_KEYGEN := by decide
theorem verify_blocks_le :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_MAX_BLOCKS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * S_BYTES := by decide
theorem verify_cycles_limit : C_LIMIT ≤ S_BYTES * VERIFICATION_CYCLES_PER_BYTE := by decide

/-! ### Bipartite 128/129-bit internal nodes -/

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
def ansNode128 (a : BitVec 256) : Node := seedNode (a.extractLsb' 0 128)
def ansNodeParity (odd : Bool) (a : BitVec 256) : Node :=
  if odd then ansNode a else ansNode128 a

theorem nodeLo_mkNode (lo : BitVec 128) (hi : Bool) : nodeLo (mkNode lo hi) = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [nodeLo, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
  simp [hi']

theorem nodeHi_mkNode (lo : BitVec 128) (hi : Bool) : nodeHi (mkNode lo hi) = hi := by
  simp only [nodeHi, mkNode, BitVec.getLsbD_append]
  simp

theorem nodeLo_seedNode (lo : BitVec 128) : nodeLo (seedNode lo) = lo := nodeLo_mkNode lo false
theorem nodeHi_seedNode (lo : BitVec 128) : nodeHi (seedNode lo) = false := nodeHi_mkNode lo false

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

theorem nodeLo_ansNode (a : BitVec 256) : nodeLo (ansNode a) = a.extractLsb' 0 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [nodeLo, ansNode, hi']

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

theorem nodeLo_ansNode128 (a : BitVec 256) : nodeLo (ansNode128 a) = a.extractLsb' 0 128 :=
  nodeLo_seedNode _

theorem nodeLo0_ansNode128 (a : BitVec 256) : nodeLo0 (ansNode128 a) = a.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [nodeLo0, ansNode128, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    Nat.zero_add]
  simp [hi', show i < 128 by omega]

theorem nodeLo1_ansNode128 (a : BitVec 256) : nodeLo1 (ansNode128 a) = a.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [nodeLo1, ansNode128, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    Nat.zero_add]
  simp [hi', show 64 + i < 128 by omega]

theorem nodeHi_ansNode128 (a : BitVec 256) : nodeHi (ansNode128 a) = false :=
  nodeHi_seedNode _

theorem nodeLo_ansNodeParity (odd : Bool) (a : BitVec 256) :
    nodeLo (ansNodeParity odd a) = a.extractLsb' 0 128 := by
  cases odd <;> simp [ansNodeParity, nodeLo_ansNode, nodeLo_ansNode128]

theorem nodeLo0_ansNodeParity (odd : Bool) (a : BitVec 256) :
    nodeLo0 (ansNodeParity odd a) = a.extractLsb' 0 64 := by
  cases odd <;> simp [ansNodeParity, nodeLo0_ansNode, nodeLo0_ansNode128]

theorem nodeLo1_ansNodeParity (odd : Bool) (a : BitVec 256) :
    nodeLo1 (ansNodeParity odd a) = a.extractLsb' 64 64 := by
  cases odd <;> simp [ansNodeParity, nodeLo1_ansNode, nodeLo1_ansNode128]

theorem nodeHi_ansNodeParity (odd : Bool) (a : BitVec 256) :
    nodeHi (ansNodeParity odd a) = (odd && a.getLsbD 128) := by
  cases odd
  · simp [ansNodeParity, nodeHi_ansNode128]
  · simp [ansNodeParity, nodeHi, ansNode]

theorem nodeHi_ansNodeParity_false (a : BitVec 256) :
    nodeHi (ansNodeParity false a) = false := nodeHi_ansNode128 a

end ShrincsGolfCandidate.Wct5
