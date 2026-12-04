import ShrincsGolf

/-!
# WCT5-H43 heterogeneous (`het_3437`) Parameters and 129-bit Nodes

Mode-0 parameter set for `shrincspl-us`:
- Signature size `S = 3436` bytes (`211` 129-bit nodes + 16 B `R` + a packed 141-bit counter tuple)
- Verification cycle ceiling `C = 687200 = 200 * S`
- Hypertree: `d = 5`, `H = 43`, heights `[9, 9, 9, 8, 8]` bottom-to-top, per-layer Method-B WOTS+C:
  layers 0, 1 use `(L, w, V) = (21, 56, 446)` (11 + 10 base-56 digits in two 64-bit words),
  layers 2..4 use `(20, 72, 508)` (10 + 10 base-72 digits)
- Few-time signature: WCT-Forest (`k = 5`, heights `h_c = [10, 9, 9, 9, 9]`, `L_c = 4`, `w_c = 43`,
  `V_c = 51` verifier steps, `M = 24144` lex codewords, `g_v = 15` zero gate bits + 5× `cw_j < 24144`)
-/

namespace ShrincsGolfCandidate.Wct5

open ShrincsGolf

/-! ### Competition objects & layout -/

def LEGACY_S_BYTES : Nat := 3437
def S_BYTES : Nat := 3436
def C_LIMIT : Nat := 687200

def LAYOUT_SK  : Nat := 0
def LAYOUT_PK  : Nat := 32
def LAYOUT_MSG : Nat := 48
def LAYOUT_SIG : Nat := 80

def wct5Sizes : Sizes := ⟨S_BYTES⟩
def wct5Layout : Layout :=
  { message := LAYOUT_MSG, secretKey := LAYOUT_SK, publicKey := LAYOUT_PK, signature := LAYOUT_SIG }

/-! ### Hypertree & WOTS+C parameters -/

def D_LAYERS : Nat := 5
def H_TOTAL  : Nat := 43

/-- Height of hypertree layer `l` (bottom-to-top: `l = 0, 1, 2` have height 9, `l = 3, 4` have height 8). -/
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

/-- Per-layer WOTS+C parameters: layers 0, 1 use `(L, w, V) = (21, 56, 446)` (11 + 10 base-56
digits in two 64-bit words); layers 2..4 use `(20, 72, 508)` (10 + 10 base-72). -/
def htL (l : Nat) : Nat := if l < 2 then 21 else 20
def htW (l : Nat) : Nat := if l < 2 then 56 else 72
def htV (l : Nat) : Nat := if l < 2 then 446 else 508
def M_WOTS : Nat := 7864320

/-! ### WCT-Forest parameters -/

def WCT_K  : Nat := 5
/-- Height of WCT tree `j` (tree 0 has 1024 leaves, trees 1..4 have 512). -/
def wctHeight (j : Nat) : Nat := if j = 0 then 10 else 9
def WCT_LC : Nat := 4
def WCT_WC : Nat := 43
def WCT_VC : Nat := 51
def WCT_RB : Nat := 15
def WCT_M  : Nat := 24144
def G_V    : Nat := 15
def M_FTS  : Nat := 46006272

/-! ### Signature layout constants -/

def TOTAL_NODES : Nat := 211
def HI_BYTES    : Nat := 27

def OFF_R             : Nat := 0
def OFF_NODES         : Nat := 16
def OFF_HI            : Nat := 3392
def OFF_CTR_FTS_BIT   : Nat := 8 * OFF_HI + TOTAL_NODES
def OFF_CTR_FTS_ALIGN : Nat := 3416
def OFF_CTR_HT        : Nat := 3422

/-- Starting node index in the 211-node signature array for HT layer `l`
(`66 + Σ_{i<l} (htL i + htHeight i)`). -/
def htSigBase : Nat → Nat
  | 0 => 66
  | 1 => 96
  | 2 => 126
  | 3 => 155
  | 4 => 183
  | _ => 211

/-- Starting node index in the 211-node signature array for WCT tree `j`
(`Σ_{i<j} (WCT_LC + wctHeight i)`). -/
def wctSigBase : Nat → Nat
  | 0 => 0
  | 1 => 14
  | 2 => 27
  | 3 => 40
  | 4 => 53
  | _ => 66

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
def SIGN_FIXED_BLOCKS  : Nat := 3204089
def VERIFY_MAX_BLOCKS  : Nat := 2808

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

end ShrincsGolfCandidate.Wct5
