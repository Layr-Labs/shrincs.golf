import ShrincsGolfCandidate.Bgs4.Scheme

/-!
# Bgs4-S1 (`Bgs4_S1_H37_b0_2998`) Circuit DAG, Query Framing, and Planted Overlay

Defines the circuit address space (`Seed`, `Site`, `Label`, `WotsLeaf`) for BGS-CC +
heterogeneous `d = 4, H = 37` Method-B WOTS+C, exact injective query framing (`siteQuery` /
`frame`, `prfFrame`), the 129+127 bit split (`combineSiteAns` / `splitSiteAns`), the planted
circuit overlay (`CircuitVals`, `circuitOverlay`, `AgreesOnCircuit`), honest evaluation
theorems, and deterministic forgery localization (`localize_forgery`, `localize_forgery_eq_honest`).
-/

namespace ShrincsGolfCandidate.Bgs4.Security.Circuit

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme

/-! ### 1. Hypertree / BGS Bit-Layout Arithmetic and Circuit Address Types -/

theorem htHeight_pos (l : Nat) : 0 < htHeight l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htHeight]

theorem htHeight_le_ten (l : Nat) : htHeight l ≤ 10 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htHeight]

theorem htL_pos (l : Nat) : 0 < htL l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

private theorem circuit_htL_le_23 (l : Nat) : htL l ≤ 23 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htL]

private theorem circuit_htW_gt_one (l : Nat) : 1 < htW l := by
  rcases l with _ | _ | _ | _ | n <;> simp [htW]

theorem htW_sub_one_le_79 (l : Nat) : htW l - 1 ≤ 79 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htW]

theorem htTreeBits_le_27 (l : Nat) : htTreeBits l ≤ 27 := by
  rcases l with _ | _ | _ | _ | n <;> simp [htTreeBits]

theorem bgsCap_pos (d : Nat) : 0 < bgsCap d := by
  rcases d with _ | _ | _ | _ | _ | _ | n <;> simp [bgsCap]

private theorem circuit_bgsCap_le_five (d : Nat) : bgsCap d ≤ 5 := by
  rcases d with _ | _ | _ | _ | _ | _ | n <;> simp [bgsCap]

theorem htBitOffset_add_height_add_treeBits (l : Nat) (hl : l < D_LAYERS) :
    htBitOffset l + htHeight l + htTreeBits l = H_TOTAL := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem htBitOffset_succ (l : Nat) (hl : l < 3) :
    htBitOffset (l + 1) = htBitOffset l + htHeight l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

theorem htTreeBits_eq_add (l : Nat) (hl : l < 3) :
    htTreeBits l = htHeight (l + 1) + htTreeBits (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> decide

theorem htTree_lt (l : Nat) (hl : l < D_LAYERS) {pos : Nat} (hpos : pos < 2 ^ H_TOTAL) :
    htTree l pos < 2 ^ htTreeBits l := by
  unfold htTree
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, htBitOffset_add_height_add_treeBits l hl]
  exact hpos

theorem htLeaf_lt (l : Nat) (pos : Nat) : htLeaf l pos < 2 ^ htHeight l :=
  Nat.mod_lt _ (by positivity)

theorem ht_remPos_div (l : Nat) (pos : Nat) :
    (pos / 2 ^ htBitOffset l) / 2 ^ htHeight l = htTree l pos := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl

theorem ht_remPos_mod (l : Nat) (pos : Nat) :
    (pos / 2 ^ htBitOffset l) % 2 ^ htHeight l = htLeaf l pos := rfl

theorem ht_remPos_next (l : Nat) (hl : l < 3) (pos : Nat) :
    htTree l pos = pos / 2 ^ htBitOffset (l + 1) := by
  rw [htTree, htBitOffset_succ l hl]

theorem htTree_mul_add_leaf_eq_div (l : Nat) (pos : Nat) :
    htTree l pos * 2 ^ htHeight l + htLeaf l pos = pos / 2 ^ htBitOffset l := by
  rw [← ht_remPos_div l pos, ← ht_remPos_mod l pos, Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem htTree_zero_mul_add_leaf (pos : Nat) :
    htTree 0 pos * 1024 + htLeaf 0 pos = pos := by
  have h := htTree_mul_add_leaf_eq_div 0 pos
  simpa [htHeight, htBitOffset] using h

theorem htTree_succ_mul_add_leaf (l : Nat) (hl : l < 3) (pos : Nat) :
    htTree (l + 1) pos * 2 ^ htHeight (l + 1) + htLeaf (l + 1) pos = htTree l pos := by
  rw [htTree_mul_add_leaf_eq_div, ht_remPos_next l hl]

theorem htTree_three_eq_zero {pos : Nat} (hpos : pos < 2 ^ H_TOTAL) : htTree 3 pos = 0 := by
  have h := htTree_lt 3 (by decide) hpos
  simp [htTreeBits] at h
  exact h

/-- Sibling node index at the same tree level (`2b ↔ 2b+1`). -/
def siblingIdx (n : Nat) : Nat :=
  if n % 2 = 0 then n + 1 else n - 1

theorem siblingIdx_two_mul (b : Nat) : siblingIdx (2 * b) = 2 * b + 1 := by
  simp [siblingIdx]

theorem siblingIdx_two_mul_add_one (b : Nat) : siblingIdx (2 * b + 1) = 2 * b := by
  simp [siblingIdx]

theorem siblingIdx_lt_pow {n k : Nat} (hk : 1 ≤ k) (hn : n < 2 ^ k) :
    siblingIdx n < 2 ^ k := by
  have heven : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  unfold siblingIdx
  split_ifs with h <;> omega

theorem siblingIdx_div_pow_lt {leaf h lvl : Nat} (hlf : leaf < 2 ^ h) (hlvl : lvl < h) :
    siblingIdx (leaf / 2 ^ lvl) < 2 ^ (h - lvl) := by
  apply siblingIdx_lt_pow (by omega)
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, show lvl + (h - lvl) = h by omega]
  exact hlf

/-- Step-0 PRF seed addresses (`BGS` owner-tree leaves and `HT` WOTS leaves). -/
inductive Seed where
  | bgs (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner leaf : Fin BGS_T)
  | ht (layer : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits layer.val))
      (leaf : Fin (2 ^ htHeight layer.val)) (chain : Fin (htL layer.val))
  deriving DecidableEq

/-- Output addresses of all `TAG_CIRCUIT` hash calls in the `Bgs4` DAG. -/
inductive Site where
  | bgsLeafChain (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner leaf : Fin BGS_T)
      (step : Fin (bgsCap BGS_L))
  | bgsLeaf (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner leaf : Fin BGS_T)
  | bgsEdgeChain (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_T)
      (depth : Fin BGS_L) (nodeIdx : Fin (2 ^ (depth.val + 1))) (step : Fin (bgsCap depth.val))
  | bgsNode (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_T)
      (depth : Fin BGS_L) (nodeIdx : Fin (2 ^ depth.val))
  | bgsMerkle (pos : Fin (2 ^ H_TOTAL)) (h : Fin BGS_U) (idx : Fin (2 ^ (BGS_U - 1 - h.val)))
  | htF (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
      (chain : Fin (htL l.val)) (step : Fin (htW l.val - 1))
  | htLeaf (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
  | htH (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (h : Fin (htHeight l.val))
      (idx : Fin (2 ^ (htHeight l.val - 1 - h.val)))
  deriving DecidableEq

/-- Unified circuit wire label (`inl` = step-0 seed, `inr` = hashed circuit site). -/
abbrev Label := Seed ⊕ Site

/-- Root site of layer-`s` owner tree `(pos, layer, owner)`. -/
def bgsOwnerRootSite (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_T) : Site :=
  .bgsNode pos layer owner ⟨0, by decide⟩ ⟨0, by decide⟩

/-- Top root of the BGS-CC forest at position `pos` (root of `u`-level owner Merkle tree). -/
def forestRootSite (pos : Fin (2 ^ H_TOTAL)) : Site :=
  .bgsMerkle pos ⟨BGS_U - 1, by decide⟩ ⟨0, by decide⟩

/-- The single top public-key circuit site (HT layer 3 tree 0 root). -/
def topRootSite : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨htHeight 3 - 1, by decide⟩ ⟨0, by decide⟩

/-- Layer-`l` hypertree WOTS leaf address. -/
structure WotsLeaf where
  l    : Fin D_LAYERS
  tree : Fin (2 ^ htTreeBits l.val)
  leaf : Fin (2 ^ htHeight l.val)
  deriving DecidableEq

/-- Unique hypertree WOTS leaf at layer `l` visited by global 37-bit position `pos`. -/
def wotsLeafOfPos (l : Fin D_LAYERS) (pos : Fin (2 ^ H_TOTAL)) : WotsLeaf :=
  ⟨l, ⟨htTree l.val pos.val, htTree_lt l.val l.isLt pos.isLt⟩,
      ⟨htLeaf l.val pos.val, htLeaf_lt l.val pos.val⟩⟩

/-- Root site signed by WOTS leaf `w` (`forestRootSite` at layer 0; child HT root at `l + 1`). -/
def honestMsgSite (w : WotsLeaf) : Site :=
  if h0 : w.l.val = 0 then
    forestRootSite ⟨w.tree.val * 1024 + w.leaf.val, by
      have ht := w.tree.isLt
      have hl := w.leaf.isLt
      simp only [h0, htTreeBits, htHeight] at ht hl
      unfold H_TOTAL
      omega⟩
  else
    let prevL : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; omega⟩
    let childIdx := w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
    have hprevTr : childIdx < 2 ^ htTreeBits prevL.val := by
      have htb := htTreeBits_eq_add prevL.val (by dsimp only [prevL]; have := w.l.isLt; unfold D_LAYERS at this; omega)
      have hprevEq : prevL.val + 1 = w.l.val := by dsimp only [prevL]; omega
      rw [htb, hprevEq, pow_add]
      have h1 := w.tree.isLt
      have h2 := w.leaf.isLt
      calc
        w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
          < w.tree.val * 2 ^ htHeight w.l.val + 2 ^ htHeight w.l.val := Nat.add_lt_add_left h2 _
        _ = (w.tree.val + 1) * 2 ^ htHeight w.l.val := by ring
        _ ≤ 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val := Nat.mul_le_mul_right _ h1
        _ = 2 ^ htHeight w.l.val * 2 ^ htTreeBits w.l.val := Nat.mul_comm _ _
    .htH prevL ⟨childIdx, hprevTr⟩
      ⟨htHeight prevL.val - 1, by have := htHeight_pos prevL.val; omega⟩ ⟨0, by simp⟩

theorem honestMsgSite_wotsLeafOfPos_zero (pos : Fin (2 ^ H_TOTAL)) :
    honestMsgSite (wotsLeafOfPos ⟨0, by decide⟩ pos) = forestRootSite pos := by
  unfold honestMsgSite wotsLeafOfPos forestRootSite
  dsimp only [↓reduceDIte]
  exact congrArg (fun p => Site.bgsMerkle p ⟨BGS_U - 1, by decide⟩ ⟨0, by decide⟩)
    (Fin.ext (htTree_zero_mul_add_leaf pos.val))

theorem honestMsgSite_wotsLeafOfPos_succ (l : Nat) (hl : l < 3) (pos : Fin (2 ^ H_TOTAL)) :
    honestMsgSite (wotsLeafOfPos ⟨l + 1, by unfold D_LAYERS; omega⟩ pos) =
      .htH ⟨l, by unfold D_LAYERS; omega⟩ ⟨htTree l pos.val, htTree_lt l (by unfold D_LAYERS; omega) pos.isLt⟩
        ⟨htHeight l - 1, by dsimp only; have := htHeight_pos l; omega⟩ ⟨0, by simp⟩ := by
  unfold honestMsgSite wotsLeafOfPos
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
  congr 1
  exact Fin.ext (htTree_succ_mul_add_leaf l hl pos.val)

/-- Chain label along BGS leaf guard chain (`st = 0` is PRF seed, `st = k + 1` is `bgsLeafChain k`). -/
def bgsLeafLabel (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner leaf : Fin BGS_T)
    (st : Nat) (_hst : st ≤ bgsCap BGS_L) : Label :=
  match st with
  | 0 => .inl (.bgs pos layer owner leaf)
  | k + 1 => .inr (.bgsLeafChain pos layer owner leaf ⟨k, by omega⟩)

/-- Chain label along BGS edge guard chain at depth `depth ∈ 0..5`.
    `st = 0` is `bgsLeaf` (`depth = 5`) or `bgsNode (depth + 1)` (`depth < 5`);
    `st = k + 1` is `bgsEdgeChain depth nodeIdx k`. -/
def bgsEdgeLabel (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_T)
    (depth : Fin BGS_L) (nodeIdx : Fin (2 ^ (depth.val + 1)))
    (st : Nat) (_hst : st ≤ bgsCap depth.val) : Label :=
  match st with
  | 0 =>
    if h5 : depth.val = 5 then
      .inr (.bgsLeaf pos layer owner ⟨nodeIdx.val,
        lt_of_lt_of_eq nodeIdx.isLt (by simp [h5, BGS_T])⟩)
    else
      .inr (.bgsNode pos layer owner ⟨depth.val + 1, by have := depth.isLt; unfold BGS_L at *; omega⟩
        ⟨nodeIdx.val, by
          have := nodeIdx.isLt
          exact this⟩)
  | k + 1 => .inr (.bgsEdgeChain pos layer owner depth nodeIdx ⟨k, by omega⟩)

/-- Chain label along WOTS chain `chain` at HT leaf `(l, tree, leaf)`. -/
def htChainLabel (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (chain : Fin (htL l.val)) (st : Nat) (_hst : st ≤ htW l.val - 1) : Label :=
  match st with
  | 0 => .inl (.ht l tree leaf chain)
  | k + 1 => .inr (.htF l tree leaf chain ⟨k, by omega⟩)

/-- Site at bottom-up level `lvl ∈ 0..BGS_L` inside owner tree `(pos, layer, owner)`. -/
def bgsTreeNodeSite (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_T)
    (lvl idx : Nat) (_hl : lvl ≤ BGS_L) (hi : idx < 2 ^ (BGS_L - lvl)) : Site :=
  match lvl with
  | 0 => .bgsLeaf pos layer owner ⟨idx, by simpa [BGS_T, BGS_L] using hi⟩
  | h + 1 =>
    .bgsNode pos layer owner ⟨BGS_L - 1 - h, by unfold BGS_L; omega⟩
      ⟨idx, lt_of_lt_of_eq hi (congrArg (2 ^ ·) (by dsimp only; unfold BGS_L; omega))⟩

/-- Site at height `lvl ∈ 0..BGS_U` inside the BGS layer-0 owner Merkle tree. -/
def bgsMerkleSite (pos : Fin (2 ^ H_TOTAL)) (lvl idx : Nat) (hl : lvl ≤ BGS_U)
    (hi : idx < 2 ^ (BGS_U - lvl)) : Site :=
  match lvl with
  | 0 => bgsOwnerRootSite pos ⟨0, by decide⟩ ⟨idx, by simpa [BGS_T, BGS_U] using hi⟩
  | h + 1 =>
    .bgsMerkle pos ⟨h, by have : h + 1 ≤ BGS_U := hl; unfold BGS_U at this ⊢; omega⟩
      ⟨idx, lt_of_lt_of_eq hi (congrArg (2 ^ ·) (by dsimp only; unfold BGS_U; omega))⟩

/-- Tree site at bottom-up level `lvl ∈ 0..htHeight l` within HT tree `(l, tree)`. -/
def htTreeLabel (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (lvl idx : Nat)
    (hl : lvl ≤ htHeight l.val) (hi : idx < 2 ^ (htHeight l.val - lvl)) : Site :=
  match lvl with
  | 0 => .htLeaf l tree ⟨idx, by simpa using hi⟩
  | h + 1 =>
    .htH l tree ⟨h, by omega⟩
      ⟨idx, by rwa [show htHeight l.val - 1 - h = htHeight l.val - (h + 1) by omega]⟩

theorem bgsTreeNodeSite_top (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_T) :
    bgsTreeNodeSite pos layer owner BGS_L 0 le_rfl (by simp [BGS_L]) = bgsOwnerRootSite pos layer owner := rfl

theorem bgsMerkleSite_top (pos : Fin (2 ^ H_TOTAL)) :
    bgsMerkleSite pos BGS_U 0 le_rfl (by simp [BGS_U]) = forestRootSite pos := rfl

theorem htTreeLabel_top (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) :
    htTreeLabel l tree (htHeight l.val) 0 le_rfl (by simp) =
      .htH l tree ⟨htHeight l.val - 1, by have := htHeight_pos l.val; omega⟩ ⟨0, by simp⟩ := by
  rcases l with ⟨l, hl⟩
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> rfl

theorem htTreeLabel_topRootSite :
    htTreeLabel ⟨3, by decide⟩ ⟨0, by decide⟩ (htHeight 3) 0 le_rfl (by decide) = topRootSite := rfl

/-! ### 2. DAG Parents, Query Framing, 129+127 Bit Split, and PRF Framing -/

private theorem two_mul_add_one_lt_pow {a m n : Nat} (ha : a < 2 ^ m) (hmn : n = m + 1) :
    2 * a + 1 < 2 ^ n := by
  subst hmn
  rw [pow_succ]
  omega

/-- Exact ordered list of parent wire labels feeding into circuit site `s`. -/
def parents (s : Site) : List Label :=
  match s with
  | .bgsLeafChain pos layer owner leaf step =>
    [bgsLeafLabel pos layer owner leaf step.val (Nat.le_of_lt step.isLt)]
  | .bgsLeaf pos layer owner leaf =>
    let guardEnd := .inr (.bgsLeafChain pos layer owner leaf ⟨bgsCap BGS_L - 1, by decide⟩)
    if h : layer.val + 1 < BGS_R then
      [guardEnd, .inr (bgsOwnerRootSite pos ⟨layer.val + 1, h⟩ leaf)]
    else
      [guardEnd]
  | .bgsEdgeChain pos layer owner depth nodeIdx step =>
    [bgsEdgeLabel pos layer owner depth nodeIdx step.val (by omega)]
  | .bgsNode pos layer owner depth idx =>
    let cap1 : Fin (bgsCap depth.val) := ⟨bgsCap depth.val - 1, by have := bgsCap_pos depth.val; omega⟩
    [.inr (.bgsEdgeChain pos layer owner depth ⟨2 * idx.val,
        Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt rfl)⟩ cap1),
     .inr (.bgsEdgeChain pos layer owner depth ⟨2 * idx.val + 1,
        two_mul_add_one_lt_pow idx.isLt rfl⟩ cap1)]
  | .bgsMerkle pos h idx =>
    [.inr (bgsMerkleSite pos h.val (2 * idx.val) (by omega)
        (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))),
     .inr (bgsMerkleSite pos h.val (2 * idx.val + 1) (by omega)
        (two_mul_add_one_lt_pow idx.isLt (by omega)))]
  | .htF l tree leaf chain step =>
    [htChainLabel l tree leaf chain step.val (by omega)]
  | .htLeaf l tree leaf =>
    (List.finRange (htL l.val)).map fun c => htChainLabel l tree leaf c (htW l.val - 1) le_rfl
  | .htH l tree h idx =>
    [.inr (htTreeLabel l tree h.val (2 * idx.val) (by omega)
        (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))),
     .inr (htTreeLabel l tree h.val (2 * idx.val + 1) (by omega)
        (two_mul_add_one_lt_pow idx.isLt (by omega)))]

@[simp] theorem parents_length_bgsLeafChain (pos layer owner leaf step) :
    (parents (.bgsLeafChain pos layer owner leaf step)).length = 1 := rfl
@[simp] theorem parents_length_bgsEdgeChain (pos layer owner depth nodeIdx step) :
    (parents (.bgsEdgeChain pos layer owner depth nodeIdx step)).length = 1 := rfl
@[simp] theorem parents_length_bgsNode (pos layer owner depth idx) :
    (parents (.bgsNode pos layer owner depth idx)).length = 2 := rfl
@[simp] theorem parents_length_bgsMerkle (pos h idx) :
    (parents (.bgsMerkle pos h idx)).length = 2 := rfl
@[simp] theorem parents_length_htF (l tree leaf chain step) :
    (parents (.htF l tree leaf chain step)).length = 1 := rfl
@[simp] theorem parents_length_htLeaf (l tree leaf) :
    (parents (.htLeaf l tree leaf)).length = htL l.val := by
  simp [parents]
@[simp] theorem parents_length_htH (l tree h idx) :
    (parents (.htH l tree h idx)).length = 2 := rfl

theorem parents_length_bgsLeaf (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner leaf : Fin BGS_T) :
    (parents (.bgsLeaf pos layer owner leaf)).length = if layer.val + 1 < BGS_R then 2 else 1 := by
  unfold parents
  dsimp only
  split_ifs <;> rfl

theorem parents_length_le_23 (s : Site) : (parents s).length ≤ 23 := by
  cases s with
  | bgsLeaf pos layer owner leaf =>
    rw [parents_length_bgsLeaf]; split_ifs <;> decide
  | htLeaf l _ _ => simp only [parents_length_htLeaf]; have := circuit_htL_le_23 l.val; omega
  | _ => simp

/-- Topological DAG depth ensuring `labelDepth u < labelDepth (.inr s)` for every `u ∈ parents s`. -/
def labelDepth : Label → Nat
  | .inl (.bgs _ layer _ _) => (BGS_R - 1 - layer.val) * 60
  | .inl (.ht _ _ _ _) => 0
  | .inr (.bgsLeafChain _ layer _ _ step) => (BGS_R - 1 - layer.val) * 60 + step.val + 1
  | .inr (.bgsLeaf _ layer _ _) => (BGS_R - 1 - layer.val) * 60 + 6
  | .inr (.bgsEdgeChain _ layer _ depth _ step) =>
    (BGS_R - 1 - layer.val) * 60 + 7 + (5 - depth.val) * 7 + step.val
  | .inr (.bgsNode _ layer _ depth _) =>
    (BGS_R - 1 - layer.val) * 60 + 7 + (5 - depth.val) * 7 + 5
  | .inr (.bgsMerkle _ h _) => 500 + h.val
  | .inr (.htF _ _ _ _ step) => step.val + 1
  | .inr (.htLeaf _ _ _) => 80
  | .inr (.htH _ _ h _) => 81 + h.val

theorem labelDepth_bgsLeafLabel (pos layer owner leaf st h) :
    labelDepth (bgsLeafLabel pos layer owner leaf st h) = (BGS_R - 1 - layer.val) * 60 + st := by
  cases st
  · simp [bgsLeafLabel, labelDepth]
  · simp [bgsLeafLabel, labelDepth]; omega

theorem labelDepth_bgsEdgeLabel (pos layer owner depth nodeIdx st h) :
    labelDepth (bgsEdgeLabel pos layer owner depth nodeIdx st h) =
      if st = 0 then
        if depth.val = 5 then (BGS_R - 1 - layer.val) * 60 + 6
        else (BGS_R - 1 - layer.val) * 60 + 7 + (5 - (depth.val + 1)) * 7 + 5
      else (BGS_R - 1 - layer.val) * 60 + 7 + (5 - depth.val) * 7 + (st - 1) := by
  cases st with
  | zero =>
    simp only [↓reduceIte, bgsEdgeLabel]
    split_ifs <;> simp [labelDepth]
  | succ k =>
    simp [bgsEdgeLabel, labelDepth]

theorem labelDepth_bgsMerkleSite (pos lvl idx hl hi) :
    labelDepth (.inr (bgsMerkleSite pos lvl idx hl hi)) =
      if lvl = 0 then (BGS_R - 1) * 60 + 47 else 499 + lvl := by
  cases lvl with
  | zero =>
    simp [bgsMerkleSite, bgsOwnerRootSite, labelDepth]
  | succ k =>
    simp [bgsMerkleSite, labelDepth]; omega

theorem labelDepth_htChainLabel (l tree leaf chain st h) :
    labelDepth (htChainLabel l tree leaf chain st h) = st := by
  cases st <;> rfl

theorem labelDepth_htTreeLabel (l tree lvl idx hl hi) :
    labelDepth (.inr (htTreeLabel l tree lvl idx hl hi)) = 80 + lvl := by
  cases lvl with
  | zero => rfl
  | succ k => simp [htTreeLabel, labelDepth]; omega

theorem labelDepth_parent_lt (s : Site) {u : Label} (hu : u ∈ parents s) :
    labelDepth u < labelDepth (.inr s) := by
  cases s with
  | bgsLeafChain pos layer owner leaf step =>
    simp only [parents, List.mem_singleton] at hu
    subst hu
    rw [labelDepth_bgsLeafLabel]; simp [labelDepth]
  | bgsLeaf pos layer owner leaf =>
    unfold parents at hu
    dsimp only at hu
    split_ifs at hu with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simp [labelDepth, bgsCap, BGS_L]
      · simp only [bgsOwnerRootSite, labelDepth]
        have := layer.isLt
        have hmul : (BGS_R - 1 - (layer.val + 1)) * 60 + 60 = (BGS_R - 1 - layer.val) * 60 := by
          have : BGS_R - 1 - layer.val = (BGS_R - 1 - (layer.val + 1)) + 1 := by unfold BGS_R at *; omega
          rw [this, Nat.add_mul, Nat.one_mul]
        omega
    · simp only [List.mem_singleton] at hu
      subst hu
      simp [labelDepth, bgsCap, BGS_L]
  | bgsEdgeChain pos layer owner depth nodeIdx step =>
    simp only [parents, List.mem_singleton] at hu
    subst hu
    rw [labelDepth_bgsEdgeLabel]
    simp only [labelDepth]
    have hd : depth.val < 6 := depth.isLt
    split_ifs with h0 h5 <;> omega
  | bgsNode pos layer owner depth idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    have hcap := circuit_bgsCap_le_five depth.val
    rcases hu with rfl | rfl <;> (simp [labelDepth]; omega)
  | bgsMerkle pos h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;>
    · rw [labelDepth_bgsMerkleSite]; simp only [labelDepth, BGS_R]
      split_ifs <;> omega
  | htF l tree leaf chain step =>
    simp only [parents, List.mem_singleton] at hu
    subst hu
    rw [labelDepth_htChainLabel]; simp [labelDepth]
  | htLeaf l tree leaf =>
    simp only [parents, List.mem_map] at hu
    rcases hu with ⟨c, _, rfl⟩
    have := htW_sub_one_le_79 l.val
    rw [labelDepth_htChainLabel]; simp [labelDepth]; omega
  | htH l tree h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> (rw [labelDepth_htTreeLabel]; simp [labelDepth])

/-- Construct the exact wire `Query` for circuit site `s` on input nodes `xs`. -/
def siteQuery (s : Site) (xs : List Node) : Query :=
  match s with
  | .bgsLeafChain pos layer owner leaf step =>
    wireBgsGuard pos.val 0 layer.val owner.val BGS_L leaf.val step.val (xs.getD 0 0)
  | .bgsLeaf pos layer owner leaf =>
    if layer.val + 1 < BGS_R then
      wireBgsLeaf pos.val 0 layer.val owner.val leaf.val (xs.getD 0 0) (some (xs.getD 1 0))
    else
      wireBgsLeaf pos.val 0 layer.val owner.val leaf.val (xs.getD 0 0) none
  | .bgsEdgeChain pos layer owner depth nodeIdx step =>
    wireBgsGuard pos.val 0 layer.val owner.val depth.val nodeIdx.val step.val (xs.getD 0 0)
  | .bgsNode pos layer owner depth idx =>
    wireBgsNode pos.val 0 layer.val owner.val depth.val idx.val (xs.getD 0 0) (xs.getD 1 0)
  | .bgsMerkle pos h idx =>
    wireBgsMerkle pos.val 0 h.val idx.val (xs.getD 0 0) (xs.getD 1 0)
  | .htF l tree leaf chain step =>
    wireF l.val tree.val leaf.val chain.val step.val (xs.getD 0 0)
  | .htLeaf l tree leaf =>
    wireWotsLeaf l.val tree.val leaf.val xs
  | .htH l tree h idx =>
    wireH l.val tree.val idx.val h.val (xs.getD 0 0) (xs.getD 1 0)

theorem queryTag_siteQuery (s : Site) (xs : List Node) :
    queryTag (siteQuery s xs) = TAG_CIRCUIT := by
  cases s with
  | bgsLeaf pos layer owner leaf =>
    unfold siteQuery
    dsimp only
    split_ifs <;> simp only [wireBgsLeaf, queryTag_wireCircuit]
  | _ =>
    simp only [siteQuery, wireBgsGuard, wireBgsNode, wireBgsMerkle, wireF, wireWotsLeaf, wireH,
      queryTag_wireCircuit]

/-- Extract `n` 129-bit nodes from payload words `2..2+2n-1` of `q` using high-bit mask `hiMask`. -/
def extractNodes (q : Query) (hiMask n : Nat) : List Node :=
  (List.range n).map fun i =>
    mkNodeWords (unpackWord q.2 (2 + 2 * i)) (unpackWord q.2 (2 + 2 * i + 1))
      (decide ((hiMask / 2 ^ i) % 2 = 1))

@[simp] theorem extractNodes_length (q : Query) (hiMask n : Nat) :
    (extractNodes q hiMask n).length = n := by
  simp [extractNodes]

/-- Helper for `frame` taking already-extracted uniform header fields. -/
def frameFromFields (q : Query) (kind layer word1 idx1 idx2 step hiMask : Nat) :
    Option (Site × List Node) :=
  let cand : Option (Site × List Node) :=
    if kind = KIND_F_HT then
      if hl : layer < D_LAYERS then
        if htr : word1 < 2 ^ htTreeBits layer then
          if hlf : idx1 < 2 ^ htHeight layer then
            if hch : idx2 < htL layer then
              if hst : step < htW layer - 1 then
                some (.htF ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx1, hlf⟩ ⟨idx2, hch⟩ ⟨step, hst⟩,
                      extractNodes q hiMask 1)
              else none
            else none
          else none
        else none
      else none
    else if kind = KIND_WOTS_LEAF then
      if hl : layer < D_LAYERS then
        if htr : word1 < 2 ^ htTreeBits layer then
          if hlf : idx1 < 2 ^ htHeight layer then
            some (.htLeaf ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx1, hlf⟩, extractNodes q hiMask (htL layer))
          else none
        else none
      else none
    else if kind = KIND_H_HT then
      if hl : layer < D_LAYERS then
        if htr : word1 < 2 ^ htTreeBits layer then
          if hh : idx2 < htHeight layer then
            if hidx : idx1 < 2 ^ (htHeight layer - 1 - idx2) then
              some (.htH ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx2, hh⟩ ⟨idx1, hidx⟩,
                    extractNodes q hiMask 2)
            else none
          else none
        else none
      else none
    else if kind = KIND_BGS_GUARD then
      let pos := word1 % 2 ^ 40
      let bkt := (word1 / 2 ^ 40) % 2 ^ 8
      let owner := word1 / 2 ^ 48
      if hlay : layer < BGS_R then
        if hpos : pos < 2 ^ H_TOTAL then
          if _hbkt : bkt = 0 then
            if hown : owner < BGS_T then
              if _hd6 : idx2 = BGS_L then
                if hlf : idx1 < BGS_T then
                  if hst : step < bgsCap BGS_L then
                    some (.bgsLeafChain ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨idx1, hlf⟩ ⟨step, hst⟩,
                          extractNodes q hiMask 1)
                  else none
                else none
              else if hd : idx2 < BGS_L then
                if hni : idx1 < 2 ^ (idx2 + 1) then
                  if hst : step < bgsCap idx2 then
                    some (.bgsEdgeChain ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨idx2, hd⟩ ⟨idx1, hni⟩ ⟨step, hst⟩,
                          extractNodes q hiMask 1)
                  else none
                else none
              else none
            else none
          else none
        else none
      else none
    else if kind = KIND_BGS_LEAF then
      let pos := word1 % 2 ^ 40
      let bkt := (word1 / 2 ^ 40) % 2 ^ 8
      let owner := word1 / 2 ^ 48
      if hlay : layer < BGS_R then
        if hpos : pos < 2 ^ H_TOTAL then
          if _hbkt : bkt = 0 then
            if hown : owner < BGS_T then
              if hlf : idx1 < BGS_T then
                let n := if layer + 1 < BGS_R then 2 else 1
                some (.bgsLeaf ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨idx1, hlf⟩,
                      extractNodes q hiMask n)
              else none
            else none
          else none
        else none
      else none
    else if kind = KIND_BGS_NODE then
      let pos := word1 % 2 ^ 40
      let bkt := (word1 / 2 ^ 40) % 2 ^ 8
      let owner := word1 / 2 ^ 48
      if hlay : layer < BGS_R then
        if hpos : pos < 2 ^ H_TOTAL then
          if _hbkt : bkt = 0 then
            if hown : owner < BGS_T then
              if hd : idx2 < BGS_L then
                if hni : idx1 < 2 ^ idx2 then
                  some (.bgsNode ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨idx2, hd⟩ ⟨idx1, hni⟩,
                        extractNodes q hiMask 2)
                else none
              else none
            else none
          else none
        else none
      else none
    else if kind = KIND_BGS_MERKLE then
      let pos := word1 % 2 ^ 40
      let bkt := (word1 / 2 ^ 40) % 2 ^ 8
      let owner := word1 / 2 ^ 48
      if hpos : pos < 2 ^ H_TOTAL then
        if _hbkt : bkt = 0 then
          if _hown : owner = 0 then
            if hh : idx2 < BGS_U then
              if hidx : idx1 < 2 ^ (BGS_U - 1 - idx2) then
                some (.bgsMerkle ⟨pos, hpos⟩ ⟨idx2, hh⟩ ⟨idx1, hidx⟩, extractNodes q hiMask 2)
              else none
            else none
          else none
        else none
      else none
    else none
  match cand with
  | none => none
  | some (s, xs) =>
    if q = siteQuery s xs ∧ xs.length = (parents s).length then some (s, xs) else none

/-- Decidable inverse of `siteQuery`: recovers `(s, xs)` from any valid circuit query `q`. -/
def frame (q : Query) : Option (Site × List Node) :=
  let w0 := (unpackWord q.2 0).toNat
  let w1 := (unpackWord q.2 1).toNat
  frameFromFields q ((w0 / 2 ^ 8) % 16) ((w0 / 2 ^ 12) % 16) w1
    ((w0 / 2 ^ 16) % 4096) ((w0 / 2 ^ 28) % 32) ((w0 / 2 ^ 33) % 128) ((w0 / 2 ^ 40) % 2 ^ 24)

theorem siteQuery_of_frame {q : Query} {s : Site} {xs : List Node}
    (hf : frame q = some (s, xs)) :
    q = siteQuery s xs ∧ xs.length = (parents s).length := by
  unfold frame frameFromFields at hf
  dsimp only at hf
  split at hf
  · cases hf
  · split_ifs at hf with hcond
    injection hf with hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact hcond

theorem queryTag_eq_zero_of_frame {q : Query} {s : Site} {xs : List Node}
    (hf : frame q = some (s, xs)) :
    queryTag q = TAG_CIRCUIT := by
  rw [(siteQuery_of_frame hf).1]
  exact queryTag_siteQuery s xs

private theorem wireCircuit_word0 (b : Nat) (hb : 1 ≤ b) (k l t i j s : Nat) (ns : List Node) :
    unpackWord (wireCircuit b hb k l t i j s ns).2 0 = packHdr0 TAG_CIRCUIT k l i j s (hiMaskOf ns) := by
  rw [wireCircuit, query_word b hb _ (by omega)]; rfl

private theorem wireCircuit_word1 (b : Nat) (hb : 1 ≤ b) (k l t i j s : Nat) (ns : List Node) :
    unpackWord (wireCircuit b hb k l t i j s ns).2 1 = BitVec.ofNat 64 t := by
  rw [wireCircuit, query_word b hb _ (by omega)]; rfl

private theorem packHdr0_fields_extract (t k l i j s h : Nat)
    (ht : t < 256) (hk : k < 16) (hl : l < 16) (hi : i < 4096)
    (hj : j < 32) (hs : s < 128) (hh : h < 2 ^ 24) :
    let w := (packHdr0 t k l i j s h).toNat
    (w / 2 ^ 8) % 16 = k ∧
    (w / 2 ^ 12) % 16 = l ∧
    (w / 2 ^ 16) % 4096 = i ∧
    (w / 2 ^ 28) % 32 = j ∧
    (w / 2 ^ 33) % 128 = s ∧
    (w / 2 ^ 40) % 2 ^ 24 = h := by
  dsimp only
  have hw : (packHdr0 t k l i j s h).toNat =
      t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 33 + h * 2 ^ 40 := by
    simp only [packHdr0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hh]
    have hlt : t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 33 + h * 2 ^ 40 < 2 ^ 64 := by
      have hle : t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 33 + h * 2 ^ 40 ≤
          255 + 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 + 127 * 2 ^ 33 + (2 ^ 24 - 1) * 2 ^ 40 := by
        gcongr <;> omega
      exact lt_of_le_of_lt hle (by norm_num)
    exact Nat.mod_eq_of_lt hlt
  rw [hw]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem hiMaskOf_lt_24 {ns : List Node} (hlen : ns.length ≤ 24) :
    hiMaskOf ns < 2 ^ 24 := by
  have aux : ∀ (l : List Node) (base acc : Nat),
      acc < 2 ^ base →
      (l.zipIdx base).foldl (fun a (nd, i) => a + nodeHiBit nd * 2 ^ i) acc < 2 ^ (base + l.length) := by
    intro l
    induction l with
    | nil => intro base acc hacc; simpa using hacc
    | cons x xs ih =>
      intro base acc hacc
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      have hb : nodeHiBit x * 2 ^ base ≤ 2 ^ base := by unfold nodeHiBit; split <;> simp
      have hstep : acc + nodeHiBit x * 2 ^ base < 2 ^ (base + 1) := by rw [pow_succ]; omega
      have := ih (base + 1) (acc + nodeHiBit x * 2 ^ base) hstep
      rwa [show base + 1 + xs.length = base + (xs.length + 1) by omega] at this
  have hlt : hiMaskOf ns < 2 ^ ns.length := by
    unfold hiMaskOf; simpa using aux ns 0 0 (by norm_num)
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hlen)

private theorem bgsWord1_of_fields {pos owner : Nat} (hpos : pos < 2 ^ H_TOTAL) (hown : owner < BGS_T) :
    bgsWord1 pos 0 owner < 2 ^ 64 ∧
    (bgsWord1 pos 0 owner) % 2 ^ 40 = pos ∧
    ((bgsWord1 pos 0 owner) / 2 ^ 40) % 2 ^ 8 = 0 ∧
    (bgsWord1 pos 0 owner) / 2 ^ 48 = owner := by
  have hp40 : pos < 1099511627776 := lt_of_lt_of_le hpos (by norm_num [H_TOTAL])
  have ho64 : owner < 65536 := lt_of_lt_of_le hown (by norm_num [BGS_T])
  have hbw : bgsWord1 pos 0 owner = pos + owner * 2 ^ 48 := by
    simp [bgsWord1, Nat.mod_eq_of_lt hp40, Nat.mod_eq_of_lt ho64]
  refine ⟨bgsWord1_lt pos 0 owner, ?_, ?_, ?_⟩ <;> rw [hbw] <;> omega

private theorem extractNodes_wireCircuit (b : Nat) (hb : 1 ≤ b)
    (k l t i j s : Nat) (ns : List Node) (hnb : 2 + 2 * ns.length ≤ 8 * b) :
    extractNodes (wireCircuit b hb k l t i j s ns) (hiMaskOf ns) ns.length = ns := by
  apply List.ext_getElem
  · simp [extractNodes]
  · intro idx h1 h2
    simp only [extractNodes, List.getElem_map, List.getElem_range]
    have hlo0 : unpackWord (wireCircuit b hb k l t i j s ns).2 (2 + 2 * idx) = nodeLo0 ns[idx] := by
      rw [wireCircuit, query_word b hb _ (by omega)]
      simp only [show 2 + 2 * idx ≠ 0 by omega, show 2 + 2 * idx ≠ 1 by omega, ite_false,
        nodesPayloadWord, show 2 + 2 * idx - 2 = 2 * idx by omega,
        show 2 * idx / 2 = idx by omega, show 2 * idx % 2 = 0 by omega, ite_true,
        List.getElem?_eq_getElem h2]
    have hlo1 : unpackWord (wireCircuit b hb k l t i j s ns).2 (2 + 2 * idx + 1) = nodeLo1 ns[idx] := by
      rw [wireCircuit, query_word b hb _ (by omega)]
      simp only [show 2 + 2 * idx + 1 ≠ 0 by omega, show 2 + 2 * idx + 1 ≠ 1 by omega, ite_false,
        nodesPayloadWord, show 2 + 2 * idx + 1 - 2 = 2 * idx + 1 by omega,
        show (2 * idx + 1) / 2 = idx by omega, show (2 * idx + 1) % 2 = 1 by omega,
        Nat.one_ne_zero, ite_false, List.getElem?_eq_getElem h2]
    have hhi : decide ((hiMaskOf ns / 2 ^ idx) % 2 = 1) = nodeHi ns[idx] := by
      rw [hiMaskOf_bit ns h2]
      unfold nodeHiBit
      cases nodeHi ns[idx] <;> decide
    rw [hlo0, hlo1, hhi, mkNodeWords_eta]

theorem frame_siteQuery (s : Site) (xs : List Node) (hlen : xs.length = (parents s).length) :
    frame (siteQuery s xs) = some (s, xs) := by
  cases s with
  | bgsLeafChain pos layer owner leaf step =>
    simp only [parents_length_bgsLeafChain] at hlen
    rcases List.length_eq_one_iff.mp hlen with ⟨x, rfl⟩
    generalize hq_def : siteQuery (.bgsLeafChain pos layer owner leaf step) [x] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_BGS_GUARD layer.val (bgsWord1 pos.val 0 owner.val)
        leaf.val BGS_L step.val [x] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer.val leaf.val BGS_L step.val (hiMaskOf [x]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have hbw := bgsWord1_of_fields pos.isLt owner.isLt
    have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 owner.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hbw.1
    have hlay16 : layer.val < 16 := lt_trans layer.isLt (by decide)
    have hlf4096 : leaf.val < 4096 := lt_trans leaf.isLt (by decide)
    have hst128 : step.val < 128 := lt_of_lt_of_le step.isLt (le_trans (circuit_bgsCap_le_five _) (by decide))
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_GUARD layer.val leaf.val BGS_L step.val (hiMaskOf [x])
      (by decide) (by decide) hlay16 hlf4096 (by decide) hst128 (hiMaskOf_lt_24 (ns := [x]) (by simp))
    have hns : extractNodes q (hiMaskOf [x]) 1 = [x] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    have hst' : step.val < bgsCap 6 := step.isLt
    simp only [hns, hbw.2.1, hbw.2.2.1, hbw.2.2.2,
      KIND_BGS_GUARD, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, BGS_L,
      show ¬ (3 = 0) by decide, show ¬ (3 = 1) by decide, show ¬ (3 = 2) by decide,
      layer.isLt, pos.isLt, owner.isLt, leaf.isLt, hst',
      ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩
  | bgsLeaf pos layer owner leaf =>
    rw [parents_length_bgsLeaf] at hlen
    have hbw := bgsWord1_of_fields pos.isLt owner.isLt
    have hlay16 : layer.val < 16 := lt_trans layer.isLt (by decide)
    have hlf4096 : leaf.val < 4096 := lt_trans leaf.isLt (by decide)
    by_cases hlast : layer.val + 1 < BGS_R
    · simp only [hlast, ↓reduceIte] at hlen
      rcases List.length_eq_two.mp hlen with ⟨x0, x1, rfl⟩
      generalize hq_def : siteQuery (.bgsLeaf pos layer owner leaf) [x0, x1] = q
      have hsq : q = wireCircuit 1 (by decide) KIND_BGS_LEAF layer.val (bgsWord1 pos.val 0 owner.val)
          leaf.val 0 0 [x0, x1] := by
        rw [← hq_def]; simp [siteQuery, hlast, wireBgsLeaf]
      have hw0 : unpackWord q.2 0 =
          packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer.val leaf.val 0 0 (hiMaskOf [x0, x1]) := by
        rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
      have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 owner.val := by
        rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hbw.1
      have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_LEAF layer.val leaf.val 0 0 (hiMaskOf [x0, x1])
        (by decide) (by decide) hlay16 hlf4096 (by decide) (by decide) (hiMaskOf_lt_24 (ns := [x0, x1]) (by simp))
      have hns : extractNodes q (hiMaskOf [x0, x1]) 2 = [x0, x1] := by
        rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x0, x1] (by simp)
      unfold frame
      dsimp only at hf ⊢
      rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
      unfold frameFromFields
      simp only [hlast, hns, hbw.2.1, hbw.2.2.1, hbw.2.2.2,
        KIND_BGS_LEAF, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, KIND_BGS_GUARD,
        show ¬ (4 = 0) by decide, show ¬ (4 = 1) by decide, show ¬ (4 = 2) by decide,
        show ¬ (4 = 3) by decide,
        layer.isLt, pos.isLt, owner.isLt, leaf.isLt,
        ↓reduceIte, ↓reduceDIte, Fin.eta]
      exact if_pos ⟨hq_def.symm, by simp [parents_length_bgsLeaf, hlast]⟩
    · simp only [hlast, ↓reduceIte] at hlen
      rcases List.length_eq_one_iff.mp hlen with ⟨x0, rfl⟩
      generalize hq_def : siteQuery (.bgsLeaf pos layer owner leaf) [x0] = q
      have hsq : q = wireCircuit 1 (by decide) KIND_BGS_LEAF layer.val (bgsWord1 pos.val 0 owner.val)
          leaf.val 0 0 [x0] := by
        rw [← hq_def]; simp [siteQuery, hlast, wireBgsLeaf]
      have hw0 : unpackWord q.2 0 =
          packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer.val leaf.val 0 0 (hiMaskOf [x0]) := by
        rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
      have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 owner.val := by
        rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hbw.1
      have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_LEAF layer.val leaf.val 0 0 (hiMaskOf [x0])
        (by decide) (by decide) hlay16 hlf4096 (by decide) (by decide) (hiMaskOf_lt_24 (ns := [x0]) (by simp))
      have hns : extractNodes q (hiMaskOf [x0]) 1 = [x0] := by
        rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x0] (by simp)
      unfold frame
      dsimp only at hf ⊢
      rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
      unfold frameFromFields
      simp only [hlast, hns, hbw.2.1, hbw.2.2.1, hbw.2.2.2,
        KIND_BGS_LEAF, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, KIND_BGS_GUARD,
        show ¬ (4 = 0) by decide, show ¬ (4 = 1) by decide, show ¬ (4 = 2) by decide,
        show ¬ (4 = 3) by decide,
        layer.isLt, pos.isLt, owner.isLt, leaf.isLt,
        ↓reduceIte, ↓reduceDIte, Fin.eta]
      exact if_pos ⟨hq_def.symm, by simp [parents_length_bgsLeaf, hlast]⟩
  | bgsEdgeChain pos layer owner depth nodeIdx step =>
    simp only [parents_length_bgsEdgeChain] at hlen
    rcases List.length_eq_one_iff.mp hlen with ⟨x, rfl⟩
    generalize hq_def : siteQuery (.bgsEdgeChain pos layer owner depth nodeIdx step) [x] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_BGS_GUARD layer.val (bgsWord1 pos.val 0 owner.val)
        nodeIdx.val depth.val step.val [x] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer.val nodeIdx.val depth.val step.val (hiMaskOf [x]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have hbw := bgsWord1_of_fields pos.isLt owner.isLt
    have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 owner.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hbw.1
    have hlay16 : layer.val < 16 := lt_trans layer.isLt (by decide)
    have hdne : depth.val ≠ BGS_L := by have := depth.isLt; unfold BGS_L at *; omega
    have hni4096 : nodeIdx.val < 4096 := by
      have h1 := nodeIdx.isLt
      have h2 := depth.isLt
      have h3 : depth.val + 1 ≤ 6 := by unfold BGS_L at h2; omega
      exact lt_of_lt_of_le h1 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h3) (by decide))
    have hd32 : depth.val < 32 := lt_trans depth.isLt (by decide)
    have hst128 : step.val < 128 := lt_of_lt_of_le step.isLt (le_trans (circuit_bgsCap_le_five _) (by decide))
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_GUARD layer.val nodeIdx.val depth.val step.val (hiMaskOf [x])
      (by decide) (by decide) hlay16 hni4096 hd32 hst128 (hiMaskOf_lt_24 (ns := [x]) (by simp))
    have hns : extractNodes q (hiMaskOf [x]) 1 = [x] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, hbw.2.1, hbw.2.2.1, hbw.2.2.2, hdne,
      KIND_BGS_GUARD, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT,
      show ¬ (3 = 0) by decide, show ¬ (3 = 1) by decide, show ¬ (3 = 2) by decide,
      layer.isLt, pos.isLt, owner.isLt, depth.isLt, nodeIdx.isLt, step.isLt,
      ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩
  | bgsNode pos layer owner depth idx =>
    simp only [parents_length_bgsNode] at hlen
    rcases List.length_eq_two.mp hlen with ⟨x0, x1, rfl⟩
    generalize hq_def : siteQuery (.bgsNode pos layer owner depth idx) [x0, x1] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_BGS_NODE layer.val (bgsWord1 pos.val 0 owner.val)
        idx.val depth.val 0 [x0, x1] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_BGS_NODE layer.val idx.val depth.val 0 (hiMaskOf [x0, x1]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have hbw := bgsWord1_of_fields pos.isLt owner.isLt
    have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 owner.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hbw.1
    have hlay16 : layer.val < 16 := lt_trans layer.isLt (by decide)
    have hidx4096 : idx.val < 4096 := by
      have h1 := idx.isLt
      have h2 : depth.val ≤ 6 := by have := depth.isLt; unfold BGS_L at *; omega
      exact lt_of_lt_of_le h1 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h2) (by decide))
    have hd32 : depth.val < 32 := lt_trans depth.isLt (by decide)
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_NODE layer.val idx.val depth.val 0 (hiMaskOf [x0, x1])
      (by decide) (by decide) hlay16 hidx4096 hd32 (by decide) (hiMaskOf_lt_24 (ns := [x0, x1]) (by simp))
    have hns : extractNodes q (hiMaskOf [x0, x1]) 2 = [x0, x1] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x0, x1] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, hbw.2.1, hbw.2.2.1, hbw.2.2.2,
      KIND_BGS_NODE, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, KIND_BGS_GUARD, KIND_BGS_LEAF,
      show ¬ (5 = 0) by decide, show ¬ (5 = 1) by decide, show ¬ (5 = 2) by decide,
      show ¬ (5 = 3) by decide, show ¬ (5 = 4) by decide,
      layer.isLt, pos.isLt, owner.isLt, depth.isLt, idx.isLt,
      ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩
  | bgsMerkle pos h idx =>
    simp only [parents_length_bgsMerkle] at hlen
    rcases List.length_eq_two.mp hlen with ⟨x0, x1, rfl⟩
    generalize hq_def : siteQuery (.bgsMerkle pos h idx) [x0, x1] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_BGS_MERKLE 0 (bgsWord1 pos.val 0 0)
        idx.val h.val 0 [x0, x1] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_BGS_MERKLE 0 idx.val h.val 0 (hiMaskOf [x0, x1]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have hbw := bgsWord1_of_fields pos.isLt (by decide : 0 < BGS_T)
    have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 0 := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hbw.1
    have hidx4096 : idx.val < 4096 := by
      have h1 := idx.isLt
      have h2 : BGS_U - 1 - h.val ≤ 6 := by unfold BGS_U; omega
      exact lt_of_lt_of_le h1 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h2) (by decide))
    have hh32 : h.val < 32 := lt_trans h.isLt (by decide)
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_BGS_MERKLE 0 idx.val h.val 0 (hiMaskOf [x0, x1])
      (by decide) (by decide) (by decide) hidx4096 hh32 (by decide) (hiMaskOf_lt_24 (ns := [x0, x1]) (by simp))
    have hns : extractNodes q (hiMaskOf [x0, x1]) 2 = [x0, x1] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x0, x1] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, hbw.2.1, hbw.2.2.1, hbw.2.2.2,
      KIND_BGS_MERKLE, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, KIND_BGS_GUARD, KIND_BGS_LEAF, KIND_BGS_NODE,
      show ¬ (6 = 0) by decide, show ¬ (6 = 1) by decide, show ¬ (6 = 2) by decide,
      show ¬ (6 = 3) by decide, show ¬ (6 = 4) by decide, show ¬ (6 = 5) by decide,
      pos.isLt, h.isLt, idx.isLt,
      ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩
  | htF l tree leaf chain step =>
    simp only [parents_length_htF] at hlen
    rcases List.length_eq_one_iff.mp hlen with ⟨x, rfl⟩
    generalize hq_def : siteQuery (.htF l tree leaf chain step) [x] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_F_HT l.val tree.val leaf.val chain.val step.val [x] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_F_HT l.val leaf.val chain.val step.val (hiMaskOf [x]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have htr64 : tree.val < 2 ^ 64 :=
      lt_of_lt_of_le tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 l.val) (by decide)))
    have hw1 : (unpackWord q.2 1).toNat = tree.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt htr64
    have hl16 : l.val < 16 := lt_trans l.isLt (by decide)
    have hlf4096 : leaf.val < 4096 :=
      lt_of_lt_of_le leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
    have hch32 : chain.val < 32 := by have := chain.isLt; have := circuit_htL_le_23 l.val; omega
    have hst128 : step.val < 128 := by have := step.isLt; have := htW_sub_one_le_79 l.val; omega
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_F_HT l.val leaf.val chain.val step.val (hiMaskOf [x])
      (by decide) (by decide) hl16 hlf4096 hch32 hst128 (hiMaskOf_lt_24 (ns := [x]) (by simp))
    have hns : extractNodes q (hiMaskOf [x]) 1 = [x] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, KIND_F_HT, l.isLt, tree.isLt, leaf.isLt, chain.isLt, step.isLt,
      ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩
  | htLeaf l tree leaf =>
    simp only [parents_length_htLeaf] at hlen
    generalize hq_def : siteQuery (.htLeaf l tree leaf) xs = q
    have hsq : q = wireCircuit 6 (by decide) KIND_WOTS_LEAF l.val tree.val leaf.val 0 0 xs := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF l.val leaf.val 0 0 (hiMaskOf xs) := by
      rw [hsq]; exact wireCircuit_word0 6 (by decide) _ _ _ _ _ _ _
    have htr64 : tree.val < 2 ^ 64 :=
      lt_of_lt_of_le tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 l.val) (by decide)))
    have hw1 : (unpackWord q.2 1).toNat = tree.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt htr64
    have hl16 : l.val < 16 := lt_trans l.isLt (by decide)
    have hlf4096 : leaf.val < 4096 :=
      lt_of_lt_of_le leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
    have hxs24 : xs.length ≤ 24 := by rw [hlen]; have := circuit_htL_le_23 l.val; omega
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_WOTS_LEAF l.val leaf.val 0 0 (hiMaskOf xs)
      (by decide) (by decide) hl16 hlf4096 (by decide) (by decide) (hiMaskOf_lt_24 hxs24)
    have hns : extractNodes q (hiMaskOf xs) (htL l.val) = xs := by
      rw [hsq]
      have h := extractNodes_wireCircuit 6 (by decide) KIND_WOTS_LEAF l.val tree.val leaf.val 0 0 xs
        (by rw [hlen]; have := circuit_htL_le_23 l.val; omega)
      rwa [hlen] at h
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, KIND_WOTS_LEAF, KIND_F_HT, show ¬ (1 = 0) by decide,
      l.isLt, tree.isLt, leaf.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, by rw [hlen, parents_length_htLeaf]⟩
  | htH l tree h idx =>
    simp only [parents_length_htH] at hlen
    rcases List.length_eq_two.mp hlen with ⟨x0, x1, rfl⟩
    generalize hq_def : siteQuery (.htH l tree h idx) [x0, x1] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_H_HT l.val tree.val idx.val h.val 0 [x0, x1] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_H_HT l.val idx.val h.val 0 (hiMaskOf [x0, x1]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have htr64 : tree.val < 2 ^ 64 :=
      lt_of_lt_of_le tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 l.val) (by decide)))
    have hw1 : (unpackWord q.2 1).toNat = tree.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt htr64
    have hl16 : l.val < 16 := lt_trans l.isLt (by decide)
    have hidx4096 : idx.val < 4096 := by
      have h1 := idx.isLt
      have h2 := htHeight_le_ten l.val
      have h3 : htHeight l.val - 1 - h.val ≤ 10 := by omega
      exact lt_of_lt_of_le h1 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h3) (by decide))
    have hh32 : h.val < 32 := by have := h.isLt; have := htHeight_le_ten l.val; omega
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_H_HT l.val idx.val h.val 0 (hiMaskOf [x0, x1])
      (by decide) (by decide) hl16 hidx4096 hh32 (by decide) (hiMaskOf_lt_24 (ns := [x0, x1]) (by simp))
    have hns : extractNodes q (hiMaskOf [x0, x1]) 2 = [x0, x1] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x0, x1] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, KIND_H_HT, KIND_F_HT, KIND_WOTS_LEAF, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide,
      l.isLt, tree.isLt, h.isLt, idx.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩

theorem siteQuery_inj {s1 s2 : Site} {xs1 xs2 : List Node}
    (h1 : xs1.length = (parents s1).length) (h2 : xs2.length = (parents s2).length)
    (heq : siteQuery s1 xs1 = siteQuery s2 xs2) :
    s1 = s2 ∧ xs1 = xs2 := by
  have h := frame_siteQuery s1 xs1 h1
  rw [heq, frame_siteQuery s2 xs2 h2] at h
  injection h with hp
  exact Prod.mk.inj hp.symm

/-! ### 129+127 Bit Split for Circuit Oracle Answers -/

/-- Pack a 129-bit node and 127 high bits into a 256-bit oracle answer. -/
def combineSiteAns (nd : Node) (hi : BitVec 127) : BitVec 256 :=
  BitVec.cast (by decide) (hi ++ nd)

@[simp] theorem ansNode_combineSiteAns (nd : Node) (hi : BitVec 127) :
    ansNode (combineSiteAns nd hi) = nd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [ansNode, combineSiteAns, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, Nat.zero_add, hi', decide_true, Bool.true_and, ↓reduceIte]

@[simp] theorem extractHi_combineSiteAns (nd : Node) (hi : BitVec 127) :
    (combineSiteAns nd hi).extractLsb' 129 127 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [combineSiteAns, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, hi', decide_true, Bool.true_and,
    show ¬ (129 + i < 129) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Exact bijection between 256-bit answers and `(Node, BitVec 127)`. -/
def splitSiteAns : BitVec 256 ≃ Node × BitVec 127 where
  toFun a := (ansNode a, a.extractLsb' 129 127)
  invFun p := combineSiteAns p.1 p.2
  left_inv a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [combineSiteAns, ansNode, BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases h129 : i < 129
    · simp [h129]
    · simp [h129, show i - 129 < 127 by omega, show 129 + (i - 129) = i by omega]
  right_inv p := by
    rcases p with ⟨nd, hi⟩
    simp

/-! ### PRF Query Framing (`TAG_PRF`) -/

/-- Pack two 128-bit PRF seeds into a 256-bit oracle answer (`lo` in bits `0..127`, `hi` in `128..255`). -/
def combinePrfAns (lo hi : BitVec 128) : BitVec 256 :=
  hi ++ lo

@[simp] theorem extractLo_combinePrfAns (lo hi : BitVec 128) :
    (combinePrfAns lo hi).extractLsb' 0 128 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [combinePrfAns, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add,
    hi', decide_true, Bool.true_and, ↓reduceIte]

@[simp] theorem extractHi_combinePrfAns (lo hi : BitVec 128) :
    (combinePrfAns lo hi).extractLsb' 128 128 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [combinePrfAns, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi',
    decide_true, Bool.true_and, show ¬ (128 + i < 128) by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-- Canonical `wirePrf` query that generates step-0 seed `s`. -/
def seedPrfQuery (skSeed : BitVec 128) : Seed → Query
  | .bgs pos layer owner leaf => wireBgsPrf pos.val 0 layer.val owner.val (leaf.val / 2) skSeed
  | .ht l tree leaf chain => wirePrfHt l.val tree.val leaf.val (chain.val / 2) skSeed

/-- Helper for `prfFrame` taking already-extracted header fields. -/
def prfFrameFromFields (skSeed : BitVec 128) (q : Query) (kind layer word1 idx1 idx2 : Nat) :
    Option (Seed × Option Seed) :=
  if kind = 1 then
    let pos := word1 % 2 ^ 40
    let bkt := (word1 / 2 ^ 40) % 2 ^ 8
    let owner := word1 / 2 ^ 48
    if hlay : layer < BGS_R then
      if hpos : pos < 2 ^ H_TOTAL then
        if hbkt : bkt = 0 then
          if hown : owner < BGS_T then
            if hp : idx1 < BGS_T / 2 then
              if q = wireBgsPrf pos 0 layer owner idx1 skSeed then
                some (.bgs ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨2 * idx1, by unfold BGS_T at *; omega⟩,
                  some (.bgs ⟨pos, hpos⟩ ⟨layer, hlay⟩ ⟨owner, hown⟩ ⟨2 * idx1 + 1, by unfold BGS_T at *; omega⟩))
              else none
            else none
          else none
        else none
      else none
    else none
  else if kind = 0 then
    if hl : layer < D_LAYERS then
      if htr : word1 < 2 ^ htTreeBits layer then
        if hlf : idx1 < 2 ^ htHeight layer then
          if hp : idx2 < (htL layer + 1) / 2 then
            if q = wirePrfHt layer word1 idx1 idx2 skSeed then
              let s0 : Seed := .ht ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx1, hlf⟩ ⟨2 * idx2, by dsimp only; omega⟩
              let s1 : Option Seed :=
                if h1 : 2 * idx2 + 1 < htL layer then
                  some (.ht ⟨layer, hl⟩ ⟨word1, htr⟩ ⟨idx1, hlf⟩ ⟨2 * idx2 + 1, h1⟩)
                else none
              some (s0, s1)
            else none
          else none
        else none
      else none
    else none
  else none

/-- Decidable inverse of `wireBgsPrf` / `wirePrfHt`: recovers the 1 or 2 `Seed`s answered by `q`. -/
def prfFrame (skSeed : BitVec 128) (q : Query) : Option (Seed × Option Seed) :=
  let w0 := (unpackWord q.2 0).toNat
  let w1 := (unpackWord q.2 1).toNat
  prfFrameFromFields skSeed q ((w0 / 2 ^ 8) % 16) ((w0 / 2 ^ 12) % 16) w1
    ((w0 / 2 ^ 16) % 4096) ((w0 / 2 ^ 28) % 32)

theorem prfFrame_wireBgsPrf (skSeed : BitVec 128)
    (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_T) (pair : Fin (BGS_T / 2)) :
    prfFrame skSeed (wireBgsPrf pos.val 0 layer.val owner.val pair.val skSeed) =
      some (.bgs pos layer owner ⟨2 * pair.val, by have := pair.isLt; unfold BGS_T at *; omega⟩,
        some (.bgs pos layer owner ⟨2 * pair.val + 1, by have := pair.isLt; unfold BGS_T at *; omega⟩)) := by
  generalize hq_def : wireBgsPrf pos.val 0 layer.val owner.val pair.val skSeed = q
  have hw0 : unpackWord q.2 0 = packHdr0 TAG_PRF 1 layer.val pair.val 0 0 0 := by
    rw [← hq_def, wireBgsPrf, wirePrf, query_word 1 (by decide) _ (by decide)]; rfl
  have hbw := bgsWord1_of_fields pos.isLt owner.isLt
  have hw1 : (unpackWord q.2 1).toNat = bgsWord1 pos.val 0 owner.val := by
    rw [← hq_def, wireBgsPrf, wirePrf, query_word 1 (by decide) _ (by decide)]
    simp only [Nat.one_ne_zero, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbw.1]
  have hlay16 : layer.val < 16 := lt_trans layer.isLt (by decide)
  have hp4096 : pair.val < 4096 := lt_trans pair.isLt (by decide)
  have hf := packHdr0_fields_extract TAG_PRF 1 layer.val pair.val 0 0 0
    (by decide) (by decide) hlay16 hp4096 (by decide) (by decide) (by decide)
  unfold prfFrame
  dsimp only at hf ⊢
  rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1]
  unfold prfFrameFromFields
  simp only [hbw.2.1, hbw.2.2.1, hbw.2.2.2, layer.isLt, pos.isLt, owner.isLt, pair.isLt,
    hq_def.symm, ↓reduceIte, ↓reduceDIte, Fin.eta]

theorem prfFrame_wirePrfHt (skSeed : BitVec 128)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (pair : Fin ((htL l.val + 1) / 2)) :
    prfFrame skSeed (wirePrfHt l.val tree.val leaf.val pair.val skSeed) =
      some (.ht l tree leaf ⟨2 * pair.val, by omega⟩,
        if h1 : 2 * pair.val + 1 < htL l.val then
          some (.ht l tree leaf ⟨2 * pair.val + 1, h1⟩)
        else none) := by
  generalize hq_def : wirePrfHt l.val tree.val leaf.val pair.val skSeed = q
  have hw0 : unpackWord q.2 0 = packHdr0 TAG_PRF 0 l.val leaf.val pair.val 0 0 := by
    rw [← hq_def, wirePrfHt, wirePrf, query_word 1 (by decide) _ (by decide)]; rfl
  have htr64 : tree.val < 2 ^ 64 :=
    lt_of_lt_of_le tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 l.val) (by decide)))
  have hw1 : (unpackWord q.2 1).toNat = tree.val := by
    rw [← hq_def, wirePrfHt, wirePrf, query_word 1 (by decide) _ (by decide)]
    simp only [Nat.one_ne_zero, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htr64]
  have hl16 : l.val < 16 := lt_trans l.isLt (by decide)
  have hlf4096 : leaf.val < 4096 :=
    lt_of_lt_of_le leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten l.val)) (by decide))
  have hp32 : pair.val < 32 := by have := pair.isLt; have := circuit_htL_le_23 l.val; omega
  have hf := packHdr0_fields_extract TAG_PRF 0 l.val leaf.val pair.val 0 0
    (by decide) (by decide) hl16 hlf4096 hp32 (by decide) (by decide)
  unfold prfFrame
  dsimp only at hf ⊢
  rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1]
  unfold prfFrameFromFields
  simp only [Nat.zero_ne_one, l.isLt, tree.isLt, leaf.isLt, pair.isLt,
    hq_def.symm, ↓reduceIte, ↓reduceDIte, Fin.eta]

theorem wirePrf_of_prfFrame {skSeed : BitVec 128} {q : Query} {s0 : Seed} {os1 : Option Seed}
    (hf : prfFrame skSeed q = some (s0, os1)) :
    q = seedPrfQuery skSeed s0 ∧ (∀ s1, os1 = some s1 → q = seedPrfQuery skSeed s1) := by
  unfold prfFrame prfFrameFromFields at hf
  dsimp only at hf
  by_cases hk1 : (unpackWord q.2 0).toNat / 2 ^ 8 % 16 = 1
  · rw [if_pos hk1] at hf
    generalize hpos_def : (unpackWord q.2 1).toNat % 2 ^ 40 = pos at hf
    generalize hbkt_def : (unpackWord q.2 1).toNat / 2 ^ 40 % 2 ^ 8 = bkt at hf
    generalize hown_def : (unpackWord q.2 1).toNat / 2 ^ 48 = owner at hf
    generalize hlay_def : (unpackWord q.2 0).toNat / 2 ^ 12 % 16 = layer at hf
    generalize hpair_def : (unpackWord q.2 0).toNat / 2 ^ 16 % 4096 = pair at hf
    by_cases hlay : layer < BGS_R
    · rw [dif_pos hlay] at hf
      by_cases hpos : pos < 2 ^ H_TOTAL
      · rw [dif_pos hpos] at hf
        by_cases hbkt : bkt = 0
        · rw [dif_pos hbkt] at hf
          by_cases hown : owner < BGS_T
          · rw [dif_pos hown] at hf
            by_cases hp : pair < BGS_T / 2
            · rw [dif_pos hp] at hf
              by_cases hq : q = wireBgsPrf pos 0 layer owner pair skSeed
              · rw [if_pos hq] at hf
                injection hf with hpair
                rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                refine ⟨?_, ?_⟩
                · dsimp only [seedPrfQuery]; rw [show 2 * pair / 2 = pair by omega]; exact hq
                · intro s1 hs1
                  injection hs1 with hs1'
                  subst hs1'
                  dsimp only [seedPrfQuery]; rw [show (2 * pair + 1) / 2 = pair by omega]; exact hq
              · rw [if_neg hq] at hf; cases hf
            · rw [dif_neg hp] at hf; cases hf
          · rw [dif_neg hown] at hf; cases hf
        · rw [dif_neg hbkt] at hf; cases hf
      · rw [dif_neg hpos] at hf; cases hf
    · rw [dif_neg hlay] at hf; cases hf
  · rw [if_neg hk1] at hf
    by_cases hk0 : (unpackWord q.2 0).toNat / 2 ^ 8 % 16 = 0
    · rw [if_pos hk0] at hf
      generalize hl_def : (unpackWord q.2 0).toNat / 2 ^ 12 % 16 = layer at hf
      generalize htr_def : (unpackWord q.2 1).toNat = tree at hf
      generalize hlf_def : (unpackWord q.2 0).toNat / 2 ^ 16 % 4096 = leaf at hf
      generalize hp_def : (unpackWord q.2 0).toNat / 2 ^ 28 % 32 = pair at hf
      by_cases hl : layer < D_LAYERS
      · rw [dif_pos hl] at hf
        by_cases htr : tree < 2 ^ htTreeBits layer
        · rw [dif_pos htr] at hf
          by_cases hlf : leaf < 2 ^ htHeight layer
          · rw [dif_pos hlf] at hf
            by_cases hp : pair < (htL layer + 1) / 2
            · rw [dif_pos hp] at hf
              by_cases hq : q = wirePrfHt layer tree leaf pair skSeed
              · rw [if_pos hq] at hf
                injection hf with hpair
                rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                refine ⟨?_, ?_⟩
                · dsimp only [seedPrfQuery]; rw [show 2 * pair / 2 = pair by omega]; exact hq
                · intro s1 hs1
                  by_cases h1 : 2 * pair + 1 < htL layer
                  · rw [dif_pos h1] at hs1
                    injection hs1 with hs1'
                    subst hs1'
                    dsimp only [seedPrfQuery]; rw [show (2 * pair + 1) / 2 = pair by omega]; exact hq
                  · rw [dif_neg h1] at hs1; cases hs1
              · rw [if_neg hq] at hf; cases hf
            · rw [dif_neg hp] at hf; cases hf
          · rw [dif_neg hlf] at hf; cases hf
        · rw [dif_neg htr] at hf; cases hf
      · rw [dif_neg hl] at hf; cases hf
    · rw [if_neg hk0] at hf; cases hf

theorem queryTag_eq_prf_of_prfFrame {skSeed : BitVec 128} {q : Query} {res : Seed × Option Seed}
    (hf : prfFrame skSeed q = some res) :
    queryTag q = TAG_PRF := by
  rcases res with ⟨s0, os1⟩
  rw [(wirePrf_of_prfFrame hf).1]
  cases s0 with
  | bgs => simp only [seedPrfQuery, queryTag_wireBgsPrf]
  | ht => simp only [seedPrfQuery, queryTag_wirePrfHt]

theorem prfFrame_eq_none_of_frame {skSeed : BitVec 128} {q : Query} {res : Site × List Node}
    (hf : frame q = some res) :
    prfFrame skSeed q = none := by
  cases hp : prfFrame skSeed q with
  | none => rfl
  | some r =>
    exfalso
    have h0 := queryTag_eq_zero_of_frame hf
    have h1 := queryTag_eq_prf_of_prfFrame hp
    rw [h0] at h1
    simp [TAG_CIRCUIT, TAG_PRF] at h1

theorem frame_eq_none_of_prfFrame {skSeed : BitVec 128} {q : Query} {res : Seed × Option Seed}
    (hp : prfFrame skSeed q = some res) :
    frame q = none := by
  cases hf : frame q with
  | none => rfl
  | some r =>
    exfalso
    have h0 := queryTag_eq_zero_of_frame hf
    have h1 := queryTag_eq_prf_of_prfFrame hp
    rw [h0] at h1
    simp [TAG_CIRCUIT, TAG_PRF] at h1

/-! ### 3. Planted Assignment, Circuit Overlay, and Honest Agreement -/

/-- Planted circuit values: 128-bit step-0 PRF seeds, 129-bit site nodes, and 127-bit upper halves. -/
structure CircuitVals where
  sv : Seed → BitVec 128
  nv : Site → Node
  nh : Site → BitVec 127

/-- Narrow (`128`-bit) circuit sites: HT tree levels with `htNarrow` and odd owner-Merkle levels. -/
def siteNarrow : Site → Bool
  | .htLeaf l _ _ => htNarrow l.val 0
  | .htH l _ h _ => htNarrow l.val (h.val + 1)
  | .bgsMerkle _ h _ => bgsMerkleNarrow (h.val + 1)
  | _ => false

/-- Honest node value at site `s` (high bit cleared on narrow sites). -/
def siteVal (v : CircuitVals) (s : Site) : Node := nz (siteNarrow s) (v.nv s)

theorem siteNarrow_honestMsgSite (w : WotsLeaf) : siteNarrow (honestMsgSite w) = false := by
  unfold honestMsgSite
  split
  · rfl
  · simp only [siteNarrow]
    have hl := w.l.isLt
    have hpos := htHeight_pos (w.l.val - 1)
    rw [Nat.sub_add_cancel hpos]
    have hc : w.l.val - 1 = 0 ∨ w.l.val - 1 = 1 ∨ w.l.val - 1 = 2 := by unfold D_LAYERS at hl; omega
    rcases hc with hc | hc | hc <;> simp [hc, htNarrow, htHeight]

theorem siteVal_honestMsgSite (v : CircuitVals) (w : WotsLeaf) : siteVal v (honestMsgSite w) = v.nv (honestMsgSite w) := by
  simp only [siteVal, siteNarrow_honestMsgSite]; rfl

theorem siteNarrow_htTreeLabel (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (lvl idx : Nat) (hl : lvl ≤ htHeight l.val) (hi : idx < 2 ^ (htHeight l.val - lvl)) :
    siteNarrow (htTreeLabel l tree lvl idx hl hi) = htNarrow l.val lvl := by
  cases lvl <;> rfl

theorem siteNarrow_bgsMerkleSite (pos : Fin (2 ^ H_TOTAL)) (lvl idx : Nat) (hl : lvl ≤ BGS_U)
    (hi : idx < 2 ^ (BGS_U - lvl)) :
    siteNarrow (bgsMerkleSite pos lvl idx hl hi) = bgsMerkleNarrow lvl := by
  cases lvl <;> rfl

/-- Alternation: every input of a narrow site is a wide site (never a seed). -/
theorem parents_of_narrow {s : Site} (hs : siteNarrow s = true) {u : Label} (hu : u ∈ parents s) :
    ∃ p, u = .inr p ∧ siteNarrow p = false := by
  cases s with
  | htLeaf l tree leaf =>
    simp only [parents, List.mem_map] at hu
    obtain ⟨c, _, rfl⟩ := hu
    have hw : htW l.val - 1 = (htW l.val - 2) + 1 := by
      have : 2 ≤ htW l.val := by
        have hc : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 := by have := l.isLt; unfold D_LAYERS at this; omega
        rcases hc with hc | hc | hc | hc <;> simp [hc, htW]
      omega
    unfold htChainLabel
    split
    · omega
    · exact ⟨_, rfl, rfl⟩
  | htH l tree h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    simp only [siteNarrow, htNarrow, beq_iff_eq] at hs
    rcases hu with rfl | rfl <;>
    · refine ⟨_, rfl, ?_⟩
      rw [siteNarrow_htTreeLabel]; simp only [htNarrow, beq_eq_false_iff_ne, ne_eq]; omega
  | bgsMerkle pos h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    simp only [siteNarrow, bgsMerkleNarrow, beq_iff_eq] at hs
    rcases hu with rfl | rfl <;>
    · refine ⟨_, rfl, ?_⟩
      rw [siteNarrow_bgsMerkleSite]; simp only [bgsMerkleNarrow, beq_eq_false_iff_ne, ne_eq]; omega
  | _ => simp [siteNarrow] at hs

theorem siteNarrow_topRootSite : siteNarrow topRootSite = true := by decide

theorem siteVal_htTreeLabel (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (lvl idx : Nat) (hl : lvl ≤ htHeight l.val) (hi : idx < 2 ^ (htHeight l.val - lvl)) :
    siteVal v (htTreeLabel l tree lvl idx hl hi) = nz (htNarrow l.val lvl) (v.nv (htTreeLabel l tree lvl idx hl hi)) := by
  cases lvl <;> rfl

theorem siteVal_bgsMerkleSite (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (lvl idx : Nat) (hl : lvl ≤ BGS_U)
    (hi : idx < 2 ^ (BGS_U - lvl)) :
    siteVal v (bgsMerkleSite pos lvl idx hl hi) = nz (bgsMerkleNarrow lvl) (v.nv (bgsMerkleSite pos lvl idx hl hi)) := by
  cases lvl <;> rfl

theorem siteVal_forestRoot (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) :
    siteVal v (forestRootSite pos) = v.nv (forestRootSite pos) := by
  simp only [siteVal, forestRootSite, siteNarrow]; rfl

theorem siteVal_htTop (v : CircuitVals) (l : Fin D_LAYERS) (hl : l.val < 3) (tree : Fin (2 ^ htTreeBits l.val))
    (h : Fin (htHeight l.val)) (idx : Fin (2 ^ (htHeight l.val - 1 - h.val))) (hh : h.val = htHeight l.val - 1) :
    siteVal v (.htH l tree h idx) = v.nv (.htH l tree h idx) := by
  have hn : siteNarrow (.htH l tree h idx) = false := by
    simp only [siteNarrow, hh]
    have hc : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 := by omega
    rcases hc with hc | hc | hc <;> simp [hc, htNarrow, htHeight]
  simp only [siteVal, hn]; rfl

theorem siteVal_forestRoot' (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (s : Site) (hs : s = forestRootSite pos) :
    siteVal v s = v.nv s := by subst hs; exact siteVal_forestRoot v pos

theorem sliceNodes_fix (nodes : Fin TOTAL_NODES → Node)
    (hfix : ∀ k : Fin TOTAL_NODES, nz (sigNarrow k.val) (nodes k) = nodes k) (s n i : Nat) (hi : i < n)
    (b : Bool) (hb : s + i < TOTAL_NODES → sigNarrow (s + i) = b) :
    nz b ((sliceNodes nodes s n).getD i 0) = (sliceNodes nodes s n).getD i 0 := by
  simp only [sliceNodes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  split_ifs with h
  · rw [← hb h]; exact hfix ⟨s + i, h⟩
  · exact nz_zero b

theorem siteVal_htTreeLabel_top (v : CircuitVals) (l : Fin D_LAYERS) (hl : l.val < 3)
    (tree : Fin (2 ^ htTreeBits l.val)) (hb : 0 < 2 ^ (htHeight l.val - htHeight l.val)) :
    siteVal v (htTreeLabel l tree (htHeight l.val) 0 le_rfl hb) =
      v.nv (htTreeLabel l tree (htHeight l.val) 0 le_rfl hb) := by
  rw [siteVal_htTreeLabel]
  have hn : htNarrow l.val (htHeight l.val) = false := by
    have hc : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 := by omega
    rcases hc with hc | hc | hc <;> simp [hc, htNarrow, htHeight]
  rw [hn]; rfl

theorem siteVal_nz (v : CircuitVals) (s : Site) : nz (siteNarrow s) (siteVal v s) = siteVal v s := nz_nz _ _

/-- 129-bit node value carried on wire label `u`. -/
def labelNode (v : CircuitVals) : Label → Node
  | .inl s => seedNode (v.sv s)
  | .inr s => siteVal v s

/-- Canonical wire query at circuit site `s` when fed planted parent values from `v`. -/
def canonicalQuery (v : CircuitVals) (s : Site) : Query :=
  siteQuery s ((parents s).map (labelNode v))

/-- Overlay planted PRF seeds and canonical circuit site answers on top of `base`. -/
def circuitOverlay (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) (q : Query) : BitVec 256 :=
  match prfFrame skSeed q with
  | some (s0, some s1) => combinePrfAns (v.sv s0) (v.sv s1)
  | some (s0, none)    => combinePrfAns (v.sv s0) ((base q).extractLsb' 128 128)
  | none =>
    match frame q with
    | some (s, xs) =>
      if xs = (parents s).map (labelNode v) then
        combineSiteAns (v.nv s) (v.nh s)
      else
        base q
    | none => base q

theorem circuitOverlay_of_prfFrame_some {base : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    {q : Query} {s0 s1 : Seed} (h : prfFrame skSeed q = some (s0, some s1)) :
    circuitOverlay base skSeed v q = combinePrfAns (v.sv s0) (v.sv s1) := by
  unfold circuitOverlay; rw [h]

theorem circuitOverlay_of_prfFrame_none {base : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    {q : Query} {s0 : Seed} (h : prfFrame skSeed q = some (s0, none)) :
    circuitOverlay base skSeed v q = combinePrfAns (v.sv s0) ((base q).extractLsb' 128 128) := by
  unfold circuitOverlay; rw [h]

theorem circuitOverlay_of_frame_canonical {base : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    {q : Query} {s : Site} (hfr : frame q = some (s, (parents s).map (labelNode v))) :
    circuitOverlay base skSeed v q = combineSiteAns (v.nv s) (v.nh s) := by
  have hprf : prfFrame skSeed q = none := prfFrame_eq_none_of_frame hfr
  unfold circuitOverlay; rw [hprf, hfr]; dsimp only; rw [if_pos rfl]

theorem circuitOverlay_prf_bgs (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_T) (pair : Fin (BGS_T / 2)) :
    circuitOverlay base skSeed v (wireBgsPrf pos.val 0 layer.val owner.val pair.val skSeed) =
      combinePrfAns (v.sv (.bgs pos layer owner ⟨2 * pair.val, by have := pair.isLt; unfold BGS_T at *; omega⟩))
                    (v.sv (.bgs pos layer owner ⟨2 * pair.val + 1, by have := pair.isLt; unfold BGS_T at *; omega⟩)) :=
  circuitOverlay_of_prfFrame_some (prfFrame_wireBgsPrf skSeed pos layer owner pair)

theorem circuitOverlay_prf_ht_lo (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (pair : Fin ((htL l.val + 1) / 2)) :
    (circuitOverlay base skSeed v (wirePrfHt l.val tree.val leaf.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val, by omega⟩) := by
  have hpf := prfFrame_wirePrfHt skSeed l tree leaf pair
  by_cases h1 : 2 * pair.val + 1 < htL l.val
  · rw [dif_pos h1] at hpf
    rw [circuitOverlay_of_prfFrame_some hpf, extractLo_combinePrfAns]
  · rw [dif_neg h1] at hpf
    rw [circuitOverlay_of_prfFrame_none hpf, extractLo_combinePrfAns]

theorem circuitOverlay_prf_ht_hi (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (pair : Fin ((htL l.val + 1) / 2)) (h1 : 2 * pair.val + 1 < htL l.val) :
    (circuitOverlay base skSeed v (wirePrfHt l.val tree.val leaf.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val + 1, h1⟩) := by
  have hpf := prfFrame_wirePrfHt skSeed l tree leaf pair
  rw [dif_pos h1] at hpf
  rw [circuitOverlay_of_prfFrame_some hpf, extractHi_combinePrfAns]

theorem circuitOverlay_canonicalQuery (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) (s : Site) :
    circuitOverlay base skSeed v (canonicalQuery v s) = combineSiteAns (v.nv s) (v.nh s) :=
  circuitOverlay_of_frame_canonical (frame_siteQuery s _ (List.length_map _))

theorem circuitOverlay_noncanonical (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    {q : Query} {s : Site} {xs : List Node}
    (hfr : frame q = some (s, xs)) (hne : xs ≠ (parents s).map (labelNode v)) :
    circuitOverlay base skSeed v q = base q := by
  have hprf : prfFrame skSeed q = none := prfFrame_eq_none_of_frame hfr
  unfold circuitOverlay
  rw [hprf, hfr]; dsimp only; rw [if_neg hne]

theorem circuitOverlay_other_tag (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    {q : Query} (h0 : queryTag q ≠ TAG_CIRCUIT) (h1 : queryTag q ≠ TAG_PRF) :
    circuitOverlay base skSeed v q = base q := by
  have hprf : prfFrame skSeed q = none := by
    cases hp : prfFrame skSeed q with
    | none => rfl
    | some r => exact absurd (queryTag_eq_prf_of_prfFrame hp) h1
  have hfr : frame q = none := by
    cases hf : frame q with
    | none => rfl
    | some r => exact absurd (queryTag_eq_zero_of_frame hf) h0
  unfold circuitOverlay
  rw [hprf, hfr]

/-- Predicate asserting that oracle `h` agrees with planted circuit values `(skSeed, v)`
    on all canonical PRF and circuit queries. -/
structure AgreesOnCircuit (h : Hash) (skSeed : BitVec 128) (v : CircuitVals) : Prop where
  prfBgsLo : ∀ (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_T) (pair : Fin (BGS_T / 2)),
    (h (wireBgsPrf pos.val 0 layer.val owner.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.bgs pos layer owner ⟨2 * pair.val, by have := pair.isLt; unfold BGS_T at *; omega⟩)
  prfBgsHi : ∀ (pos : Fin (2 ^ H_TOTAL)) (layer : Fin BGS_R) (owner : Fin BGS_T) (pair : Fin (BGS_T / 2)),
    (h (wireBgsPrf pos.val 0 layer.val owner.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.bgs pos layer owner ⟨2 * pair.val + 1, by have := pair.isLt; unfold BGS_T at *; omega⟩)
  prfHtLo : ∀ (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
      (pair : Fin ((htL l.val + 1) / 2)),
    (h (wirePrfHt l.val tree.val leaf.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val, by omega⟩)
  prfHtHi : ∀ (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
      (pair : Fin ((htL l.val + 1) / 2)) (h1 : 2 * pair.val + 1 < htL l.val),
    (h (wirePrfHt l.val tree.val leaf.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val + 1, h1⟩)
  site : ∀ s : Site, ansNode (h (canonicalQuery v s)) = v.nv s

theorem siteAns_nz {h : Hash} {skSeed : BitVec 128} {v : CircuitVals} (hag : AgreesOnCircuit h skSeed v)
    (s : Site) : nz (siteNarrow s) (ansNode (h (canonicalQuery v s))) = siteVal v s := by
  rw [hag.site]; rfl

theorem circuitOverlay_agrees (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) :
    AgreesOnCircuit (circuitOverlay base skSeed v) skSeed v where
  prfBgsLo pos layer owner pair := by rw [circuitOverlay_prf_bgs, extractLo_combinePrfAns]
  prfBgsHi pos layer owner pair := by rw [circuitOverlay_prf_bgs, extractHi_combinePrfAns]
  prfHtLo := circuitOverlay_prf_ht_lo base skSeed v
  prfHtHi := circuitOverlay_prf_ht_hi base skSeed v
  site s := by rw [circuitOverlay_canonicalQuery, ansNode_combineSiteAns]

/-! ### Canonical Signature Node Layout (`184` Nodes = `62` BGS + `122` HT) -/

private theorem map_finRange_succ {α : Type} (n : Nat) (f : Fin (n + 1) → α) :
    (List.finRange (n + 1)).map f =
      (List.finRange n).map (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [f ⟨n, Nat.lt_succ_self n⟩] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_finRange] at h1
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simp [hi])]
      simp [List.getElem_map, List.getElem_finRange]
    · have hi' : i = n := by omega
      subst hi'
      rw [List.getElem_append_right (by simp)]
      simp

private theorem reverse_map_finRange_succ {α : Type} (n : Nat) (f : Fin (n + 1) → α) :
    (List.finRange (n + 1)).reverse.map f =
      f ⟨n, Nat.lt_succ_self n⟩ ::
        (List.finRange n).reverse.map (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
  rw [List.map_reverse, List.map_reverse, map_finRange_succ, List.reverse_append]
  rfl

private theorem map_finRange_succ_cons {α : Type} {n : Nat} (f : Fin (n + 1) → α) :
    (List.finRange (n + 1)).map f =
      f ⟨0, Nat.zero_lt_succ n⟩ ::
        (List.finRange n).map (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  rw [List.finRange_succ, List.map_cons, List.map_map]; rfl

private theorem flatMap_finRange_succ_cons {α : Type} {n : Nat} (f : Fin (n + 1) → List α) :
    (List.finRange (n + 1)).flatMap f =
      f ⟨0, Nat.zero_lt_succ n⟩ ++
        (List.finRange n).flatMap (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]; rfl

private theorem map_finRange_congr {α : Type} {n m : Nat} (hnm : n = m)
    (f : Fin n → α) (g : Fin m → α)
    (hfg : ∀ i (hn : i < n) (hm : i < m), f ⟨i, hn⟩ = g ⟨i, hm⟩) :
    (List.finRange n).map f = (List.finRange m).map g := by
  subst hnm
  apply List.map_congr_left
  intro i _; exact hfg i.val i.isLt i.isLt

private theorem div_pow_lt {n h k : Nat} (hn : n < 2 ^ h) (hk : k ≤ h) :
    n / 2 ^ k < 2 ^ (h - k) := by
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, show k + (h - k) = h by omega]
  exact hn

private theorem getD_append_left {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type} (xs ys : List α) (i : Nat) (d : α) (hi : xs.length ≤ i) :
    (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem two_mul_xor_one (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    have h1 : (1 : Nat).testBit (i + 1) = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hgt : 1 < 2 ^ (i + 1) := by have := @Nat.one_le_two_pow i; rw [pow_succ]; omega
      simp [Nat.div_eq_of_lt hgt]
    rw [Nat.testBit_xor, h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
    congr 1; omega

private theorem two_mul_add_one_xor_one (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n := by
  rw [← two_mul_xor_one n, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem siblingIdx_inj {a b : Nat} (h : siblingIdx a = siblingIdx b) : a = b := by
  unfold siblingIdx at h
  split_ifs at h <;> omega

def bgsOpenOwner (gd : GoodDigest) (s : Fin BGS_R) : Fin BGS_T :=
  ⟨(openOwner gd s).val, (openOwner gd s).isLt⟩

/-- Canonical `6` saved edge-guard nodes `[edge_0, ..., edge_5]` of a BGS owner layer. -/
def bgsSavedEdges (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R)
    (owner leaf : Fin BGS_T) (cw : BgsDigits) : List Node :=
  (List.finRange BGS_L).map fun j =>
    labelNode v (bgsEdgeLabel pos s owner j
      ⟨siblingIdx (leaf.val / 2 ^ (BGS_L - 1 - j.val)), by
        have h1 := siblingIdx_div_pow_lt (h := BGS_L) (lvl := BGS_L - 1 - j.val)
          (by simpa [BGS_T, BGS_L] using leaf.isLt) (by have := j.isLt; unfold BGS_L at *; omega)
        have hexp : BGS_L - (BGS_L - 1 - j.val) = j.val + 1 := by
          have := j.isLt; unfold BGS_L at *; omega
        rwa [hexp] at h1⟩
      (bgsCap j.val - (cw ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val)
      (Nat.sub_le _ _))

/-- Canonical `7` saved signature nodes `[edge_0, ..., edge_5, leaf]` of a BGS owner layer. -/
def bgsSavedNodes (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R)
    (owner leaf : Fin BGS_T) (cw : BgsDigits) : List Node :=
  bgsSavedEdges v pos s owner leaf cw ++
    [labelNode v (bgsLeafLabel pos s owner leaf
      (bgsCap BGS_L - (cw ⟨6, by decide⟩).val) (Nat.sub_le _ _))]

/-- Canonical `7` saved signature nodes of BGS layer `s` for digest `gd`. -/
noncomputable def canonicalBgsLayerNodes (v : CircuitVals) (gd : GoodDigest) (s : Fin BGS_R) : List Node :=
  bgsSavedNodes v ⟨gd.pos.toNat, gd.pos.isLt⟩ s (bgsOpenOwner gd s) (gd.leaves s) (bgsUnrank (gd.ranks s))

/-- Canonical `BGS_U = 6` layer-0 owner Merkle auth nodes for `uIdx`. -/
def bgsMerkleAuthPath (v : CircuitVals) (pos : Fin (2 ^ H_TOTAL)) (uIdx : Fin BGS_O) : List Node :=
  (List.finRange BGS_U).map fun h =>
    siteVal v (bgsMerkleSite pos h.val (siblingIdx (uIdx.val / 2 ^ h.val))
      (le_of_lt h.isLt)
      (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) h.isLt))

/-- Canonical `62` BGS-CC FTS signature nodes (layers `7 .. 0` followed by `u = 6` Merkle auth). -/
noncomputable def canonicalBgsFtsNodes (v : CircuitVals) (gd : GoodDigest) : List Node :=
  (List.finRange BGS_R).flatMap (fun k =>
    canonicalBgsLayerNodes v gd ⟨BGS_R - 1 - k.val, by have := k.isLt; unfold BGS_R at *; omega⟩) ++
  bgsMerkleAuthPath v ⟨gd.pos.toNat, gd.pos.isLt⟩ gd.uIdx

/-- Canonical `htL l` saved HT WOTS+C chain nodes for a step function `vf`. -/
def htSavedChainsOfFn (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (vf : Nat → Nat) : List Node :=
  (List.finRange (htL l.val)).map fun ci =>
    labelNode v (htChainLabel l tree leaf ci (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))

/-- Canonical `htL l` saved HT WOTS+C chain nodes for codeword `vHt`. -/
def htSavedChains (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (vHt : WotsDigits) : List Node :=
  (List.finRange (htL l.val)).map fun ci =>
    labelNode v (htChainLabel l tree leaf ci
      (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (htL_le_23 l.val)⟩).val)
      (Nat.sub_le _ _))

/-- Canonical HT authentication path of length `height` (`≤ htHeight l`) for leaf `leaf`. -/
def htAuthPath (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (height : Nat) (hh : height ≤ htHeight l.val) : List Node :=
  (List.finRange height).map fun lvl =>
    siteVal v (htTreeLabel l tree lvl.val (siblingIdx (leaf.val / 2 ^ lvl.val))
      (by omega) (siblingIdx_div_pow_lt leaf.isLt (by omega)))

/-- Canonical HT signature nodes (`htL l` chain + `htHeight l` auth) for layer `l`. -/
def canonicalHtLayerNodes (v : CircuitVals) (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (vHt : WotsDigits) : List Node :=
  htSavedChains v l tree leaf vHt ++ htAuthPath v l tree leaf (htHeight l.val) le_rfl

/-- Canonical `184`-node signature payload list determined by `(v, gd, cws)`. -/
noncomputable def canonicalSigNodesList (v : CircuitVals) (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits) : List Node :=
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  canonicalBgsFtsNodes v gd ++
    (List.finRange D_LAYERS).flatMap fun l =>
      let w := wotsLeafOfPos l pos
      canonicalHtLayerNodes v l w.tree w.leaf (cws l)

/-- Canonical `184`-node signature array `Fin TOTAL_NODES → Node`. -/
noncomputable def canonicalSigNodes (v : CircuitVals) (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits) :
    Fin TOTAL_NODES → Node :=
  fun k => (canonicalSigNodesList v gd cws).getD k.val 0

theorem sliceNodes_add (nodes : Fin TOTAL_NODES → Node) (start a b : Nat) :
    sliceNodes nodes start (a + b) =
      sliceNodes nodes start a ++ sliceNodes nodes (start + a) b := by
  apply List.ext_getElem
  · simp [sliceNodes]
  · intro i h1 h2
    simp only [sliceNodes, List.length_map, List.length_range] at h1
    by_cases hi : i < a
    · simp [sliceNodes, List.getElem_append_left, hi]
    · have hge : a ≤ i := by omega
      simp [sliceNodes, List.getElem_append_right, hge,
        show start + a + (i - a) = start + i by omega]

theorem canonicalSigNodes_eq_of_slices (v : CircuitVals) (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits)
    (nodes : Fin TOTAL_NODES → Node)
    (hbgsLayers : ∀ s : Fin BGS_R,
      sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1) = canonicalBgsLayerNodes v gd s)
    (hbgsAuth : sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U =
      bgsMerkleAuthPath v ⟨gd.pos.toNat, gd.pos.isLt⟩ gd.uIdx)
    (hhtCh : ∀ l : Fin D_LAYERS,
      let w := wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩
      sliceNodes nodes (htSigBase l.val) (htL l.val) = htSavedChains v l w.tree w.leaf (cws l))
    (hhtAuth : ∀ l : Fin D_LAYERS,
      let w := wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩
      sliceNodes nodes (htSigBase l.val + htL l.val) (htHeight l.val) =
        htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl) :
    nodes = canonicalSigNodes v gd cws := by
  have hfull : sliceNodes nodes 0 TOTAL_NODES = canonicalSigNodesList v gd cws := by
    have hfin8 : List.finRange BGS_R =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
         ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] := by decide
    have hfin4 : List.finRange D_LAYERS =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by decide
    have hsplit : sliceNodes nodes 0 TOTAL_NODES =
        sliceNodes nodes 0 7 ++ sliceNodes nodes 7 7 ++
        sliceNodes nodes 14 7 ++ sliceNodes nodes 21 7 ++
        sliceNodes nodes 28 7 ++ sliceNodes nodes 35 7 ++
        sliceNodes nodes 42 7 ++ sliceNodes nodes 49 7 ++
        sliceNodes nodes 56 6 ++
        (sliceNodes nodes 62 23 ++ sliceNodes nodes 85 10) ++
        (sliceNodes nodes 95 23 ++ sliceNodes nodes 118 10) ++
        (sliceNodes nodes 128 20 ++ sliceNodes nodes 148 9) ++
        (sliceNodes nodes 157 19 ++ sliceNodes nodes 176 8) := by
      have s0  := sliceNodes_add nodes 0 7 177
      have s1  := sliceNodes_add nodes 7 7 170
      have s2  := sliceNodes_add nodes 14 7 163
      have s3  := sliceNodes_add nodes 21 7 156
      have s4  := sliceNodes_add nodes 28 7 149
      have s5  := sliceNodes_add nodes 35 7 142
      have s6  := sliceNodes_add nodes 42 7 135
      have s7  := sliceNodes_add nodes 49 7 128
      have s8  := sliceNodes_add nodes 56 6 122
      have s9  := sliceNodes_add nodes 62 23 99
      have s10 := sliceNodes_add nodes 85 10 89
      have s11 := sliceNodes_add nodes 95 23 66
      have s12 := sliceNodes_add nodes 118 10 56
      have s13 := sliceNodes_add nodes 128 20 36
      have s14 := sliceNodes_add nodes 148 9 27
      have s15 := sliceNodes_add nodes 157 19 8
      change sliceNodes nodes 0 (7 + 177) = _
      rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]
      simp only [List.append_assoc]
    rw [hsplit]
    unfold canonicalSigNodesList canonicalBgsFtsNodes canonicalHtLayerNodes
    dsimp only
    rw [hfin8, hfin4]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have b7 : sliceNodes nodes 0 7 = canonicalBgsLayerNodes v gd ⟨7, by decide⟩ := by
      have h := hbgsLayers ⟨7, by decide⟩; exact h
    have b6 : sliceNodes nodes 7 7 = canonicalBgsLayerNodes v gd ⟨6, by decide⟩ := by
      have h := hbgsLayers ⟨6, by decide⟩; exact h
    have b5 : sliceNodes nodes 14 7 = canonicalBgsLayerNodes v gd ⟨5, by decide⟩ := by
      have h := hbgsLayers ⟨5, by decide⟩; exact h
    have b4 : sliceNodes nodes 21 7 = canonicalBgsLayerNodes v gd ⟨4, by decide⟩ := by
      have h := hbgsLayers ⟨4, by decide⟩; exact h
    have b3 : sliceNodes nodes 28 7 = canonicalBgsLayerNodes v gd ⟨3, by decide⟩ := by
      have h := hbgsLayers ⟨3, by decide⟩; exact h
    have b2 : sliceNodes nodes 35 7 = canonicalBgsLayerNodes v gd ⟨2, by decide⟩ := by
      have h := hbgsLayers ⟨2, by decide⟩; exact h
    have b1 : sliceNodes nodes 42 7 = canonicalBgsLayerNodes v gd ⟨1, by decide⟩ := by
      have h := hbgsLayers ⟨1, by decide⟩; exact h
    have b0 : sliceNodes nodes 49 7 = canonicalBgsLayerNodes v gd ⟨0, by decide⟩ := by
      have h := hbgsLayers ⟨0, by decide⟩; exact h
    have ba : sliceNodes nodes 56 6 = bgsMerkleAuthPath v ⟨gd.pos.toNat, gd.pos.isLt⟩ gd.uIdx := hbgsAuth
    have h0c : sliceNodes nodes 62 23 = htSavedChains v ⟨0, by decide⟩ (wotsLeafOfPos ⟨0, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).tree (wotsLeafOfPos ⟨0, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).leaf (cws ⟨0, by decide⟩) := by
      have h := hhtCh ⟨0, by decide⟩; exact h
    have h0a : sliceNodes nodes 85 10 = htAuthPath v ⟨0, by decide⟩ (wotsLeafOfPos ⟨0, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).tree (wotsLeafOfPos ⟨0, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).leaf (htHeight 0) le_rfl := by
      have h := hhtAuth ⟨0, by decide⟩; exact h
    have h1c : sliceNodes nodes 95 23 = htSavedChains v ⟨1, by decide⟩ (wotsLeafOfPos ⟨1, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).tree (wotsLeafOfPos ⟨1, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).leaf (cws ⟨1, by decide⟩) := by
      have h := hhtCh ⟨1, by decide⟩; exact h
    have h1a : sliceNodes nodes 118 10 = htAuthPath v ⟨1, by decide⟩ (wotsLeafOfPos ⟨1, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).tree (wotsLeafOfPos ⟨1, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).leaf (htHeight 1) le_rfl := by
      have h := hhtAuth ⟨1, by decide⟩; exact h
    have h2c : sliceNodes nodes 128 20 = htSavedChains v ⟨2, by decide⟩ (wotsLeafOfPos ⟨2, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).tree (wotsLeafOfPos ⟨2, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).leaf (cws ⟨2, by decide⟩) := by
      have h := hhtCh ⟨2, by decide⟩; exact h
    have h2a : sliceNodes nodes 148 9 = htAuthPath v ⟨2, by decide⟩ (wotsLeafOfPos ⟨2, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).tree (wotsLeafOfPos ⟨2, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).leaf (htHeight 2) le_rfl := by
      have h := hhtAuth ⟨2, by decide⟩; exact h
    have h3c : sliceNodes nodes 157 19 = htSavedChains v ⟨3, by decide⟩ (wotsLeafOfPos ⟨3, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).tree (wotsLeafOfPos ⟨3, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).leaf (cws ⟨3, by decide⟩) := by
      have h := hhtCh ⟨3, by decide⟩; exact h
    have h3a : sliceNodes nodes 176 8 = htAuthPath v ⟨3, by decide⟩ (wotsLeafOfPos ⟨3, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).tree (wotsLeafOfPos ⟨3, by decide⟩ ⟨gd.pos.toNat, gd.pos.isLt⟩).leaf (htHeight 3) le_rfl := by
      have h := hhtAuth ⟨3, by decide⟩; exact h
    rw [b7, b6, b5, b4, b3, b2, b1, b0, ba, h0c, h0a, h1c, h1a, h2c, h2a, h3c, h3a]
    simp only [List.append_assoc]
    rfl
  funext k
  unfold canonicalSigNodes
  rw [← hfull]
  simp only [sliceNodes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
    k.isLt, Nat.zero_add, Option.map_some, Option.getD_some, ↓reduceDIte, Fin.eta]

/-! ### Canonical Query Expansion Lemmas -/

private theorem canonicalQuery_bgsLeafChain (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner leaf : Fin BGS_T) (step : Fin (bgsCap BGS_L)) :
    canonicalQuery v (.bgsLeafChain pos s owner leaf step) =
      wireBgsGuard pos.val 0 s.val owner.val BGS_L leaf.val step.val
        (labelNode v (bgsLeafLabel pos s owner leaf step.val (by have := step.isLt; omega))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil, List.getD_cons_zero]

private theorem canonicalQuery_bgsEdgeChain (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_T) (depth : Fin BGS_L)
    (nodeIdx : Fin (2 ^ (depth.val + 1))) (step : Fin (bgsCap depth.val)) :
    canonicalQuery v (.bgsEdgeChain pos s owner depth nodeIdx step) =
      wireBgsGuard pos.val 0 s.val owner.val depth.val nodeIdx.val step.val
        (labelNode v (bgsEdgeLabel pos s owner depth nodeIdx step.val (by have := step.isLt; omega))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil, List.getD_cons_zero]

private theorem bgsEdgeLabel_cap (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_T)
    (depth : Fin BGS_L) (idx' : Fin (2 ^ (depth.val + 1))) :
    bgsEdgeLabel pos s owner depth idx' (bgsCap depth.val) le_rfl =
      .inr (.bgsEdgeChain pos s owner depth idx'
        ⟨bgsCap depth.val - 1, Nat.sub_lt (bgsCap_pos depth.val) Nat.one_pos⟩) := by
  have hpos := bgsCap_pos depth.val
  have hfn : ∀ st (hst : st ≤ bgsCap depth.val), st = (bgsCap depth.val - 1) + 1 →
      bgsEdgeLabel pos s owner depth idx' st hst =
        .inr (.bgsEdgeChain pos s owner depth idx' ⟨bgsCap depth.val - 1, Nat.sub_lt hpos Nat.one_pos⟩) := by
    intro st hst hstEq; subst hstEq; rfl
  exact hfn _ le_rfl (by omega)

private theorem canonicalQuery_bgsNode (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_T) (depth : Fin BGS_L)
    (idx : Fin (2 ^ depth.val)) :
    canonicalQuery v (.bgsNode pos s owner depth idx) =
      wireBgsNode pos.val 0 s.val owner.val depth.val idx.val
        (labelNode v (bgsEdgeLabel pos s owner depth
          ⟨2 * idx.val, Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt rfl)⟩
          (bgsCap depth.val) le_rfl))
        (labelNode v (bgsEdgeLabel pos s owner depth
          ⟨2 * idx.val + 1, two_mul_add_one_lt_pow idx.isLt rfl⟩
          (bgsCap depth.val) le_rfl)) := by
  rw [bgsEdgeLabel_cap, bgsEdgeLabel_cap]
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, labelNode]

private theorem canonicalQuery_bgsMerkle (v : CircuitVals)
    (pos : Fin (2 ^ H_TOTAL)) (h : Fin BGS_U) (idx : Fin (2 ^ (BGS_U - 1 - h.val))) :
    canonicalQuery v (.bgsMerkle pos h idx) =
      wireBgsMerkle pos.val 0 h.val idx.val
        (siteVal v (bgsMerkleSite pos h.val (2 * idx.val) (le_of_lt h.isLt)
          (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))))
        (siteVal v (bgsMerkleSite pos h.val (2 * idx.val + 1) (le_of_lt h.isLt)
          (two_mul_add_one_lt_pow idx.isLt (by omega)))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, labelNode]

private theorem canonicalQuery_htF (v : CircuitVals)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (ci : Fin (htL l.val)) (step : Fin (htW l.val - 1)) :
    canonicalQuery v (.htF l tree leaf ci step) =
      wireF l.val tree.val leaf.val ci.val step.val
        (labelNode v (htChainLabel l tree leaf ci step.val (by omega))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil, List.getD_cons_zero]

private theorem canonicalQuery_htH (v : CircuitVals)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (h : Fin (htHeight l.val))
    (idx : Fin (2 ^ (htHeight l.val - 1 - h.val))) :
    canonicalQuery v (.htH l tree h idx) =
      wireH l.val tree.val idx.val h.val
        (siteVal v (htTreeLabel l tree h.val (2 * idx.val) (by omega)
          (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))))
        (siteVal v (htTreeLabel l tree h.val (2 * idx.val + 1) (by omega)
          (two_mul_add_one_lt_pow idx.isLt (by omega)))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, labelNode]

/-! ### Honest Evaluation Theorems under `AgreesOnCircuit` -/

theorem eval_bgsGuardChainM_leaf_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner leaf : Fin BGS_T) :
    ∀ steps start (hle : start + steps ≤ bgsCap BGS_L),
      evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val BGS_L leaf.val start steps
        (labelNode v (bgsLeafLabel pos s owner leaf start (by omega)))) =
      labelNode v (bgsLeafLabel pos s owner leaf (start + steps) hle) := by
  intro steps
  induction steps with
  | zero => intro start _; simp only [bgsGuardChainM, evalWithAnswerFn_pure, Nat.add_zero]
  | succ steps ih =>
    intro start hle
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hstep : ansNode (h (wireBgsGuard pos.val 0 s.val owner.val BGS_L leaf.val start
        (labelNode v (bgsLeafLabel pos s owner leaf start (by omega))))) =
        labelNode v (bgsLeafLabel pos s owner leaf (start + 1) (by omega)) := by
      rw [← canonicalQuery_bgsLeafChain v pos s owner leaf ⟨start, by omega⟩, hag.site]
      rfl
    rw [hstep]
    have hih := ih (start + 1) (by omega)
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    rw [hih]; simp only [hadd]

theorem eval_bgsGuardChainM_edge_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_T) (depth : Fin BGS_L)
    (nodeIdx : Fin (2 ^ (depth.val + 1))) :
    ∀ steps start (hle : start + steps ≤ bgsCap depth.val),
      evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val depth.val nodeIdx.val start steps
        (labelNode v (bgsEdgeLabel pos s owner depth nodeIdx start (by omega)))) =
      labelNode v (bgsEdgeLabel pos s owner depth nodeIdx (start + steps) hle) := by
  intro steps
  induction steps with
  | zero => intro start _; simp only [bgsGuardChainM, evalWithAnswerFn_pure, Nat.add_zero]
  | succ steps ih =>
    intro start hle
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hstep : ansNode (h (wireBgsGuard pos.val 0 s.val owner.val depth.val nodeIdx.val start
        (labelNode v (bgsEdgeLabel pos s owner depth nodeIdx start (by omega))))) =
        labelNode v (bgsEdgeLabel pos s owner depth nodeIdx (start + 1) (by omega)) := by
      rw [← canonicalQuery_bgsEdgeChain v pos s owner depth nodeIdx ⟨start, by omega⟩, hag.site]
      rfl
    rw [hstep]
    have hih := ih (start + 1) (by omega)
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    rw [hih]; simp only [hadd]

private theorem eval_bgsGuardWithSave_leaf_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner leaf : Fin BGS_T)
    (saveE : Option Nat) (hle : ∀ e, saveE = some e → e ≤ bgsCap BGS_L) :
    evalWithAnswerFn h (bgsGuardWithSave pos.val s.val owner.val BGS_L leaf.val (bgsCap BGS_L) saveE
      (seedNode (v.sv (.bgs pos s owner leaf)))) =
    (labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L) le_rfl),
     saveE.map fun e => labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L - e) (Nat.sub_le _ _))) := by
  cases saveE with
  | none =>
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.map_none]
    have hc := eval_bgsGuardChainM_leaf_honest hag pos s owner leaf (bgsCap BGS_L) 0 (by simp)
    simp only [Nat.zero_add] at hc
    simpa [bgsLeafLabel, labelNode] using hc
  | some e =>
    have he : e ≤ bgsCap BGS_L := hle e rfl
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.map_some]
    have hc1 := eval_bgsGuardChainM_leaf_honest hag pos s owner leaf (bgsCap BGS_L - e) 0 (by omega)
    simp only [Nat.zero_add] at hc1
    have hmid : evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val BGS_L leaf.val 0 (bgsCap BGS_L - e)
        (seedNode (v.sv (.bgs pos s owner leaf)))) =
        labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L - e) (Nat.sub_le _ _)) := by
      simpa [bgsLeafLabel, labelNode] using hc1
    rw [hmid]
    have hc2 := eval_bgsGuardChainM_leaf_honest hag pos s owner leaf e (bgsCap BGS_L - e) (by omega)
    have hadd : bgsCap BGS_L - e + e = bgsCap BGS_L := Nat.sub_add_cancel he
    rw [hc2]; simp only [hadd]

private theorem eval_bgsGuardWithSave_edge_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_T) (depth : Fin BGS_L)
    (nodeIdx : Fin (2 ^ (depth.val + 1)))
    (saveE : Option Nat) (hle : ∀ e, saveE = some e → e ≤ bgsCap depth.val) :
    evalWithAnswerFn h (bgsGuardWithSave pos.val s.val owner.val depth.val nodeIdx.val (bgsCap depth.val) saveE
      (labelNode v (bgsEdgeLabel pos s owner depth nodeIdx 0 (Nat.zero_le _)))) =
    (labelNode v (bgsEdgeLabel pos s owner depth nodeIdx (bgsCap depth.val) le_rfl),
     saveE.map fun e => labelNode v (bgsEdgeLabel pos s owner depth nodeIdx (bgsCap depth.val - e) (Nat.sub_le _ _))) := by
  cases saveE with
  | none =>
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.map_none]
    have hc := eval_bgsGuardChainM_edge_honest hag pos s owner depth nodeIdx (bgsCap depth.val) 0 (by simp)
    simpa [Nat.zero_add] using hc
  | some e =>
    have he : e ≤ bgsCap depth.val := hle e rfl
    simp only [bgsGuardWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.map_some]
    have hc1 := eval_bgsGuardChainM_edge_honest hag pos s owner depth nodeIdx (bgsCap depth.val - e) 0 (by omega)
    simp only [Nat.zero_add] at hc1
    rw [hc1]
    have hc2 := eval_bgsGuardChainM_edge_honest hag pos s owner depth nodeIdx e (bgsCap depth.val - e) (by omega)
    have hadd : bgsCap depth.val - e + e = bgsCap depth.val := Nat.sub_add_cancel he
    rw [hc2]; simp only [hadd]

private theorem bgsL_eq : BGS_L = 6 := rfl
private theorem bgsT_eq : BGS_T = 2 ^ BGS_L := rfl
private theorem bgsR_eq : BGS_R = 8 := rfl
private theorem bgsO_eq : BGS_O = 2 ^ BGS_U := rfl

private theorem eval_bgsLeafOneM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner leaf : Fin BGS_T)
    (rNext : Option (List Node))
    (hrNext : (hlast : s.val + 1 < BGS_R) →
      rNext = some ((List.finRange BGS_T).map fun lf => v.nv (bgsOwnerRootSite pos ⟨s.val + 1, hlast⟩ lf)))
    (hrNone : ¬ s.val + 1 < BGS_R → rNext = none)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) :
    evalWithAnswerFn h (bgsLeafOneM pos.val s.val owner.val leaf.val rNext targetLeaf cw
      (seedNode (v.sv (.bgs pos s owner leaf)))) =
    (v.nv (.bgsLeaf pos s owner leaf),
     match targetLeaf, cw with
     | some tl, some d =>
       if tl = leaf.val then
         some (labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L - (d ⟨6, by decide⟩).val) (Nat.sub_le _ _)))
       else none
     | _, _ => none) := by
  have hleafNode : ansNode (h (wireBgsLeaf pos.val 0 s.val owner.val leaf.val
      (labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L) le_rfl))
      (rNext.map fun rs => rs.getD leaf.val 0))) = v.nv (.bgsLeaf pos s owner leaf) := by
    have hq : wireBgsLeaf pos.val 0 s.val owner.val leaf.val
        (labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L) le_rfl))
        (rNext.map fun rs => rs.getD leaf.val 0) = canonicalQuery v (.bgsLeaf pos s owner leaf) := by
      by_cases hlast : s.val + 1 < BGS_R
      · rw [hrNext hlast]
        simp only [Option.map_some, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp : leaf.val < (List.finRange BGS_T).length),
          List.getElem_finRange, Option.map_some, Option.getD_some]
        simp only [canonicalQuery, siteQuery, parents, hlast, ↓reduceDIte,
          bgsLeafLabel, labelNode, List.map_cons, List.map_nil,
          List.getD_cons_zero, List.getD_cons_succ]
        rfl
      · rw [hrNone hlast]
        simp only [canonicalQuery, siteQuery, parents, hlast, ↓reduceDIte,
          bgsLeafLabel, labelNode, List.map_cons, List.map_nil,
          List.getD_cons_zero, Option.map_none]
        rfl
    rw [hq, hag.site]
  unfold bgsLeafOneM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  rw [eval_bgsGuardWithSave_leaf_honest hag pos s owner leaf _ ?hle]
  case hle =>
    intro e he
    rcases targetLeaf with _ | tl <;> rcases cw with _ | d <;> simp at he
    obtain ⟨-, rfl⟩ := he
    exact hcw ⟨6, by decide⟩
  refine Prod.ext hleafNode ?_
  rcases targetLeaf with _ | tl <;> rcases cw with _ | d
  · rfl
  · rfl
  · rfl
  · dsimp only
    split_ifs <;> rfl

private theorem eval_bgsMergeEdgeM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_T)
    (height : Nat) (hh : height < BGS_L) (base : Nat) (hbase : base < 2 ^ (BGS_L - (height + 1)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw)
    (left right : Node) (svL svR : List Node)
    (hleft : left = labelNode v (bgsEdgeLabel pos s owner
      ⟨BGS_L - 1 - height, by have := bgsL_eq; omega⟩
      ⟨2 * base, by
        have : BGS_L - height = (⟨BGS_L - 1 - height, by have := bgsL_eq; omega⟩ : Fin BGS_L).val + 1 := by
          dsimp only; have := bgsL_eq; omega
        have hpow : 2 ^ (BGS_L - height) = 2 * 2 ^ (BGS_L - (height + 1)) := by
          rw [show BGS_L - height = (BGS_L - (height + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
        rw [← this, hpow]; omega⟩ 0 (Nat.zero_le _)))
    (hright : right = labelNode v (bgsEdgeLabel pos s owner
      ⟨BGS_L - 1 - height, by have := bgsL_eq; omega⟩
      ⟨2 * base + 1, by
        have : BGS_L - height = (⟨BGS_L - 1 - height, by have := bgsL_eq; omega⟩ : Fin BGS_L).val + 1 := by
          dsimp only; have := bgsL_eq; omega
        have hpow : 2 ^ (BGS_L - height) = 2 * 2 ^ (BGS_L - (height + 1)) := by
          rw [show BGS_L - height = (BGS_L - (height + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
        rw [← this, hpow]; omega⟩ 0 (Nat.zero_le _))) :
    let depth : Fin BGS_L := ⟨BGS_L - 1 - height, by have := bgsL_eq; omega⟩
    let idx0 : Fin (2 ^ (depth.val + 1)) := ⟨2 * base, by
      have : BGS_L - height = depth.val + 1 := by dsimp [depth]; have := bgsL_eq; omega
      have hpow : 2 ^ (BGS_L - height) = 2 * 2 ^ (BGS_L - (height + 1)) := by
        rw [show BGS_L - height = (BGS_L - (height + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
      rw [← this, hpow]; omega⟩
    let idx1 : Fin (2 ^ (depth.val + 1)) := ⟨2 * base + 1, by
      have : BGS_L - height = depth.val + 1 := by dsimp [depth]; have := bgsL_eq; omega
      have hpow : 2 ^ (BGS_L - height) = 2 * 2 ^ (BGS_L - (height + 1)) := by
        rw [show BGS_L - height = (BGS_L - (height + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
      rw [← this, hpow]; omega⟩
    let res := evalWithAnswerFn h (bgsMergeEdgeM pos.val s.val owner.val height base targetLeaf cw left right svL svR)
    res.1 = v.nv (bgsTreeNodeSite pos s owner (height + 1) base (by have := bgsL_eq; omega) hbase) ∧
    (∀ tl d, targetLeaf = some tl → cw = some d →
      res.2 =
        if tl / 2 ^ height = 2 * base then
          labelNode v (bgsEdgeLabel pos s owner depth idx1
            (bgsCap depth.val - (d ⟨depth.val, by have := depth.isLt; have := bgsL_eq; omega⟩).val)
            (Nat.sub_le _ _)) :: svL
        else if tl / 2 ^ height = 2 * base + 1 then
          labelNode v (bgsEdgeLabel pos s owner depth idx0
            (bgsCap depth.val - (d ⟨depth.val, by have := depth.isLt; have := bgsL_eq; omega⟩).val)
            (Nat.sub_le _ _)) :: svR
        else []) := by
  subst hleft hright
  intro depth idx0 idx1
  have hroot : ansNode (h (wireBgsNode pos.val 0 s.val owner.val depth.val base
      (labelNode v (bgsEdgeLabel pos s owner depth idx0 (bgsCap depth.val) le_rfl))
      (labelNode v (bgsEdgeLabel pos s owner depth idx1 (bgsCap depth.val) le_rfl)))) =
      v.nv (bgsTreeNodeSite pos s owner (height + 1) base (by have := bgsL_eq; omega) hbase) := by
    have hq : wireBgsNode pos.val 0 s.val owner.val depth.val base
        (labelNode v (bgsEdgeLabel pos s owner depth idx0 (bgsCap depth.val) le_rfl))
        (labelNode v (bgsEdgeLabel pos s owner depth idx1 (bgsCap depth.val) le_rfl)) =
        canonicalQuery v (.bgsNode pos s owner depth ⟨base, by
          simpa [depth, show BGS_L - (height + 1) = BGS_L - 1 - height by omega] using hbase⟩) := by
      simpa [idx0, idx1] using (canonicalQuery_bgsNode v pos s owner depth ⟨base, by
        simpa [depth, show BGS_L - (height + 1) = BGS_L - 1 - height by omega] using hbase⟩).symm
    rw [hq, hag.site]
    rfl
  rcases targetLeaf with _ | tl <;> rcases cw with _ | d
  · unfold bgsMergeEdgeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    have hgL := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx0 none (by intro _ h'; cases h')
    have hgR := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx1 none (by intro _ h'; cases h')
    dsimp only [depth, idx0, idx1] at hgL hgR hroot
    rw [hgL, hgR]; dsimp only; rw [hroot]; exact ⟨rfl, fun _ _ h _ => by cases h⟩
  · unfold bgsMergeEdgeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
    have hgL := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx0 none (by intro _ h'; cases h')
    have hgR := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx1 none (by intro _ h'; cases h')
    dsimp only [depth, idx0, idx1] at hgL hgR hroot
    rw [hgL, hgR]; dsimp only; rw [hroot]; exact ⟨rfl, fun _ _ h _ => by cases h⟩
  · unfold bgsMergeEdgeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hgL := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx0 none (by intro _ h'; cases h')
    have hgR := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx1 none (by intro _ h'; cases h')
    dsimp only [depth, idx0, idx1] at hgL hgR hroot
    rw [hgL, hgR]; dsimp only; rw [hroot]
    exact ⟨by split_ifs <;> simp only [evalWithAnswerFn_pure], fun _ _ _ h => by cases h⟩
  · have hd7 : depth.val < 7 := by have := depth.isLt; have := bgsL_eq; omega
    have hd7' : BGS_L - 1 - height < 7 := hd7
    unfold bgsMergeEdgeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    by_cases hev : tl / 2 ^ height = 2 * base
    · have hgL := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx0 none (by intro _ h'; cases h')
      have hgR := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx1 (some (d ⟨depth.val, hd7⟩).val)
        (by intro _ h'; cases h'; exact hcw ⟨depth.val, hd7⟩)
      dsimp only [depth, idx0, idx1] at hgL hgR hroot
      simp only [hd7', ↓reduceDIte, hev, ↓reduceIte]
      have hsL : (if hj : BGS_L - 1 - height < 7 then (if tl / 2 ^ height = 2 * base + 1 then some (d ⟨BGS_L - 1 - height, hj⟩).val else none) else none) = none := by
        rw [dif_pos hd7', if_neg (by omega)]
      have hsR : (if hj : BGS_L - 1 - height < 7 then (if tl / 2 ^ height = 2 * base then some (d ⟨BGS_L - 1 - height, hj⟩).val else none) else none) = some (d ⟨BGS_L - 1 - height, hd7'⟩).val := by
        rw [dif_pos hd7', if_pos hev]
      rw [hsL, hsR]
      rw [hgL, hgR]; simp only [evalWithAnswerFn_pure]; rw [hroot]
      refine ⟨rfl, fun tl' d' htl hd => ?_⟩
      cases htl; cases hd
      simp only [hev, ↓reduceIte, Option.map_some]
      rfl
    · by_cases hodd : tl / 2 ^ height = 2 * base + 1
      · have hgL := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx0 (some (d ⟨depth.val, hd7⟩).val)
          (by intro _ h'; cases h'; exact hcw ⟨depth.val, hd7⟩)
        have hgR := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx1 none (by intro _ h'; cases h')
        dsimp only [depth, idx0, idx1] at hgL hgR hroot
        have hne' : 2 * base + 1 ≠ 2 * base := by omega
        simp only [hd7', ↓reduceDIte, hodd, hne', ↓reduceIte]
        have hsL : (if hj : BGS_L - 1 - height < 7 then (if tl / 2 ^ height = 2 * base + 1 then some (d ⟨BGS_L - 1 - height, hj⟩).val else none) else none) = some (d ⟨BGS_L - 1 - height, hd7'⟩).val := by
          rw [dif_pos hd7', if_pos hodd]
        have hsR : (if hj : BGS_L - 1 - height < 7 then (if tl / 2 ^ height = 2 * base then some (d ⟨BGS_L - 1 - height, hj⟩).val else none) else none) = none := by
          rw [dif_pos hd7', if_neg hev]
        rw [hsL, hsR]
        rw [hgL, hgR]; simp only [evalWithAnswerFn_pure]; rw [hroot]
        refine ⟨rfl, fun tl' d' htl hd => ?_⟩
        cases htl; cases hd
        simp only [hodd, hne', ↓reduceIte, Option.map_some]
        rfl
      · have hgL := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx0 none (by intro _ h'; cases h')
        have hgR := eval_bgsGuardWithSave_edge_honest hag pos s owner depth idx1 none (by intro _ h'; cases h')
        dsimp only [depth, idx0, idx1] at hgL hgR hroot
        simp only [hev, hodd, ↓reduceIte]
        have hsL : (if hj : BGS_L - 1 - height < 7 then (if tl / 2 ^ height = 2 * base + 1 then some (d ⟨BGS_L - 1 - height, hj⟩).val else none) else none) = none := by
          rw [dif_pos hd7', if_neg hodd]
        have hsR : (if hj : BGS_L - 1 - height < 7 then (if tl / 2 ^ height = 2 * base then some (d ⟨BGS_L - 1 - height, hj⟩).val else none) else none) = none := by
          rw [dif_pos hd7', if_neg hev]
        rw [hsL, hsR]
        rw [hgL, hgR]; simp only [evalWithAnswerFn_pure]; rw [hroot]
        refine ⟨rfl, fun tl' d' htl hd => ?_⟩
        cases htl; cases hd
        simp only [hev, hodd, ↓reduceIte]

theorem eval_bgsOwnerSubtreeM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_T)
    (rNext : Option (List Node))
    (hrNext : (hlast : s.val + 1 < BGS_R) →
      rNext = some ((List.finRange BGS_T).map fun lf => v.nv (bgsOwnerRootSite pos ⟨s.val + 1, hlast⟩ lf)))
    (hrNone : ¬ s.val + 1 < BGS_R → rNext = none)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) :
    ∀ (k : Nat) (hk : k < BGS_L) (base : Nat) (hbase : base < 2 ^ (BGS_L - (k + 1))),
      let res := evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos.val s.val owner.val rNext targetLeaf cw k base)
      res.1 = v.nv (bgsTreeNodeSite pos s owner (k + 1) base (by have := bgsL_eq; omega) hbase) ∧
      (∀ (tl : Fin BGS_T) (d : BgsDigits), targetLeaf = some tl.val → cw = some d → tl.val / 2 ^ (k + 1) = base →
        res.2 = ((List.finRange (k + 1)).map fun i =>
          let depth : Fin BGS_L := ⟨BGS_L - 1 - k + i.val, by have := i.isLt; have := bgsL_eq; omega⟩
          labelNode v (bgsEdgeLabel pos s owner depth
            ⟨siblingIdx (tl.val / 2 ^ (BGS_L - 1 - depth.val)), by
              have h1 := siblingIdx_div_pow_lt (h := BGS_L) (lvl := BGS_L - 1 - depth.val)
                (Nat.lt_of_lt_of_eq tl.isLt bgsT_eq)
                (by have := depth.isLt; have := bgsL_eq; omega)
              rwa [show BGS_L - (BGS_L - 1 - depth.val) = depth.val + 1 by have := depth.isLt; have := bgsL_eq; omega] at h1⟩
            (bgsCap depth.val - (d ⟨depth.val, by have := depth.isLt; have := bgsL_eq; omega⟩).val)
            (Nat.sub_le _ _))) ++
          [labelNode v (bgsLeafLabel pos s owner tl
            (bgsCap BGS_L - (d ⟨6, by decide⟩).val) (Nat.sub_le _ _))]) := by
  intro k
  induction k with
  | zero =>
    intro hk0 base hbase
    have hbase32 : base < 32 := by simpa [BGS_L] using hbase
    have hbasePair : base < BGS_T / 2 := by simpa [BGS_T] using hbase32
    let pairFin : Fin (BGS_T / 2) := ⟨base, hbasePair⟩
    let lf0 : Fin BGS_T := ⟨2 * base, by unfold BGS_T; omega⟩
    let lf1 : Fin BGS_T := ⟨2 * base + 1, by unfold BGS_T; omega⟩
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hprf0 : seedNode ((h (wireBgsPrf pos.val 0 s.val owner.val base skSeed)).extractLsb' 0 128) =
        seedNode (v.sv (.bgs pos s owner lf0)) := by
      congr 1; exact hag.prfBgsLo pos s owner pairFin
    have hprf1 : seedNode ((h (wireBgsPrf pos.val 0 s.val owner.val base skSeed)).extractLsb' 128 128) =
        seedNode (v.sv (.bgs pos s owner lf1)) := by
      congr 1; exact hag.prfBgsHi pos s owner pairFin
    rw [hprf0, hprf1]
    have hlSpec := eval_bgsLeafOneM_honest hag pos s owner lf0 rNext hrNext hrNone targetLeaf cw hcw
    have hrSpec := eval_bgsLeafOneM_honest hag pos s owner lf1 rNext hrNext hrNone targetLeaf cw hcw
    generalize hlEq : evalWithAnswerFn h (bgsLeafOneM pos.val s.val owner.val (2 * base) rNext targetLeaf cw
      (seedNode (v.sv (.bgs pos s owner lf0)))) = lRes at hlSpec ⊢
    generalize hrEq : evalWithAnswerFn h (bgsLeafOneM pos.val s.val owner.val (2 * base + 1) rNext targetLeaf cw
      (seedNode (v.sv (.bgs pos s owner lf1)))) = rRes at hrSpec ⊢
    rcases lRes with ⟨lNd, lSv⟩
    rcases rRes with ⟨rNd, rSv⟩
    dsimp only at hlSpec hrSpec ⊢
    obtain ⟨hlNd, hlSv⟩ := Prod.mk.inj hlSpec
    obtain ⟨hrNd, hrSv⟩ := Prod.mk.inj hrSpec
    rw [hlNd, hrNd]
    let depth5 : Fin BGS_L := ⟨5, by decide⟩
    let idx0 : Fin (2 ^ (depth5.val + 1)) := ⟨2 * base, by simpa [depth5] using show 2 * base < 64 by omega⟩
    let idx1 : Fin (2 ^ (depth5.val + 1)) := ⟨2 * base + 1, by simpa [depth5] using show 2 * base + 1 < 64 by omega⟩
    refine ⟨(eval_bgsMergeEdgeM_honest hag pos s owner 0 hk0 base hbase targetLeaf cw hcw
      (v.nv (.bgsLeaf pos s owner lf0)) (v.nv (.bgsLeaf pos s owner lf1))
      _ _ rfl rfl).1, fun tl d htl hcwEq hdiv => ?_⟩
    subst htl hcwEq
    have hcases : tl.val = 2 * base ∨ tl.val = 2 * base + 1 := by simp at hdiv; omega
    have hfin1 : List.finRange 1 = [⟨0, by decide⟩] := by decide
    rw [(eval_bgsMergeEdgeM_honest hag pos s owner 0 hk0 base hbase (some tl.val) (some d) hcw
      (v.nv (.bgsLeaf pos s owner lf0)) (v.nv (.bgsLeaf pos s owner lf1))
      _ _ rfl rfl).2 tl.val d rfl rfl, hlSv, hrSv]
    simp only [hfin1, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      bgsL_eq, Nat.reduceSub, Nat.add_zero]
    rcases hcases with h0 | h1
    · have hev : tl.val / 2 ^ 0 = 2 * base := by simp [h0]
      simp only [hev, ↓reduceIte]
      have htlLf : tl = lf0 := Fin.ext h0
      apply congrArg₂ List.cons
      · congr 1; simp [siblingIdx_two_mul]
      · simp only [htlLf, ↓reduceIte]
    · have hodd : tl.val / 2 ^ 0 = 2 * base + 1 := by simp [h1]
      simp only [hodd, Nat.succ_ne_self, ↓reduceIte]
      have htlLf : tl = lf1 := Fin.ext h1
      apply congrArg₂ List.cons
      · congr 1; simp [siblingIdx_two_mul_add_one]
      · simp only [htlLf, ↓reduceIte]
  | succ k ih =>
    intro hk base hbase
    have hk' : k < BGS_L := by omega
    have hbaseL : 2 * base < 2 ^ (BGS_L - (k + 1)) := by
      have hpow : 2 ^ (BGS_L - (k + 1)) = 2 * 2 ^ (BGS_L - (k + 1 + 1)) := by
        rw [show BGS_L - (k + 1) = (BGS_L - (k + 1 + 1)) + 1 by have := bgsL_eq; omega, pow_succ, Nat.mul_comm]
      omega
    have hbaseR : 2 * base + 1 < 2 ^ (BGS_L - (k + 1)) := by
      have hpow : 2 ^ (BGS_L - (k + 1)) = 2 * 2 ^ (BGS_L - (k + 1 + 1)) := by
        rw [show BGS_L - (k + 1) = (BGS_L - (k + 1 + 1)) + 1 by have := bgsL_eq; omega, pow_succ, Nat.mul_comm]
      omega
    have hL := ih hk' (2 * base) hbaseL
    have hR := ih hk' (2 * base + 1) hbaseR
    unfold bgsOwnerSubtreeM
    simp only [evalWithAnswerFn_bind]
    generalize hLEq : evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos.val s.val owner.val rNext targetLeaf cw k (2 * base)) = lRes at hL ⊢
    generalize hREq : evalWithAnswerFn h (bgsOwnerSubtreeM skSeed pos.val s.val owner.val rNext targetLeaf cw k (2 * base + 1)) = rRes at hR ⊢
    rcases lRes with ⟨lNd, svL⟩
    rcases rRes with ⟨rNd, svR⟩
    dsimp only at hL hR ⊢
    let depth : Fin BGS_L := ⟨BGS_L - 1 - (k + 1), by have := bgsL_eq; omega⟩
    let idx0 : Fin (2 ^ (depth.val + 1)) := ⟨2 * base, by
      have : BGS_L - (k + 1) = depth.val + 1 := by dsimp [depth]; have := bgsL_eq; omega
      rwa [← this]⟩
    let idx1 : Fin (2 ^ (depth.val + 1)) := ⟨2 * base + 1, by
      have : BGS_L - (k + 1) = depth.val + 1 := by dsimp [depth]; have := bgsL_eq; omega
      rwa [← this]⟩
    have hndL : lNd = labelNode v (bgsEdgeLabel pos s owner depth idx0 0 (Nat.zero_le _)) := by
      rw [hL.1]; unfold bgsEdgeLabel
      have hne5 : depth.val ≠ 5 := by dsimp [depth]; have := bgsL_eq; omega
      simp only [hne5, ↓reduceDIte, labelNode]
      have hfn : ∀ d1 d2 : Fin BGS_L, d1 = d2 →
          ∀ (i1 : Fin (2 ^ d1.val)) (i2 : Fin (2 ^ d2.val)), i1.val = i2.val →
          labelNode v (.inr (.bgsNode pos s owner d1 i1)) =
          labelNode v (.inr (.bgsNode pos s owner d2 i2)) := by
        rintro d1 _ rfl i1 i2 hi; cases Fin.ext hi; rfl
      exact hfn _ _ (Fin.ext (by dsimp [depth]; have := bgsL_eq; omega)) _ _ rfl
    have hndR : rNd = labelNode v (bgsEdgeLabel pos s owner depth idx1 0 (Nat.zero_le _)) := by
      rw [hR.1]; unfold bgsEdgeLabel
      have hne5 : depth.val ≠ 5 := by dsimp [depth]; have := bgsL_eq; omega
      simp only [hne5, ↓reduceDIte, labelNode]
      have hfn : ∀ d1 d2 : Fin BGS_L, d1 = d2 →
          ∀ (i1 : Fin (2 ^ d1.val)) (i2 : Fin (2 ^ d2.val)), i1.val = i2.val →
          labelNode v (.inr (.bgsNode pos s owner d1 i1)) =
          labelNode v (.inr (.bgsNode pos s owner d2 i2)) := by
        rintro d1 _ rfl i1 i2 hi; cases Fin.ext hi; rfl
      exact hfn _ _ (Fin.ext (by dsimp [depth]; have := bgsL_eq; omega)) _ _ rfl
    have hm := eval_bgsMergeEdgeM_honest hag pos s owner (k + 1) hk base hbase targetLeaf cw hcw lNd rNd svL svR hndL hndR
    refine ⟨hm.1, fun tl d htl hcwEq hdiv => ?_⟩
    subst htl hcwEq
    have h2 := hm.2 tl.val d rfl rfl
    dsimp only at h2
    have hcases : tl.val / 2 ^ (k + 1) = 2 * base ∨ tl.val / 2 ^ (k + 1) = 2 * base + 1 := by
      have h1 : tl.val / 2 ^ (k + 1 + 1) = (tl.val / 2 ^ (k + 1)) / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
      rw [hdiv] at h1; omega
    have hdivEq : BGS_L - 1 - depth.val = k + 1 := by dsimp [depth]; have := bgsL_eq; omega
    have hfnEdge : ∀ (d1 d2 : Fin BGS_L), d1 = d2 →
        ∀ (n1 : Fin (2 ^ (d1.val + 1))) (n2 : Fin (2 ^ (d2.val + 1))), n1.val = n2.val →
        ∀ (s1 s2 : Nat) hs1 hs2, s1 = s2 →
        labelNode v (bgsEdgeLabel pos s owner d1 n1 s1 hs1) =
        labelNode v (bgsEdgeLabel pos s owner d2 n2 s2 hs2) := by
      rintro d1 _ rfl n1 n2 hn s1 _ _ _ rfl
      have : n1 = n2 := Fin.ext hn
      subst this; rfl
    rw [map_finRange_succ_cons, List.cons_append, h2]
    rcases hcases with heven | hodd
    · have hsvL := hL.2 tl d rfl rfl heven
      rw [if_pos heven, hsvL]
      have hsib : siblingIdx (tl.val / 2 ^ (BGS_L - 1 - depth.val)) = 2 * base + 1 := by
        rw [hdivEq, heven, siblingIdx_two_mul]
      apply congrArg₂ List.cons
      · apply hfnEdge _ _ rfl _ _ hsib.symm _ _ _ _ rfl
      · apply congrArg (· ++ _)
        apply List.map_congr_left; intro i _
        have hdNat : BGS_L - 1 - (k + 1) + (i.val + 1) = BGS_L - 1 - k + i.val := by have := bgsL_eq; omega
        have hdEq : (⟨BGS_L - 1 - (k + 1) + (i.val + 1), by have := i.isLt; have := bgsL_eq; omega⟩ : Fin BGS_L) =
            ⟨BGS_L - 1 - k + i.val, by have := i.isLt; have := bgsL_eq; omega⟩ := Fin.ext hdNat
        refine hfnEdge _ _ hdEq.symm _ _ ?_ _ _ _ _ ?_
        · dsimp only; rw [hdNat]
        · dsimp only; simp only [hdNat]
    · have hne : tl.val / 2 ^ (k + 1) ≠ 2 * base := by omega
      have hsvR := hR.2 tl d rfl rfl hodd
      rw [if_neg hne, if_pos hodd, hsvR]
      have hsib : siblingIdx (tl.val / 2 ^ (BGS_L - 1 - depth.val)) = 2 * base := by
        rw [hdivEq, hodd, siblingIdx_two_mul_add_one]
      apply congrArg₂ List.cons
      · apply hfnEdge _ _ rfl _ _ hsib.symm _ _ _ _ rfl
      · apply congrArg (· ++ _)
        apply List.map_congr_left; intro i _
        have hdNat : BGS_L - 1 - (k + 1) + (i.val + 1) = BGS_L - 1 - k + i.val := by have := bgsL_eq; omega
        have hdEq : (⟨BGS_L - 1 - (k + 1) + (i.val + 1), by have := i.isLt; have := bgsL_eq; omega⟩ : Fin BGS_L) =
            ⟨BGS_L - 1 - k + i.val, by have := i.isLt; have := bgsL_eq; omega⟩ := Fin.ext hdNat
        refine hfnEdge _ _ hdEq.symm _ _ ?_ _ _ _ _ ?_
        · dsimp only; rw [hdNat]
        · dsimp only; simp only [hdNat]

theorem eval_bgsOwnerTreeM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_T)
    (rNext : Option (List Node))
    (hrNext : (hlast : s.val + 1 < BGS_R) →
      rNext = some ((List.finRange BGS_T).map fun lf => v.nv (bgsOwnerRootSite pos ⟨s.val + 1, hlast⟩ lf)))
    (hrNone : ¬ s.val + 1 < BGS_R → rNext = none)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (hcw : validBgsCw cw) :
    let res := evalWithAnswerFn h (bgsOwnerTreeM skSeed pos.val s.val owner.val rNext targetLeaf cw)
    res.1 = v.nv (bgsOwnerRootSite pos s owner) ∧
    (∀ (tl : Fin BGS_T) (d : BgsDigits), targetLeaf = some tl.val → cw = some d →
      res.2 = bgsSavedNodes v pos s owner tl d) := by
  have hsub := eval_bgsOwnerSubtreeM_honest hag pos s owner rNext hrNext hrNone targetLeaf cw hcw 5 (by decide) 0 (by decide)
  have htop6 : bgsTreeNodeSite pos s owner (5 + 1) 0 (by decide) (by decide) = bgsOwnerRootSite pos s owner :=
    bgsTreeNodeSite_top pos s owner
  refine ⟨?_, fun tl d htl hcwEq => ?_⟩
  · dsimp only [bgsOwnerTreeM]
    exact hsub.1.trans (congrArg v.nv htop6)
  · have hdiv : tl.val / 2 ^ 6 = 0 := Nat.div_eq_of_lt (by simpa [BGS_T] using tl.isLt)
    have hres := hsub.2 tl d htl hcwEq hdiv
    dsimp only [bgsOwnerTreeM]
    refine hres.trans ?_
    unfold bgsSavedNodes bgsSavedEdges
    congr 1

theorem eval_bgsBuildLayerOwnersM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R)
    (rNext : Option (List Node))
    (hrNext : (hlast : s.val + 1 < BGS_R) →
      rNext = some ((List.finRange BGS_T).map fun lf => v.nv (bgsOwnerRootSite pos ⟨s.val + 1, hlast⟩ lf)))
    (hrNone : ¬ s.val + 1 < BGS_R → rNext = none)
    (openOwner tl : Fin BGS_T) (cw : BgsDigits) (hcw : validBgsCw (some cw)) :
    evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos.val s.val rNext openOwner.val tl.val cw BGS_T [] []) =
      ((List.finRange BGS_T).map (fun owner => v.nv (bgsOwnerRootSite pos s owner)),
       bgsSavedNodes v pos s openOwner tl cw) := by
  have hinv : ∀ (rem : Nat) (hrem : rem ≤ BGS_T) (roots saved : List Node),
      roots = (List.finRange (BGS_T - rem)).reverse.map (fun owner =>
        v.nv (bgsOwnerRootSite pos s ⟨owner.val, by unfold BGS_T at hrem ⊢; omega⟩)) →
      (openOwner.val < BGS_T - rem → saved = bgsSavedNodes v pos s openOwner tl cw) →
      evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos.val s.val rNext openOwner.val tl.val cw rem roots saved) =
        ((List.finRange BGS_T).map (fun owner => v.nv (bgsOwnerRootSite pos s owner)),
         bgsSavedNodes v pos s openOwner tl cw) := by
    intro rem
    induction rem with
    | zero =>
      intro _ roots saved hroots hsaved
      simp only [bgsBuildLayerOwnersM, evalWithAnswerFn_pure, Nat.sub_zero] at hroots hsaved ⊢
      refine Prod.ext ?_ (hsaved openOwner.isLt)
      rw [hroots, ← List.map_reverse, List.reverse_reverse]
    | succ rem ih =>
      intro hrem roots saved hroots hsaved
      unfold bgsBuildLayerOwnersM
      simp only [evalWithAnswerFn_bind]
      set own := BGS_T - (rem + 1)
      have hownLt : own < BGS_T := by dsimp only [own]; unfold BGS_T at hrem ⊢; omega
      let ownFin : Fin BGS_T := ⟨own, hownLt⟩
      have hcw' : validBgsCw (if own = openOwner.val then some cw else none) := by
        split_ifs; exact hcw; trivial
      have hspec := eval_bgsOwnerTreeM_honest hag pos s ownFin rNext hrNext hrNone
        (if own = openOwner.val then some tl.val else none)
        (if own = openOwner.val then some cw else none) hcw'
      dsimp only at hspec
      apply ih (by omega)
      · have hfn : ∀ m (hm : m ≤ BGS_T), m = (BGS_T - (rem + 1)) + 1 →
            (List.finRange m).reverse.map (fun owner : Fin m =>
              v.nv (bgsOwnerRootSite pos s ⟨owner.val, by omega⟩)) =
            v.nv (bgsOwnerRootSite pos s ownFin) ::
              (List.finRange (BGS_T - (rem + 1))).reverse.map (fun owner =>
                v.nv (bgsOwnerRootSite pos s ⟨owner.val, by unfold BGS_T at hrem ⊢; omega⟩)) := by
          intro m hm hmEq; subst hmEq; rw [reverse_map_finRange_succ]
        rw [hspec.1, hroots, hfn (BGS_T - rem) (by omega) (by unfold BGS_T at hrem ⊢; omega)]
      · intro hlt
        by_cases heq : own = openOwner.val
        · simp only [heq, ↓reduceIte]
          have hownEq : ownFin = openOwner := Fin.ext heq
          have h1 := hspec.2 tl cw (by simp [heq]) (by simp [heq])
          simpa [heq, hownEq] using h1
        · simp only [heq, ↓reduceIte]
          exact hsaved (by unfold BGS_T at hrem ⊢; omega)
  exact hinv BGS_T le_rfl [] [] (by simp) (by intro h'; unfold BGS_T at h'; omega)

private theorem flatMap_finRange_succ {α : Type} (n : Nat) (f : Fin (n + 1) → List α) :
    (List.finRange (n + 1)).flatMap f =
      (List.finRange n).flatMap (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ f ⟨n, Nat.lt_succ_self n⟩ := by
  have hfr : List.finRange (n + 1) =
      (List.finRange n).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [⟨n, Nat.lt_succ_self n⟩] := by
    simpa using map_finRange_succ n id
  rw [hfr, List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem eval_bgsSignLayersM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (gd : GoodDigest) :
    evalWithAnswerFn h (bgsSignLayersM skSeed gd BGS_R none []) =
      ((List.finRange BGS_T).map (fun owner => v.nv (bgsOwnerRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨0, by decide⟩ owner)),
       (List.finRange BGS_R).flatMap fun k =>
         canonicalBgsLayerNodes v gd ⟨BGS_R - 1 - k.val, by have := k.isLt; have := bgsR_eq; omega⟩) := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  have hinv : ∀ (rem : Nat) (hrem : rem ≤ BGS_R) (rNext : Option (List Node)) (acc : List Node),
      (∀ hlast : rem < BGS_R,
        rNext = some ((List.finRange BGS_T).map fun lf => v.nv (bgsOwnerRootSite pos ⟨rem, hlast⟩ lf))) →
      (rem = BGS_R → rNext = none) →
      acc = (List.finRange (BGS_R - rem)).flatMap (fun k =>
        canonicalBgsLayerNodes v gd ⟨BGS_R - 1 - k.val, by have := k.isLt; have := bgsR_eq; omega⟩) →
      evalWithAnswerFn h (bgsSignLayersM skSeed gd rem rNext acc) =
        ((List.finRange BGS_T).map (fun owner => v.nv (bgsOwnerRootSite pos ⟨0, by decide⟩ owner)),
         (List.finRange BGS_R).flatMap fun k =>
           canonicalBgsLayerNodes v gd ⟨BGS_R - 1 - k.val, by have := k.isLt; have := bgsR_eq; omega⟩) := by
    intro rem
    induction rem with
    | zero =>
      intro _ rNext acc hnext _ hacc
      unfold bgsSignLayersM
      simp only [evalWithAnswerFn_pure, hnext (by decide), Option.getD_some]
      rw [hacc]
      rfl
    | succ rem ih =>
      intro hrem rNext acc hnext htop hacc
      unfold bgsSignLayersM
      have hsLt : rem < BGS_R := by have := bgsR_eq; omega
      let s : Fin BGS_R := ⟨rem, hsLt⟩
      simp only [hsLt, ↓reduceDIte, evalWithAnswerFn_bind]
      have hopen : (if hs : rem = 0 then gd.uIdx.val
          else if hsLt' : rem - 1 < BGS_R then (gd.leaves ⟨rem - 1, hsLt'⟩).val
          else 0) = (bgsOpenOwner gd s).val := by
        simp only [bgsOpenOwner, openOwner, s]
        by_cases h0 : rem = 0
        · simp [h0]
        · have h1 : rem - 1 < BGS_R := by omega
          simp [h0, h1]
      have hcw : validBgsCw (some (bgsUnrank (gd.ranks s))) := validBgsCw_unrank _
      have hb := eval_bgsBuildLayerOwnersM_honest hag pos s rNext
        (fun hlast => hnext (by simpa [s] using hlast))
        (fun hnot => htop (by dsimp only [s] at hnot; have := bgsR_eq; omega))
        (bgsOpenOwner gd s) (gd.leaves s) (bgsUnrank (gd.ranks s)) hcw
      have hcan : bgsSavedNodes v pos s (bgsOpenOwner gd s) (gd.leaves s) (bgsUnrank (gd.ranks s)) =
          canonicalBgsLayerNodes v gd s := rfl
      have hb1 : (evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos.val s.val rNext
          (bgsOpenOwner gd s).val (gd.leaves s).val (bgsUnrank (gd.ranks s)) BGS_T [] [])).1 =
          (List.finRange BGS_T).map (fun owner => v.nv (bgsOwnerRootSite pos s owner)) :=
        congrArg Prod.fst hb
      have hb2 : (evalWithAnswerFn h (bgsBuildLayerOwnersM skSeed pos.val s.val rNext
          (bgsOpenOwner gd s).val (gd.leaves s).val (bgsUnrank (gd.ranks s)) BGS_T [] [])).2 =
          canonicalBgsLayerNodes v gd s :=
        (congrArg Prod.snd hb).trans hcan
      rw [← hopen] at hb1 hb2
      rw [hb1, hb2]
      apply ih (by omega)
      · intro _; rfl
      · intro hcon; have := bgsR_eq; omega
      · have hsEq : (⟨BGS_R - 1 - (BGS_R - (rem + 1)), by have := bgsR_eq; omega⟩ : Fin BGS_R) = s := by
          exact Fin.ext (by dsimp only [s]; have := bgsR_eq; omega)
        have hfn : ∀ m (hmEq : m = (BGS_R - (rem + 1)) + 1),
            (List.finRange m).flatMap (fun k : Fin m =>
              canonicalBgsLayerNodes v gd ⟨BGS_R - 1 - k.val, by have := k.isLt; have := bgsR_eq; omega⟩) =
            (List.finRange (BGS_R - (rem + 1))).flatMap (fun k =>
              canonicalBgsLayerNodes v gd ⟨BGS_R - 1 - k.val, by have := k.isLt; have := bgsR_eq; omega⟩) ++
            canonicalBgsLayerNodes v gd s := by
          rintro m rfl
          rw [flatMap_finRange_succ]
          exact congrArg₂ (· ++ ·) rfl (congrArg (canonicalBgsLayerNodes v gd) hsEq)
        rw [hacc, ← hfn (BGS_R - rem) (by have := bgsR_eq; omega)]
  exact hinv BGS_R le_rfl none [] (fun h => by have := bgsR_eq; omega) (fun _ => rfl) (by simp [bgsR_eq])

private theorem eval_bgsMerklePairM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL))
    (height : Fin BGS_U) :
    ∀ (idx curLen : Nat) (hcur : 2 * (idx + curLen) ≤ 2 ^ (BGS_U - height.val))
      (cur acc : List Node),
      cur = (List.finRange (2 * curLen)).map (fun j =>
        siteVal v (bgsMerkleSite pos height.val (2 * idx + j.val) (le_of_lt height.isLt) (by omega))) →
      acc = (List.finRange idx).reverse.map (fun j =>
        siteVal v (bgsMerkleSite pos (height.val + 1) j.val height.isLt (by
          have := j.isLt; rw [show BGS_U - (height.val + 1) = BGS_U - 1 - height.val by omega]
          have : 2 ^ (BGS_U - height.val) = 2 * 2 ^ (BGS_U - 1 - height.val) := by
            rw [show BGS_U - height.val = (BGS_U - 1 - height.val) + 1 by have := height.isLt; omega, pow_succ, Nat.mul_comm]
          omega))) →
      evalWithAnswerFn h (bgsMerklePairM pos.val height.val idx cur acc) =
        (List.finRange (idx + curLen)).map (fun j =>
          siteVal v (bgsMerkleSite pos (height.val + 1) j.val height.isLt (by
            have := j.isLt
            have : 2 ^ (BGS_U - height.val) = 2 * 2 ^ (BGS_U - 1 - height.val) := by
              rw [show BGS_U - height.val = (BGS_U - 1 - height.val) + 1 by have := height.isLt; omega, pow_succ, Nat.mul_comm]
            rw [show BGS_U - (height.val + 1) = BGS_U - 1 - height.val by omega]; omega))) := by
  intro idx curLen
  induction curLen generalizing idx with
  | zero =>
    intro hcur cur acc hcurEq haccEq
    have hnil : cur = [] := by simp [hcurEq]
    subst hnil
    simp only [bgsMerklePairM, evalWithAnswerFn_pure, Nat.add_zero]
    rw [haccEq, ← List.map_reverse, List.reverse_reverse]
  | succ curLen ih =>
    intro hcur cur acc hcurEq haccEq
    have h2 : 2 * (curLen + 1) = (2 * curLen + 1) + 1 := by omega
    have hcur1 : cur = (List.finRange ((2 * curLen + 1) + 1)).map (fun j =>
        siteVal v (bgsMerkleSite pos height.val (2 * idx + j.val) (le_of_lt height.isLt) (by omega))) := by
      rw [hcurEq]; exact map_finRange_congr h2 _ _ (fun _ _ _ => rfl)
    rw [hcur1, map_finRange_succ_cons, map_finRange_succ_cons]
    dsimp only
    unfold bgsMerklePairM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hidxLt : idx < 2 ^ (BGS_U - 1 - height.val) := by
      have : 2 ^ (BGS_U - height.val) = 2 * 2 ^ (BGS_U - 1 - height.val) := by
        rw [show BGS_U - height.val = (BGS_U - 1 - height.val) + 1 by have := height.isLt; omega, pow_succ, Nat.mul_comm]
      omega
    have hnode : nz (bgsMerkleNarrow (height.val + 1)) (ansNode (h (wireBgsMerkle pos.val 0 height.val idx
        (siteVal v (bgsMerkleSite pos height.val (2 * idx + 0) (le_of_lt height.isLt) (by omega)))
        (siteVal v (bgsMerkleSite pos height.val (2 * idx + (0 + 1)) (le_of_lt height.isLt) (by omega)))))) =
        siteVal v (.bgsMerkle pos height ⟨idx, hidxLt⟩) := by
      have hq : wireBgsMerkle pos.val 0 height.val idx
          (siteVal v (bgsMerkleSite pos height.val (2 * idx + 0) (le_of_lt height.isLt) (by omega)))
          (siteVal v (bgsMerkleSite pos height.val (2 * idx + (0 + 1)) (le_of_lt height.isLt) (by omega))) =
          canonicalQuery v (.bgsMerkle pos height ⟨idx, hidxLt⟩) := by
        simpa using (canonicalQuery_bgsMerkle v pos height ⟨idx, hidxLt⟩).symm
      rw [hq]; exact siteAns_nz hag (.bgsMerkle pos height ⟨idx, hidxLt⟩)
    rw [hnode]
    have hih := ih (idx + 1) (by omega)
      ((List.finRange (2 * curLen)).map fun j =>
        siteVal v (bgsMerkleSite pos height.val (2 * (idx + 1) + j.val) (le_of_lt height.isLt) (by omega)))
      (siteVal v (.bgsMerkle pos height ⟨idx, hidxLt⟩) :: acc)
      rfl
      (by rw [haccEq, reverse_map_finRange_succ]; rfl)
    have hrest : (List.finRange (2 * curLen)).map (fun j =>
        siteVal v (bgsMerkleSite pos height.val (2 * idx + (j.val + 1 + 1)) (le_of_lt height.isLt) (by omega))) =
        (List.finRange (2 * curLen)).map (fun j =>
        siteVal v (bgsMerkleSite pos height.val (2 * (idx + 1) + j.val) (le_of_lt height.isLt) (by omega))) := by
      apply List.map_congr_left; intro j _
      congr 1; congr 1; omega
    rw [hrest, hih]
    apply map_finRange_congr (by omega)
    intro i _ _; rfl

theorem eval_bgsMerkleReduceM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL)) (uIdx : Fin BGS_O) :
    ∀ (rem height : Nat) (hrm : height + rem = BGS_U)
      (cur auth : List Node),
      cur = (List.finRange (2 ^ rem)).map (fun j =>
        siteVal v (bgsMerkleSite pos height j.val (by omega) (by rw [show BGS_U - height = rem by omega]; exact j.isLt))) →
      auth = (List.finRange height).reverse.map (fun h0 =>
        siteVal v (bgsMerkleSite pos h0.val (siblingIdx (uIdx.val / 2 ^ h0.val)) (le_of_lt (by omega))
          (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega)))) →
      evalWithAnswerFn h (bgsMerkleReduceM pos.val rem height (uIdx.val / 2 ^ height) cur auth) =
        (v.nv (forestRootSite pos), bgsMerkleAuthPath v pos uIdx) := by
  intro rem
  induction rem with
  | zero =>
    intro height hrm cur auth hcur hauth
    have hfin1 : List.finRange (2 ^ 0) = [⟨0, by decide⟩] := by decide
    have hcur1 : cur = [v.nv (forestRootSite pos)] := by
      rw [hcur, hfin1, List.map_cons, List.map_nil]
      have hhe : height = BGS_U := by omega
      subst hhe
      exact congrArg (fun x => [x]) (siteVal_forestRoot v pos)
    rw [hcur1]
    unfold bgsMerkleReduceM
    simp only [evalWithAnswerFn_pure, List.headD_cons]
    refine Prod.ext rfl ?_
    rw [hauth, ← List.map_reverse, List.reverse_reverse]
    have hhe : height = BGS_U := by omega
    subst hhe
    rfl
  | succ rem ih =>
    intro height hrm cur auth hcur hauth
    have hltU : height < BGS_U := by omega
    let hFin : Fin BGS_U := ⟨height, hltU⟩
    have hidxLt : uIdx.val / 2 ^ height < 2 ^ (rem + 1) := by
      have h1 := div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega : height ≤ BGS_U)
      rwa [show BGS_U - height = rem + 1 by omega] at h1
    have hsibLt : siblingIdx (uIdx.val / 2 ^ height) < 2 ^ (rem + 1) :=
      siblingIdx_lt_pow (by omega) hidxLt
    have hx1 : (uIdx.val / 2 ^ height) ^^^ 1 = siblingIdx (uIdx.val / 2 ^ height) := by
      unfold siblingIdx
      by_cases hev : (uIdx.val / 2 ^ height) % 2 = 0
      · have : ∃ k, uIdx.val / 2 ^ height = 2 * k := ⟨(uIdx.val / 2 ^ height) / 2, by omega⟩
        rcases this with ⟨k, hk⟩
        rw [hk, two_mul_xor_one]; simp
      · have : ∃ k, uIdx.val / 2 ^ height = 2 * k + 1 := ⟨(uIdx.val / 2 ^ height) / 2, by omega⟩
        rcases this with ⟨k, hk⟩
        rw [hk, two_mul_add_one_xor_one]; simp
    have hsibVal : cur.getD ((uIdx.val / 2 ^ height) ^^^ 1) 0 =
        siteVal v (bgsMerkleSite pos height (siblingIdx (uIdx.val / 2 ^ height)) (le_of_lt hltU)
          (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) hltU)) := by
      rw [hx1, hcur, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by simp [hsibLt]), Option.map_some, Option.getD_some,
          List.getElem_finRange]
      rfl
    have hcurPow : 2 ^ (rem + 1) = 2 * 2 ^ rem := by rw [pow_succ, Nat.mul_comm]
    have hcur' : cur = (List.finRange (2 * 2 ^ rem)).map (fun j =>
        siteVal v (bgsMerkleSite pos hFin.val (2 * 0 + j.val) (le_of_lt hFin.isLt) (by
          rw [show BGS_U - hFin.val = rem + 1 by dsimp [hFin]; omega]
          have := j.isLt; omega))) := by
      rw [hcur]
      exact map_finRange_congr hcurPow _ _ (fun i _ _ => by simp [hFin])
    have hpair := eval_bgsMerklePairM_honest hag pos hFin 0 (2 ^ rem) (by
      rw [Nat.zero_add, ← hcurPow, show BGS_U - hFin.val = rem + 1 by dsimp [hFin]; omega])
      cur [] hcur' (by simp)
    unfold bgsMerkleReduceM
    simp only [evalWithAnswerFn_bind]
    rw [hpair, hsibVal]
    have hdiv2 : (uIdx.val / 2 ^ height) / 2 = uIdx.val / 2 ^ (height + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [hdiv2]
    refine ih (height + 1) (by omega) _ _ ?_ ?_
    · apply map_finRange_congr (by simp)
      intro i _ _; rfl
    · rw [hauth, reverse_map_finRange_succ height (fun h0 =>
        siteVal v (bgsMerkleSite pos h0.val (siblingIdx (uIdx.val / 2 ^ h0.val)) (by omega)
          (siblingIdx_div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega))))]

theorem eval_bgsSignFtsM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (gd : GoodDigest) :
    evalWithAnswerFn h (bgsSignFtsM skSeed gd) =
      (v.nv (forestRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩), canonicalBgsFtsNodes v gd) := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  unfold bgsSignFtsM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [eval_bgsSignLayersM_honest hag gd]
  dsimp only
  have hcur : (List.finRange BGS_T).map (fun owner => v.nv (bgsOwnerRootSite pos ⟨0, by decide⟩ owner)) =
      (List.finRange (2 ^ BGS_U)).map (fun j =>
        siteVal v (bgsMerkleSite pos 0 j.val (by decide) (by rw [Nat.sub_zero]; exact j.isLt))) := by
    apply map_finRange_congr (by decide : BGS_T = 2 ^ BGS_U)
    intro i _ _; rfl
  have hm := eval_bgsMerkleReduceM_honest hag pos gd.uIdx BGS_U 0 (by decide) _ [] hcur (by simp)
  simp only [pow_zero, Nat.div_one] at hm
  rw [hm]
  rfl

theorem eval_chainM_ht_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) :
    ∀ steps start (hle : start + steps ≤ htW l.val - 1),
      evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val start steps
        (labelNode v (htChainLabel l tree leaf ci start (by omega)))) =
      labelNode v (htChainLabel l tree leaf ci (start + steps) hle) := by
  intro steps
  induction steps with
  | zero => intro start _; simp only [chainM, evalWithAnswerFn_pure, Nat.add_zero]
  | succ steps ih =>
    intro start hle
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hstep : ansNode (h (wireF l.val tree.val leaf.val ci.val start
        (labelNode v (htChainLabel l tree leaf ci start (by omega))))) =
        labelNode v (htChainLabel l tree leaf ci (start + 1) (by omega)) := by
      rw [← canonicalQuery_htF v l tree leaf ci ⟨start, by omega⟩, hag.site]
      rfl
    rw [hstep]
    have hih := ih (start + 1) (by omega)
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    rw [hih]; simp only [hadd]

private theorem eval_chainWithSave_ht_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val))
    (saveV : Option (Nat → Nat)) (hsv : validSaveV l.val saveV) :
    evalWithAnswerFn h (chainWithSave l.val tree.val leaf.val ci.val (htW l.val - 1) saveV
      (seedNode (v.sv (.ht l tree leaf ci)))) =
    (labelNode v (htChainLabel l tree leaf ci (htW l.val - 1) le_rfl),
     match saveV with
     | none => none
     | some vf => some (labelNode v (htChainLabel l tree leaf ci (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))) := by
  cases saveV with
  | none =>
    simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hc := eval_chainM_ht_honest hag l tree leaf ci (htW l.val - 1) 0 (by simp)
    simp only [Nat.zero_add] at hc
    simpa [htChainLabel, labelNode] using hc
  | some vf =>
    have hle : vf ci.val ≤ htW l.val - 1 := by
      have h0 := hsv ci.val ci.isLt
      have hw := htW_pos l.val
      omega
    simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hc1 := eval_chainM_ht_honest hag l tree leaf ci (htW l.val - 1 - vf ci.val) 0 (by omega)
    simp only [Nat.zero_add] at hc1
    have hmid : evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val 0 (htW l.val - 1 - vf ci.val)
        (seedNode (v.sv (.ht l tree leaf ci)))) =
        labelNode v (htChainLabel l tree leaf ci (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)) := by
      simpa [htChainLabel, labelNode] using hc1
    rw [hmid]
    have hc2 := eval_chainM_ht_honest hag l tree leaf ci (vf ci.val) (htW l.val - 1 - vf ci.val) (by omega)
    have hadd : htW l.val - 1 - vf ci.val + vf ci.val = htW l.val - 1 := Nat.sub_add_cancel hle
    rw [hc2]; simp only [hadd]

theorem eval_leafM_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (saveV : Option (Nat → Nat)) (hsv : validSaveV l.val saveV) :
    evalWithAnswerFn h (leafM skSeed l.val tree.val leaf.val saveV) =
      (siteVal v (.htLeaf l tree leaf),
       match saveV with
       | none => []
       | some vf => htSavedChainsOfFn v l tree leaf vf) := by
  have hgo : ∀ (rem pair : Nat) (hrem : pair + rem = (htL l.val + 1) / 2)
      (ends saved : List Node),
      ends = (List.finRange (min (htL l.val) (2 * pair))).reverse.map (fun ci =>
        labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) →
      saved = (match saveV with
        | none => []
        | some vf => (List.finRange (min (htL l.val) (2 * pair))).reverse.map (fun ci =>
          labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))) →
      evalWithAnswerFn h (leafM.goPairs skSeed l.val tree.val leaf.val saveV (htL l.val) (htW l.val - 1) pair rem ends saved) =
        ((List.finRange (htL l.val)).map (fun ci => labelNode v (htChainLabel l tree leaf ci (htW l.val - 1) le_rfl)),
         match saveV with
         | none => []
         | some vf => htSavedChainsOfFn v l tree leaf vf) := by
    intro rem
    induction rem with
    | zero =>
      intro pair hrem ends saved hends hsaved
      have hmin : min (htL l.val) (2 * pair) = htL l.val := by omega
      simp only [leafM.goPairs, evalWithAnswerFn_pure]
      refine Prod.ext ?_ ?_
      · rw [hends, ← List.map_reverse, List.reverse_reverse]
        exact map_finRange_congr hmin _ _ (fun i _ _ => rfl)
      · cases saveV with
        | none => simp only [hsaved, List.reverse_nil]
        | some vf =>
          dsimp only at hsaved ⊢
          rw [hsaved, ← List.map_reverse, List.reverse_reverse]
          exact map_finRange_congr hmin _ _ (fun i _ _ => rfl)
    | succ rem ih =>
      intro pair hrem ends saved hends hsaved
      have hpLt : pair < (htL l.val + 1) / 2 := by omega
      have h2p : 2 * pair < htL l.val := by omega
      let pairFin : Fin ((htL l.val + 1) / 2) := ⟨pair, hpLt⟩
      let c0 : Fin (htL l.val) := ⟨2 * pair, h2p⟩
      unfold leafM.goPairs
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have hs0 : seedNode ((h (wirePrfHt l.val tree.val leaf.val pair skSeed)).extractLsb' 0 128) =
          seedNode (v.sv (.ht l tree leaf c0)) := by
        congr 1; exact hag.prfHtLo l tree leaf pairFin
      rw [hs0]
      have hc0 := eval_chainWithSave_ht_honest hag l tree leaf c0 saveV hsv
      generalize hce0 : evalWithAnswerFn h (chainWithSave l.val tree.val leaf.val (2 * pair) (htW l.val - 1) saveV
        (seedNode (v.sv (.ht l tree leaf c0)))) = r0 at hc0 ⊢
      rcases r0 with ⟨e0, sv0⟩
      rw [hc0] at *
      cases hc0
      dsimp only at *
      by_cases hci1 : 2 * pair + 1 < htL l.val
      · simp only [hci1, ↓reduceIte, evalWithAnswerFn_bind]
        let c1 : Fin (htL l.val) := ⟨2 * pair + 1, hci1⟩
        have hs1 : seedNode ((h (wirePrfHt l.val tree.val leaf.val pair skSeed)).extractLsb' 128 128) =
            seedNode (v.sv (.ht l tree leaf c1)) := by
          congr 1; exact hag.prfHtHi l tree leaf pairFin hci1
        rw [hs1]
        have hc1 := eval_chainWithSave_ht_honest hag l tree leaf c1 saveV hsv
        generalize hce1 : evalWithAnswerFn h (chainWithSave l.val tree.val leaf.val (2 * pair + 1) (htW l.val - 1) saveV
          (seedNode (v.sv (.ht l tree leaf c1)))) = r1 at hc1 ⊢
        rcases r1 with ⟨e1, sv1⟩
        rw [hc1] at *
        cases hc1
        dsimp only at *
        apply ih (pair + 1) (by omega)
        · rw [hends]
          have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
              (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) =
              (List.finRange (min (htL l.val) (2 * pair))).map
                (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) ++
              [labelNode v (htChainLabel l tree leaf c0 (htW l.val - 1) le_rfl),
               labelNode v (htChainLabel l tree leaf c1 (htW l.val - 1) le_rfl)] := by
            have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = (2 * pair + 1) + 1)
              (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun ci : Fin ((2 * pair + 1) + 1) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun _ _ _ => rfl)
            have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
              (fun ci : Fin (min (htL l.val) (2 * pair)) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun ci : Fin (2 * pair) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun _ _ _ => rfl)
            rw [hA, hB, map_finRange_succ, map_finRange_succ, List.append_assoc]; rfl
          rw [List.map_reverse, List.map_reverse, hStep, List.reverse_append]; rfl
        · cases saveV with
          | none => simp only [hsaved]
          | some vf =>
            dsimp only at hsaved ⊢
            rw [hsaved]
            have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
                (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) =
                (List.finRange (min (htL l.val) (2 * pair))).map
                  (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) ++
                [labelNode v (htChainLabel l tree leaf c0 (htW l.val - 1 - vf (2 * pair)) (Nat.sub_le _ _)),
                 labelNode v (htChainLabel l tree leaf c1 (htW l.val - 1 - vf (2 * pair + 1)) (Nat.sub_le _ _))] := by
              have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = (2 * pair + 1) + 1)
                (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin ((2 * pair + 1) + 1) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ _ => rfl)
              have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
                (fun ci : Fin (min (htL l.val) (2 * pair)) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin (2 * pair) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ _ => rfl)
              rw [hA, hB, map_finRange_succ, map_finRange_succ, List.append_assoc]; rfl
            rw [List.map_reverse, List.map_reverse, hStep, List.reverse_append]; rfl
      · simp only [hci1, ↓reduceIte]
        apply ih (pair + 1) (by omega)
        · rw [hends]
          have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
              (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) =
              (List.finRange (min (htL l.val) (2 * pair))).map
                (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) ++
              [labelNode v (htChainLabel l tree leaf c0 (htW l.val - 1) le_rfl)] := by
            have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = 2 * pair + 1)
              (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun ci : Fin (2 * pair + 1) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun _ _ _ => rfl)
            have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
              (fun ci : Fin (min (htL l.val) (2 * pair)) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun ci : Fin (2 * pair) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun _ _ _ => rfl)
            rw [hA, hB, map_finRange_succ]
          rw [List.map_reverse, List.map_reverse, hStep, List.reverse_append]; rfl
        · cases saveV with
          | none => simp only [hsaved]
          | some vf =>
            dsimp only at hsaved ⊢
            rw [hsaved]
            have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
                (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) =
                (List.finRange (min (htL l.val) (2 * pair))).map
                  (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) ++
                [labelNode v (htChainLabel l tree leaf c0 (htW l.val - 1 - vf (2 * pair)) (Nat.sub_le _ _))] := by
              have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = 2 * pair + 1)
                (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin (2 * pair + 1) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ _ => rfl)
              have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
                (fun ci : Fin (min (htL l.val) (2 * pair)) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin (2 * pair) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ _ => rfl)
              rw [hA, hB, map_finRange_succ]
            rw [List.map_reverse, List.map_reverse, hStep, List.reverse_append]; rfl
  unfold leafM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  have hgo0 := hgo ((htL l.val + 1) / 2) 0 (by simp) [] [] (by simp) (by cases saveV <;> simp)
  generalize hgoEq : evalWithAnswerFn h (leafM.goPairs skSeed l.val tree.val leaf.val saveV (htL l.val) (htW l.val - 1) 0 ((htL l.val + 1) / 2) [] []) = goRes
  rw [hgoEq] at hgo0
  rcases goRes with ⟨ends, saved⟩
  injection hgo0 with hends hsaved
  dsimp only
  have hleafNode : nz (htNarrow l.val 0) (ansNode (h (wireWotsLeaf l.val tree.val leaf.val ends))) =
      siteVal v (.htLeaf l tree leaf) := by
    have hq : wireWotsLeaf l.val tree.val leaf.val ends = canonicalQuery v (.htLeaf l tree leaf) := by
      simp only [canonicalQuery, siteQuery, parents, List.map_map, Function.comp_def, hends]
    rw [hq]; exact siteAns_nz hag (.htLeaf l tree leaf)
  exact Prod.ext hleafNode hsaved

theorem eval_treehashM_ht_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (targetLeaf : Option Nat)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV l.val saveV) :
    ∀ height (hh : height ≤ htHeight l.val) base (hb : base < 2 ^ (htHeight l.val - height)),
      let res := evalWithAnswerFn h (treehashM skSeed l.val tree.val targetLeaf saveV height base)
      res.1 = siteVal v (htTreeLabel l tree height base hh hb) ∧
      ∀ (tl : Fin (2 ^ htHeight l.val)) vf, targetLeaf = some tl.val → saveV = some vf → tl.val / 2 ^ height = base →
        res.2.1 = htAuthPath v l tree tl height hh ∧
        res.2.2 = htSavedChainsOfFn v l tree tl vf := by
  intro height
  induction height with
  | zero =>
    intro hh base hb
    have hlt : base < 2 ^ htHeight l.val := by simpa using hb
    let lf : Fin (2 ^ htHeight l.val) := ⟨base, hlt⟩
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    let sv' : Option (Nat → Nat) := match targetLeaf with | some tl => if tl = base then saveV else none | none => none
    have hsv' : validSaveV l.val sv' := by
      cases targetLeaf with
      | none => trivial
      | some tl =>
        by_cases heq : tl = base
        · simp only [sv', heq, ↓reduceIte]; exact hsv
        · simp only [sv', heq, ↓reduceIte]; trivial
    have hlf := eval_leafM_honest hag l tree lf sv' hsv'
    have hnd : (evalWithAnswerFn h (leafM skSeed l.val tree.val base sv')).1 = siteVal v (.htLeaf l tree lf) :=
      congrArg Prod.fst hlf
    refine ⟨hnd, fun tl vf htl hvf hdiv => ?_⟩
    subst htl hvf
    simp only [pow_zero, Nat.div_one] at hdiv
    have htlEq : tl = lf := Fin.ext hdiv
    subst htlEq
    have hsvEq : sv' = some vf := by dsimp only [sv']; simp [hdiv]
    have hlf2 := eval_leafM_honest hag l tree lf (some vf) hsv
    have hsv2 : (evalWithAnswerFn h (leafM skSeed l.val tree.val base (some vf))).2 =
        htSavedChainsOfFn v l tree lf vf :=
      congrArg Prod.snd hlf2
    exact ⟨by simp [htAuthPath],
      (congrArg (fun s => (evalWithAnswerFn h (leafM skSeed l.val tree.val base s)).2) hsvEq).trans hsv2⟩
  | succ height ih =>
    intro hh base hb
    have hltH : height < htHeight l.val := by omega
    have hPow : 2 ^ (htHeight l.val - height) = 2 * 2 ^ (htHeight l.val - (height + 1)) := by
      rw [show htHeight l.val - height = (htHeight l.val - (height + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
    have hbL : 2 * base < 2 ^ (htHeight l.val - height) := by rw [hPow]; omega
    have hbR : 2 * base + 1 < 2 ^ (htHeight l.val - height) := by rw [hPow]; omega
    have ihL := ih (by omega) (2 * base) hbL
    have ihR := ih (by omega) (2 * base + 1) hbR
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    generalize hLEq : evalWithAnswerFn h (treehashM skSeed l.val tree.val targetLeaf saveV height (2 * base)) = resL at ihL ⊢
    generalize hREq : evalWithAnswerFn h (treehashM skSeed l.val tree.val targetLeaf saveV height (2 * base + 1)) = resR at ihR ⊢
    rcases resL with ⟨lNd, authL, svL⟩
    rcases resR with ⟨rNd, authR, svR⟩
    dsimp only at ihL ihR ⊢
    have hlEq : lNd = siteVal v (htTreeLabel l tree height (2 * base) (by omega) hbL) := ihL.1
    have hrEq : rNd = siteVal v (htTreeLabel l tree height (2 * base + 1) (by omega) hbR) := ihR.1
    have hnode : nz (htNarrow l.val (height + 1)) (ansNode (h (wireH l.val tree.val base height lNd rNd))) =
        siteVal v (htTreeLabel l tree (height + 1) base hh hb) := by
      let hFin : Fin (htHeight l.val) := ⟨height, hltH⟩
      let idxFin : Fin (2 ^ (htHeight l.val - 1 - hFin.val)) :=
        ⟨base, by simpa [hFin, show htHeight l.val - 1 - height = htHeight l.val - (height + 1) by omega] using hb⟩
      have hq : wireH l.val tree.val base height lNd rNd = canonicalQuery v (.htH l tree hFin idxFin) := by
        rw [canonicalQuery_htH, hlEq, hrEq]
      rw [hq]; exact siteAns_nz hag (.htH l tree hFin idxFin)
    have hfst : (evalWithAnswerFn h (match targetLeaf with
        | none => pure (nz (htNarrow l.val (height + 1)) (ansNode (h (wireH l.val tree.val base height lNd rNd))), [], [])
        | some tl =>
            if tl / 2 ^ height = 2 * base then
              pure (nz (htNarrow l.val (height + 1)) (ansNode (h (wireH l.val tree.val base height lNd rNd))), authL ++ [rNd], svL)
            else if tl / 2 ^ height = 2 * base + 1 then
              pure (nz (htNarrow l.val (height + 1)) (ansNode (h (wireH l.val tree.val base height lNd rNd))), authR ++ [lNd], svR)
            else pure (nz (htNarrow l.val (height + 1)) (ansNode (h (wireH l.val tree.val base height lNd rNd))), [], []))).1 =
        siteVal v (htTreeLabel l tree (height + 1) base hh hb) := by
      cases targetLeaf with
      | none => simp [hnode]
      | some tl => dsimp only; split_ifs <;> simp [hnode]
    refine ⟨hfst, fun tl vf htl hvf hdiv => ?_⟩
    subst htl hvf
    dsimp only
    have hcases : tl.val / 2 ^ height = 2 * base ∨ tl.val / 2 ^ height = 2 * base + 1 := by
      have h2 : (tl.val / 2 ^ height) / 2 = base := by rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
      omega
    rcases hcases with hL | hR
    · obtain ⟨haL, hsL⟩ := ihL.2 tl vf rfl rfl hL
      simp only [hL, ↓reduceIte, evalWithAnswerFn_pure]
      refine ⟨?_, hsL⟩
      rw [haL]
      unfold htAuthPath
      rw [map_finRange_succ]
      apply congrArg₂ List.append rfl
      simp only [List.singleton_inj]
      rw [hrEq]
      have hsib : siblingIdx (tl.val / 2 ^ height) = 2 * base + 1 := by rw [hL, siblingIdx_two_mul]
      have hfn : ∀ (a b : Nat) (ha : a < 2 ^ (htHeight l.val - height)) (hb' : b < 2 ^ (htHeight l.val - height)),
          a = b → htTreeLabel l tree height a (by omega) ha = htTreeLabel l tree height b (by omega) hb' := by
        rintro a _ _ _ rfl; rfl
      exact congrArg (siteVal v) (hfn _ _ _ _ hsib.symm)
    · have hne : tl.val / 2 ^ height ≠ 2 * base := by omega
      obtain ⟨haR, hsR⟩ := ihR.2 tl vf rfl rfl hR
      rw [if_neg hne, if_pos hR]; simp only [evalWithAnswerFn_pure]
      refine ⟨?_, hsR⟩
      rw [haR]
      unfold htAuthPath
      rw [map_finRange_succ]
      apply congrArg₂ List.append rfl
      simp only [List.singleton_inj]
      rw [hlEq]
      have hsib : siblingIdx (tl.val / 2 ^ height) = 2 * base := by rw [hR, siblingIdx_two_mul_add_one]
      have hfn : ∀ (a b : Nat) (ha : a < 2 ^ (htHeight l.val - height)) (hb' : b < 2 ^ (htHeight l.val - height)),
          a = b → htTreeLabel l tree height a (by omega) ha = htTreeLabel l tree height b (by omega) hb' := by
        rintro a _ _ _ rfl; rfl
      exact congrArg (siteVal v) (hfn _ _ _ _ hsib.symm)

theorem eval_signHtLoop_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ H_TOTAL))
    (accNodes allNodes : List Node) (ctrsHt : List (BitVec 24))
    (hsg : evalWithAnswerFn h (signHtLoop skSeed D_LAYERS pos.val (v.nv (forestRootSite pos)) accNodes []) =
      some (allNodes, ctrsHt)) :
    ∃ (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      (∀ l : Fin D_LAYERS,
        let w := wotsLeafOfPos l pos
        evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
          (decodeWots l.val) (htMaxCtr l.val) 0) = some (ctrs l, cws l)) ∧
      allNodes = accNodes ++ (List.finRange D_LAYERS).flatMap (fun l =>
        let w := wotsLeafOfPos l pos
        canonicalHtLayerNodes v l w.tree w.leaf (cws l)) ∧
      ctrsHt = (List.finRange D_LAYERS).map (fun l => BitVec.ofNat 24 (ctrs l)) := by
  let searchAt : Fin D_LAYERS → Nat → WotsDigits → Prop := fun l ctr cw =>
    let w := wotsLeafOfPos l pos
    evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
      (decodeWots l.val) (htMaxCtr l.val) 0) = some (ctr, cw)
  let curMsg : (rem : Nat) → rem ≤ D_LAYERS → Node := fun rem hrem =>
    if h4 : rem = D_LAYERS then v.nv (forestRootSite pos)
    else
      let prevL : Fin D_LAYERS := ⟨D_LAYERS - 1 - rem, by unfold D_LAYERS at hrem ⊢; omega⟩
      siteVal v (htTreeLabel prevL ⟨htTree prevL.val pos.val, htTree_lt prevL.val prevL.isLt pos.isLt⟩
        (htHeight prevL.val) 0 le_rfl (by simp))
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ D_LAYERS) (accN : List Node) (accC : List (BitVec 24))
      (resN : List Node) (resC : List (BitVec 24)),
      evalWithAnswerFn h (signHtLoop skSeed rem (pos.val / 2 ^ htBitOffset (D_LAYERS - rem)) (curMsg rem hrem) accN accC) =
        some (resN, resC) →
      ∃ (ctrs : Fin rem → Nat) (cws : Fin rem → WotsDigits),
        (∀ i : Fin rem, searchAt ⟨D_LAYERS - rem + i.val, by unfold D_LAYERS at hrem ⊢; omega⟩ (ctrs i) (cws i)) ∧
        resN = accN ++ (List.finRange rem).flatMap (fun i =>
          let l : Fin D_LAYERS := ⟨D_LAYERS - rem + i.val, by unfold D_LAYERS at hrem ⊢; omega⟩
          let w := wotsLeafOfPos l pos
          canonicalHtLayerNodes v l w.tree w.leaf (cws i)) ∧
        resC = accC.reverse ++ (List.finRange rem).map (fun i => BitVec.ofNat 24 (ctrs i)) := by
    intro rem
    induction rem with
    | zero =>
      intro _ accN accC resN resC heq
      simp only [signHtLoop, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp, by simp⟩
    | succ rem ih =>
      intro hrem accN accC resN resC heq
      unfold signHtLoop at heq
      rw [evalWithAnswerFn_bind] at heq
      set l : Fin D_LAYERS := ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩
      have hl_eq : l.val = D_LAYERS - (rem + 1) := rfl
      set w := wotsLeafOfPos l pos
      have htree_eq : (pos.val / 2 ^ htBitOffset (D_LAYERS - (rem + 1))) / 2 ^ htHeight l.val = w.tree.val := by
        rw [← hl_eq, ht_remPos_div]; rfl
      have hleaf_eq : (pos.val / 2 ^ htBitOffset (D_LAYERS - (rem + 1))) % 2 ^ htHeight l.val = w.leaf.val := by
        rw [← hl_eq, ht_remPos_mod]; rfl
      have hcur_eq : curMsg (rem + 1) hrem = v.nv (honestMsgSite w) := by
        by_cases hrem3 : rem = 3
        · have hl0 : l = ⟨0, by decide⟩ := Fin.ext (by dsimp only [l, D_LAYERS]; omega)
          have h4 : rem + 1 = D_LAYERS := by unfold D_LAYERS; omega
          simp only [curMsg, h4, ↓reduceDIte, w, hl0, honestMsgSite_wotsLeafOfPos_zero]
        · have hlpos : l.val = (3 - (rem + 1)) + 1 := by
            dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega
          have hl_mk : l = ⟨(3 - (rem + 1)) + 1, by unfold D_LAYERS; omega⟩ := Fin.ext hlpos
          have hne4 : rem + 1 ≠ D_LAYERS := by unfold D_LAYERS at hrem ⊢; omega
          simp only [curMsg, hne4, ↓reduceDIte, w, hl_mk]
          have hlt3 : 3 - (rem + 1) < 3 := by omega
          rw [honestMsgSite_wotsLeafOfPos_succ (3 - (rem + 1)) hlt3 pos]
          have heq3 : D_LAYERS - 1 - (rem + 1) = 3 - (rem + 1) := by unfold D_LAYERS; omega
          have hfn : ∀ l1 l2 : Fin D_LAYERS, l1 = l2 →
              siteVal v (htTreeLabel l1 ⟨htTree l1.val pos.val, htTree_lt l1.val l1.isLt pos.isLt⟩ (htHeight l1.val) 0 le_rfl (by simp)) =
              siteVal v (htTreeLabel l2 ⟨htTree l2.val pos.val, htTree_lt l2.val l2.isLt pos.isLt⟩ (htHeight l2.val) 0 le_rfl (by simp)) := by
            rintro l1 _ rfl; rfl
          rw [hfn _ ⟨3 - (rem + 1), by unfold D_LAYERS; omega⟩ (Fin.ext heq3)]
          rw [htTreeLabel_top, siteVal_htTop v _ (by simp only; omega) _ _ _ (by simp)]
      have hfnEq :
          (fun c => wireHWots l.val ((pos.val / 2 ^ htBitOffset (D_LAYERS - (rem + 1))) / 2 ^ htHeight l.val)
            ((pos.val / 2 ^ htBitOffset (D_LAYERS - (rem + 1))) % 2 ^ htHeight l.val) c (curMsg (rem + 1) hrem)) =
          (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w))) := by
        funext c; rw [htree_eq, hleaf_eq, hcur_eq]
      have hsearchEq := congrArg (fun f => searchLoop f (decodeWots l.val) (htMaxCtr l.val) 0) hfnEq
      rw [show D_LAYERS - (rem + 1) = l.val from rfl, hsearchEq] at heq
      cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
          (decodeWots l.val) (htMaxCtr l.val) 0) with
      | none => rw [hs] at heq; simp at heq
      | some pW =>
        rw [hs] at heq
        rcases pW with ⟨ctrL, vHt⟩
        dsimp only at heq
        rw [evalWithAnswerFn_bind] at heq
        obtain ⟨_, _, hdecW⟩ := evalWithAnswerFn_searchLoop_some h _ _ (htMaxCtr l.val) 0 ctrL vHt hs
        have hsv : validSaveV l.val (some (htVf vHt)) :=
          htVf_validSaveV ((decodeWots_some_iff l.val _ vHt).mp hdecW).2
        have hdiv : w.leaf.val / 2 ^ htHeight l.val = 0 := Nat.div_eq_of_lt w.leaf.isLt
        have hth := eval_treehashM_ht_honest hag l w.tree (some w.leaf.val) (some (htVf vHt)) hsv (htHeight l.val) le_rfl 0 (by simp)
        rw [htree_eq, hleaf_eq] at heq
        generalize hthEq : evalWithAnswerFn h (treehashM skSeed l.val w.tree.val (some w.leaf.val) (some (htVf vHt)) (htHeight l.val) 0) = th at heq
        rw [hthEq] at hth
        rcases th with ⟨nextRoot, authL, chainsL⟩
        dsimp only at hth heq
        obtain ⟨hauthL, hchainsL⟩ := hth.2 w.leaf (htVf vHt) rfl rfl hdiv
        have hchEq : chainsL = htSavedChains v l w.tree w.leaf vHt := by
          rw [hchainsL]
          unfold htSavedChainsOfFn htSavedChains
          apply List.map_congr_left
          intro ci _
          have h23 : ci.val < 23 := lt_of_lt_of_le ci.isLt (htL_le_23 l.val)
          simp only [htVf, h23, ↓reduceDIte]
        have htreeNext : w.tree.val = pos.val / 2 ^ htBitOffset (D_LAYERS - rem) := by
          by_cases hrem0 : rem = 0
          · subst hrem0
            have hl3 : l.val = 3 := by dsimp only [l, D_LAYERS]
            change htTree l.val pos.val = pos.val / 2 ^ htBitOffset D_LAYERS
            rw [hl3, htTree_three_eq_zero pos.isLt]
            symm
            exact Nat.div_eq_of_lt (by simp [D_LAYERS, htBitOffset]; exact pos.isLt)
          · have hlt3 : l.val < 3 := by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega
            have hsucc : l.val + 1 = D_LAYERS - rem := by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega
            change htTree l.val pos.val = pos.val / 2 ^ htBitOffset (D_LAYERS - rem)
            rw [← hsucc]
            exact ht_remPos_next l.val hlt3 pos.val
        have hrootNext : nextRoot = curMsg rem (by omega) := by
          rw [hth.1]
          have hne4 : rem ≠ D_LAYERS := by unfold D_LAYERS at hrem ⊢; omega
          simp only [curMsg, hne4, ↓reduceDIte]
          have hlEq : l = ⟨D_LAYERS - 1 - rem, by unfold D_LAYERS at hrem ⊢; omega⟩ :=
            Fin.ext (by dsimp only [l, D_LAYERS]; omega)
          have hfn : ∀ l1 l2 : Fin D_LAYERS, l1 = l2 →
              siteVal v (htTreeLabel l1 (wotsLeafOfPos l1 pos).tree (htHeight l1.val) 0 le_rfl (by simp)) =
              siteVal v (htTreeLabel l2 (wotsLeafOfPos l2 pos).tree (htHeight l2.val) 0 le_rfl (by simp)) := by
            rintro l1 _ rfl; rfl
          exact hfn l ⟨D_LAYERS - 1 - rem, by unfold D_LAYERS at hrem ⊢; omega⟩ hlEq
        rw [htreeNext, hrootNext] at heq
        obtain ⟨ctrs', cws', hihS, hihN, hihC⟩ :=
          ih (by omega) (accN ++ chainsL ++ authL) (BitVec.ofNat 24 ctrL :: accC) resN resC heq
        refine ⟨fun i => if hi : i.val = 0 then ctrL else ctrs' ⟨i.val - 1, by omega⟩,
                fun i => if hi : i.val = 0 then vHt else cws' ⟨i.val - 1, by omega⟩,
                ?_, ?_, ?_⟩
        · intro i
          by_cases hi : i.val = 0
          · simp only [hi, ↓reduceDIte]
            have hle : (⟨D_LAYERS - (rem + 1) + 0, by unfold D_LAYERS at hrem ⊢; omega⟩ : Fin D_LAYERS) = l :=
              Fin.ext (by dsimp only [l, D_LAYERS]; omega)
            rw [hle]; exact hs
          · simp only [hi, ↓reduceDIte]
            have hle : (⟨D_LAYERS - (rem + 1) + i.val, by unfold D_LAYERS at hrem ⊢; omega⟩ : Fin D_LAYERS) =
                ⟨D_LAYERS - rem + (i.val - 1), by unfold D_LAYERS at hrem ⊢; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hle]; exact hihS ⟨i.val - 1, by omega⟩
        · rw [hihN, List.append_assoc accN chainsL authL, List.append_assoc accN (chainsL ++ authL),
              flatMap_finRange_succ_cons]
          apply congrArg (accN ++ ·)
          simp only [↓reduceDIte]
          have hl0 : (⟨D_LAYERS - (rem + 1) + 0, by unfold D_LAYERS at hrem ⊢; omega⟩ : Fin D_LAYERS) = l :=
            Fin.ext (by dsimp only [l, D_LAYERS]; omega)
          rw [hl0, hchEq, hauthL]
          apply congrArg₂ List.append
          · rfl
          · apply List.flatMap_congr; intro i _
            have hne0 : ¬ (i.val + 1 = 0) := by omega
            have hle : (⟨D_LAYERS - (rem + 1) + (i.val + 1), by unfold D_LAYERS at hrem ⊢; omega⟩ : Fin D_LAYERS) =
                ⟨D_LAYERS - rem + i.val, by unfold D_LAYERS at hrem ⊢; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
            have hfn : ∀ l1 l2 : Fin D_LAYERS, l1 = l2 →
                canonicalHtLayerNodes v l1 (wotsLeafOfPos l1 pos).tree (wotsLeafOfPos l1 pos).leaf (cws' i) =
                canonicalHtLayerNodes v l2 (wotsLeafOfPos l2 pos).tree (wotsLeafOfPos l2 pos).leaf (cws' i) := by
              rintro l1 _ rfl; rfl
            exact hfn _ _ hle.symm
        · rw [hihC, List.reverse_cons, List.append_assoc, List.singleton_append, map_finRange_succ_cons]
          apply congrArg (accC.reverse ++ ·)
          simp only [↓reduceDIte]
          apply congrArg (BitVec.ofNat 24 ctrL :: ·)
          apply List.map_congr_left; intro i _
          have hne0 : ¬ (i.val + 1 = 0) := by omega
          simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel]
  have h4 := hloop D_LAYERS le_rfl accNodes [] allNodes ctrsHt (by
    simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one, curMsg, ↓reduceDIte]
    exact hsg)
  rcases h4 with ⟨ctrs, cws, hS, hN, hC⟩
  refine ⟨ctrs, cws, ?_, ?_, ?_⟩
  · intro l
    have hl0 : (⟨D_LAYERS - D_LAYERS + l.val, by unfold D_LAYERS at *; omega⟩ : Fin D_LAYERS) = l :=
      Fin.ext (by dsimp only; omega)
    have hSl := hS l
    rw [hl0] at hSl
    exact hSl
  · rw [hN]
    apply congrArg (accNodes ++ ·)
    apply List.flatMap_congr; intro l _
    have hl0 : (⟨D_LAYERS - D_LAYERS + l.val, by unfold D_LAYERS at *; omega⟩ : Fin D_LAYERS) = l :=
      Fin.ext (by dsimp only; omega)
    rw [hl0]
  · simp only [List.reverse_nil, List.nil_append] at hC
    exact hC

theorem eval_signIdeal_honest {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {sig : Bytes S_BYTES}
    (hag : AgreesOnCircuit h (skSeedOf sk) v)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    let r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
    ∃ (ctrFts : Nat) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      evalWithAnswerFn h (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) = some (ctrFts, gd) ∧
      (∀ l : Fin D_LAYERS,
        let w := wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩
        evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
          (decodeWots l.val) (htMaxCtr l.val) 0) = some (ctrs l, cws l)) ∧
      sig = encodeSig {
        r := r
        nodes := canonicalSigNodes v gd cws
        ctrFts := BitVec.ofNat 26 ctrFts
        ctrsHt := fun l => BitVec.ofNat 24 (ctrs l)
      } := by
  unfold signIdeal at hsg
  dsimp only at hsg
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
  set r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
  cases hf : evalWithAnswerFn h (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) with
  | none => rw [hf] at hsg; simp at hsg
  | some pFts =>
    rw [hf] at hsg
    rcases pFts with ⟨ctrFts, gd⟩
    dsimp only at hsg
    simp only [evalWithAnswerFn_bind] at hsg
    let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
    have hfts := eval_bgsSignFtsM_honest hag gd
    rw [hfts] at hsg
    dsimp only at hsg
    cases hht : evalWithAnswerFn h (signHtLoop (skSeedOf sk) D_LAYERS pos.val (v.nv (forestRootSite pos))
        (canonicalBgsFtsNodes v gd) []) with
    | none => rw [hht] at hsg; simp at hsg
    | some htRes =>
      rw [hht] at hsg
      rcases htRes with ⟨allNodes, ctrsHt⟩
      simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsg
      obtain ⟨ctrs, cws, hS, hN, hC⟩ := eval_signHtLoop_honest hag pos _ allNodes ctrsHt hht
      refine ⟨ctrFts, gd, ctrs, cws, hf, hS, ?_⟩
      rw [← hsg]
      apply congrArg encodeSig
      have hnodes : (fun k : Fin TOTAL_NODES => allNodes.getD k.val 0) =
          canonicalSigNodes v gd cws := by
        funext k; simp only [canonicalSigNodes, canonicalSigNodesList, hN, pos]
      have hctrs : (fun l : Fin D_LAYERS => ctrsHt.getD l.val 0) =
          fun l => BitVec.ofNat 24 (ctrs l) := by
        funext l
        rw [hC, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp only [List.length_map, List.length_finRange]; exact l.isLt),
            Option.getD_some, List.getElem_map, List.getElem_finRange]
        rfl
      change ({ r := r, nodes := fun k => allNodes.getD k.val 0, ctrFts := BitVec.ofNat 26 ctrFts,
                ctrsHt := fun l => ctrsHt.getD l.val 0 } : ParsedSig) =
             { r := r, nodes := canonicalSigNodes v gd cws, ctrFts := BitVec.ofNat 26 ctrFts,
                ctrsHt := fun l => BitVec.ofNat 24 (ctrs l) }
      rw [hnodes, hctrs]

theorem eval_keygenIdeal_honest {h : Hash} {sk : SecretKey} {v : CircuitVals}
    (hag : AgreesOnCircuit h (skSeedOf sk) v) :
    evalWithAnswerFn h (keygenIdeal sk) = some (nodeLo (v.nv topRootSite)) := by
  unfold keygenIdeal
  rw [evalWithAnswerFn_bind]
  have hth := (eval_treehashM_ht_honest hag ⟨3, by decide⟩ ⟨0, by decide⟩ none none trivial (htHeight 3) le_rfl 0 (by decide)).1
  generalize hres : evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) = res
  rw [hres] at hth
  rcases res with ⟨root, a, s⟩
  dsimp only at hth ⊢
  simp only [evalWithAnswerFn_pure, hth, htTreeLabel_topRootSite, siteVal, nodeLo_nz]

/-! ### 4. BGS Coverage Predicate & Deterministic Forgery Localization (`localize_forgery`) -/

/-- BGS-CC single-layer covering predicate (`s ∈ Fin BGS_R`):
    the target leaf guard (`c_6 = 5`) and every sibling edge guard (`j ∈ 0..5`)
    are disclosed by prior signed digests `(gd' ∈ sdList)` at the same `(pos, owner)`. -/
def bgsLayerCovered (sdList : List GoodDigest) (gd : GoodDigest) (s : Fin BGS_R) : Prop :=
  let pos := gd.pos
  let owner := openOwner gd s
  let leaf := gd.leaves s
  let cw := bgsUnrank (gd.ranks s)
  (∃ sd ∈ sdList, sd.pos = pos ∧ openOwner sd s = owner ∧ sd.leaves s = leaf ∧
    (cw ⟨6, by decide⟩).val ≤ (bgsUnrank (sd.ranks s) ⟨6, by decide⟩).val) ∧
  ∀ j : Fin BGS_L, ∃ sd ∈ sdList, sd.pos = pos ∧ openOwner sd s = owner ∧
    ((sd.leaves s).val / 2 ^ (5 - j.val) = siblingIdx (leaf.val / 2 ^ (5 - j.val)) ∨
     ((sd.leaves s).val / 2 ^ (5 - j.val) = leaf.val / 2 ^ (5 - j.val) ∧
      (cw ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val ≤
        (bgsUnrank (sd.ranks s) ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val))

/-- Full BGS-CC digest covering across all `BGS_R = 8` layers. -/
def bgsDigestCovered (sdList : List GoodDigest) (gd : GoodDigest) : Prop :=
  ∀ s : Fin BGS_R, bgsLayerCovered sdList gd s

/-- Site value matching predicate (only the lower 128 bits of `topRootSite` enter `pk`). -/
def matchesSite (v : CircuitVals) (s : Site) (nd : Node) : Prop :=
  if s = topRootSite then nodeLo nd = nodeLo (v.nv topRootSite) else nd = siteVal v s

private theorem matchesSite_of_eq {v : CircuitVals} {s : Site} {nd : Node} (heq : nd = siteVal v s) :
    matchesSite v s nd := by
  unfold matchesSite; split_ifs with hs
  · subst hs; rw [heq, siteVal, nodeLo_nz]
  · exact heq

/-- Abstract circuit & oracle binding invariant maintained along any execution trace
    of `SigningSpec` against the real `circuitOverlay`. -/
structure GoodVerificationRun (h : Hash) (v : CircuitVals) (disclosed : Label → Prop)
    (signedWots : WotsLeaf → Option (Nat × WotsDigits))
    (signedDigests : List GoodDigest) : Prop where
  circuitBind : ∀ (q : Query) (s : Site) (xs : List Node),
    frame q = some (s, xs) →
    matchesSite v s (nz (siteNarrow s) (ansNode (h q))) →
    xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, disclosed u
  wotsBind : ∀ (w : WotsLeaf) (ctr : Nat) (msgNd : Node) (ctr0 : Nat) (cw0 : WotsDigits),
    signedWots w = some (ctr0, cw0) →
    decodeWots w.l.val (h (wireHWots w.l.val w.tree.val w.leaf.val ctr msgNd)) = some cw0 →
    ctr % 2 ^ 24 = ctr0 ∧ msgNd = v.nv (honestMsgSite w)
  signedWotsValid : ∀ (w : WotsLeaf) (ctr0 : Nat) (cw0 : WotsDigits),
    signedWots w = some (ctr0, cw0) → wotsValid w.l.val cw0
  bgsLeafDisclosed : ∀ (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner leaf : Fin BGS_T)
      (st : Nat) (hst : st ≤ bgsCap BGS_L),
    disclosed (bgsLeafLabel pos s owner leaf st hst) →
    ∃ gd ∈ signedDigests, gd.pos.toNat = pos.val ∧ openOwner gd s = owner ∧ gd.leaves s = leaf ∧
      bgsCap BGS_L - (bgsUnrank (gd.ranks s) ⟨6, by decide⟩).val ≤ st
  bgsEdgeDisclosed : ∀ (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_T)
      (j : Fin BGS_L) (nodeIdx : Fin (2 ^ (j.val + 1))) (st : Nat) (hst : st ≤ bgsCap j.val),
    disclosed (bgsEdgeLabel pos s owner j nodeIdx st hst) →
    ∃ gd ∈ signedDigests, gd.pos.toNat = pos.val ∧ openOwner gd s = owner ∧
      ((gd.leaves s).val / 2 ^ (5 - j.val) = nodeIdx.val ∨
       (siblingIdx ((gd.leaves s).val / 2 ^ (5 - j.val)) = nodeIdx.val ∧
        bgsCap j.val - (bgsUnrank (gd.ranks s) ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val ≤ st))
  htDisclosed : ∀ (w : WotsLeaf) (ci : Fin (htL w.l.val)) (st : Nat) (hst : st ≤ htW w.l.val - 1),
    disclosed (htChainLabel w.l w.tree w.leaf ci st hst) →
    ∃ ctr0 cw0, signedWots w = some (ctr0, cw0) ∧
      htW w.l.val - 1 - (cw0 ⟨ci.val, lt_of_lt_of_le ci.isLt (htL_le_23 w.l.val)⟩).val ≤ st

theorem bgsGuardChainM_leaf_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner leaf : Fin BGS_T) :
    ∀ steps start (hst : start + steps ≤ bgsCap BGS_L) (nd : Node),
      evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val BGS_L leaf.val start steps nd) =
        labelNode v (bgsLeafLabel pos s owner leaf (start + steps) hst) →
      disclosed (bgsLeafLabel pos s owner leaf (start + steps) hst) →
      nd = labelNode v (bgsLeafLabel pos s owner leaf start (by omega)) ∧
      disclosed (bgsLeafLabel pos s owner leaf start (by omega)) := by
  intro steps
  induction steps with
  | zero =>
    intro start hst nd heq hdisc
    simp only [bgsGuardChainM, evalWithAnswerFn_pure, Nat.add_zero] at heq hdisc ⊢
    exact ⟨heq, hdisc⟩
  | succ steps ih =>
    intro start hst nd heq hdisc
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    have hstepEq : evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val BGS_L leaf.val (start + 1) steps
        (ansNode (h (wireBgsGuard pos.val 0 s.val owner.val BGS_L leaf.val start nd)))) =
        labelNode v (bgsLeafLabel pos s owner leaf (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : disclosed (bgsLeafLabel pos s owner leaf (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let site : Site := .bgsLeafChain pos s owner leaf ⟨start, by omega⟩
    have hfr : frame (wireBgsGuard pos.val 0 s.val owner.val BGS_L leaf.val start nd) = some (site, [nd]) := by
      have hsq : siteQuery site [nd] = wireBgsGuard pos.val 0 s.val owner.val BGS_L leaf.val start nd := rfl
      rw [← hsq]; exact frame_siteQuery site [nd] rfl
    have hne : site ≠ topRootSite := by intro hc; dsimp only [site, topRootSite] at hc; cases hc
    have hmatch : matchesSite v site (ansNode (h (wireBgsGuard pos.val 0 s.val owner.val BGS_L leaf.val start nd))) := by
      unfold matchesSite; rw [if_neg hne]; exact hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ site [nd] hfr hmatch
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [site, parents])⟩

theorem bgsGuardChainM_edge_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner : Fin BGS_T) (depth : Fin BGS_L)
    (nodeIdx : Fin (2 ^ (depth.val + 1))) :
    ∀ steps start (hst : start + steps ≤ bgsCap depth.val) (nd : Node),
      evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val depth.val nodeIdx.val start steps nd) =
        labelNode v (bgsEdgeLabel pos s owner depth nodeIdx (start + steps) hst) →
      disclosed (bgsEdgeLabel pos s owner depth nodeIdx (start + steps) hst) →
      nd = labelNode v (bgsEdgeLabel pos s owner depth nodeIdx start (by omega)) ∧
      disclosed (bgsEdgeLabel pos s owner depth nodeIdx start (by omega)) := by
  intro steps
  induction steps with
  | zero =>
    intro start hst nd heq hdisc
    simp only [bgsGuardChainM, evalWithAnswerFn_pure, Nat.add_zero] at heq hdisc ⊢
    exact ⟨heq, hdisc⟩
  | succ steps ih =>
    intro start hst nd heq hdisc
    simp only [bgsGuardChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    have hstepEq : evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val depth.val nodeIdx.val (start + 1) steps
        (ansNode (h (wireBgsGuard pos.val 0 s.val owner.val depth.val nodeIdx.val start nd)))) =
        labelNode v (bgsEdgeLabel pos s owner depth nodeIdx (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : disclosed (bgsEdgeLabel pos s owner depth nodeIdx (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let site : Site := .bgsEdgeChain pos s owner depth nodeIdx ⟨start, by omega⟩
    have hfr : frame (wireBgsGuard pos.val 0 s.val owner.val depth.val nodeIdx.val start nd) = some (site, [nd]) := by
      have hsq : siteQuery site [nd] = wireBgsGuard pos.val 0 s.val owner.val depth.val nodeIdx.val start nd := rfl
      rw [← hsq]; exact frame_siteQuery site [nd] rfl
    have hne : site ≠ topRootSite := by intro hc; dsimp only [site, topRootSite] at hc; cases hc
    have hmatch : matchesSite v site (ansNode (h (wireBgsGuard pos.val 0 s.val owner.val depth.val nodeIdx.val start nd))) := by
      unfold matchesSite; rw [if_neg hne]; exact hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ site [nd] hfr hmatch
    simp only [site, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [site, parents])⟩

theorem bgsVerifyOwnerClimbM_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner leaf : Fin BGS_T)
    (cw : BgsDigits) (hcw : ∀ j : Fin 7, (cw j).val ≤ bgsCap j.val) (sigLayer : List Node) :
    ∀ rem h0 (hh : h0 + rem = BGS_L) (cur : Node),
      evalWithAnswerFn h (bgsVerifyOwnerClimbM pos.val s.val owner.val cw sigLayer rem h0 (leaf.val / 2 ^ h0) cur) =
        v.nv (bgsTreeNodeSite pos s owner (h0 + rem) ((leaf.val / 2 ^ h0) / 2 ^ rem) (by omega)
          (by have := div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq)
                (by omega : h0 + rem ≤ BGS_L)
              rw [Nat.div_div_eq_div_mul, ← pow_add]
              exact this)) →
      cur = v.nv (bgsTreeNodeSite pos s owner h0 (leaf.val / 2 ^ h0) (by omega)
        (div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq) (by omega : h0 ≤ BGS_L))) ∧
      ∀ (j : Fin BGS_L), h0 ≤ BGS_L - 1 - j.val → BGS_L - 1 - j.val < h0 + rem →
        let nodeIdx : Fin (2 ^ (j.val + 1)) :=
          ⟨siblingIdx (leaf.val / 2 ^ (BGS_L - 1 - j.val)), by
            have h1 := siblingIdx_div_pow_lt (h := BGS_L) (lvl := BGS_L - 1 - j.val)
              (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq)
              (by have := j.isLt; have := bgsL_eq; omega)
            rwa [show BGS_L - (BGS_L - 1 - j.val) = j.val + 1 by have := j.isLt; have := bgsL_eq; omega] at h1⟩
        let st := bgsCap j.val - (cw ⟨j.val, by have := j.isLt; have := bgsL_eq; omega⟩).val
        sigLayer.getD j.val 0 = labelNode v (bgsEdgeLabel pos s owner j nodeIdx st (Nat.sub_le _ _)) ∧
        disclosed (bgsEdgeLabel pos s owner j nodeIdx st (Nat.sub_le _ _)) := by
  intro rem
  induction rem with
  | zero =>
    intro h0 hh cur heq
    simp only [bgsVerifyOwnerClimbM, evalWithAnswerFn_pure, Nat.add_zero, pow_zero, Nat.div_one] at heq
    exact ⟨heq, fun _ h1 h2 => by omega⟩
  | succ rem ih =>
    intro h0 hh cur heq
    have hltL : h0 < BGS_L := by omega
    let j : Fin BGS_L := ⟨BGS_L - 1 - h0, by have := bgsL_eq; omega⟩
    have hj7 : j.val < 7 := by dsimp [j]; have := bgsL_eq; omega
    let e := (cw ⟨j.val, hj7⟩).val
    have heLe : e ≤ bgsCap j.val := hcw ⟨j.val, hj7⟩
    let idx := leaf.val / 2 ^ h0
    have hidxLt : idx < 2 ^ (j.val + 1) := by
      have h1 := div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq) (by omega : h0 ≤ BGS_L)
      rwa [show BGS_L - h0 = j.val + 1 by dsimp [j]; have := bgsL_eq; omega] at h1
    have hsibLt : siblingIdx idx < 2 ^ (j.val + 1) := siblingIdx_lt_pow (by omega) hidxLt
    have hx1 : idx ^^^ 1 = siblingIdx idx := by
      unfold siblingIdx
      by_cases hev : idx % 2 = 0
      · have : ∃ k, idx = 2 * k := ⟨idx / 2, by omega⟩
        rcases this with ⟨k, hk⟩; rw [hk, two_mul_xor_one]; simp
      · have : ∃ k, idx = 2 * k + 1 := ⟨idx / 2, by omega⟩
        rcases this with ⟨k, hk⟩; rw [hk, two_mul_add_one_xor_one]; simp
    unfold bgsVerifyOwnerClimbM at heq
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hj7' : BGS_L - 1 - h0 < 7 := hj7
    rw [dif_pos hj7'] at heq
    set gCur := evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val (BGS_L - 1 - h0) (leaf.val / 2 ^ h0) 0 (bgsCap (BGS_L - 1 - h0)) cur)
    set gSib := evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val (BGS_L - 1 - h0) ((leaf.val / 2 ^ h0) ^^^ 1)
      (bgsCap (BGS_L - 1 - h0) - (cw ⟨BGS_L - 1 - h0, hj7'⟩).val) (cw ⟨BGS_L - 1 - h0, hj7'⟩).val (sigLayer.getD (BGS_L - 1 - h0) 0))
    set left := if (leaf.val / 2 ^ h0) % 2 = 0 then gCur else gSib
    set right := if (leaf.val / 2 ^ h0) % 2 = 0 then gSib else gCur
    set curNext := ansNode (h (wireBgsNode pos.val 0 s.val owner.val (BGS_L - 1 - h0) ((leaf.val / 2 ^ h0) / 2) left right))
    have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ BGS_L) (ha2 : a2 ≤ BGS_L)
        (hb1 : b1 < 2 ^ (BGS_L - a1)) (hb2 : b2 < 2 ^ (BGS_L - a2)),
        a1 = a2 → b1 = b2 → bgsTreeNodeSite pos s owner a1 b1 ha1 hb1 = bgsTreeNodeSite pos s owner a2 b2 ha2 hb2 := by
      rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
    have h1 : h0 + (rem + 1) = (h0 + 1) + rem := by omega
    have h2 : (leaf.val / 2 ^ h0) / 2 ^ (rem + 1) = (leaf.val / 2 ^ (h0 + 1)) / 2 ^ rem := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add, show h0 + (rem + 1) = h0 + 1 + rem by omega]
    have hdiv2' : (leaf.val / 2 ^ h0) / 2 = leaf.val / 2 ^ (h0 + 1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hfn _ _ _ _ _ (by omega) _ (by rw [Nat.div_div_eq_div_mul, ← pow_add]; exact div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq) (by omega)) h1 h2, hdiv2'] at heq
    obtain ⟨hmid0, hrest⟩ := ih (h0 + 1) (by omega) curNext heq
    have hidx2Lt : idx / 2 < 2 ^ j.val := by
      have hpow : 2 ^ (j.val + 1) = 2 * 2 ^ j.val := by rw [pow_succ, Nat.mul_comm]
      omega
    have hjSite : bgsTreeNodeSite pos s owner (h0 + 1) (leaf.val / 2 ^ (h0 + 1)) (by omega)
        (div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq) (by omega : h0 + 1 ≤ BGS_L)) =
        Site.bgsNode pos s owner j ⟨idx / 2, hidx2Lt⟩ := by
      have hfn' : ∀ (b1 : Nat) (hb1 : b1 < 2 ^ (BGS_L - (h0 + 1))), b1 = idx / 2 →
          bgsTreeNodeSite pos s owner (h0 + 1) b1 (by omega) hb1 = Site.bgsNode pos s owner j ⟨idx / 2, hidx2Lt⟩ := by
        rintro b1 _ rfl; rfl
      exact hfn' _ _ hdiv2'.symm
    have hmid : curNext = v.nv (.bgsNode pos s owner j ⟨idx / 2, hidx2Lt⟩) :=
      hmid0.trans (congrArg v.nv hjSite)
    let nodeSite : Site := .bgsNode pos s owner j ⟨idx / 2, hidx2Lt⟩
    have hfr : frame (wireBgsNode pos.val 0 s.val owner.val j.val (idx / 2) left right) = some (nodeSite, [left, right]) := by
      have hsq : siteQuery nodeSite [left, right] = wireBgsNode pos.val 0 s.val owner.val j.val (idx / 2) left right := rfl
      rw [← hsq]; exact frame_siteQuery nodeSite [left, right] rfl
    have hne : nodeSite ≠ topRootSite := by intro hc; dsimp only [nodeSite, topRootSite] at hc; cases hc
    have hmatch : matchesSite v nodeSite (ansNode (h (wireBgsNode pos.val 0 s.val owner.val j.val (idx / 2) left right))) := by
      unfold matchesSite; rw [if_neg hne]; exact hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ nodeSite [left, right] hfr hmatch
    simp only [nodeSite, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    obtain ⟨hL, hR⟩ := hxs
    have hdL : disclosed (bgsEdgeLabel pos s owner j ⟨2 * (idx / 2), Nat.lt_of_succ_lt (two_mul_add_one_lt_pow hidx2Lt rfl)⟩
        (bgsCap j.val) le_rfl) := by
      rw [bgsEdgeLabel_cap]; exact hpd _ (by simp [nodeSite, parents])
    have hdR : disclosed (bgsEdgeLabel pos s owner j ⟨2 * (idx / 2) + 1, two_mul_add_one_lt_pow hidx2Lt rfl⟩
        (bgsCap j.val) le_rfl) := by
      rw [bgsEdgeLabel_cap]; exact hpd _ (by simp [nodeSite, parents])
    have hguards : (gCur = labelNode v (bgsEdgeLabel pos s owner j ⟨idx, hidxLt⟩ (bgsCap j.val) le_rfl) ∧
        disclosed (bgsEdgeLabel pos s owner j ⟨idx, hidxLt⟩ (bgsCap j.val) le_rfl)) ∧
        (gSib = labelNode v (bgsEdgeLabel pos s owner j ⟨siblingIdx idx, hsibLt⟩ (bgsCap j.val) le_rfl) ∧
        disclosed (bgsEdgeLabel pos s owner j ⟨siblingIdx idx, hsibLt⟩ (bgsCap j.val) le_rfl)) := by
      have hfn : ∀ (a b : Nat) (ha : a < 2 ^ (j.val + 1)) (hb : b < 2 ^ (j.val + 1)),
          a = b → bgsEdgeLabel pos s owner j ⟨a, ha⟩ (bgsCap j.val) le_rfl =
            bgsEdgeLabel pos s owner j ⟨b, hb⟩ (bgsCap j.val) le_rfl := by
        rintro a _ _ _ rfl; rfl
      rw [← bgsEdgeLabel_cap] at hL hR
      by_cases hmod : idx % 2 = 0
      · have hmod' : leaf.val / 2 ^ h0 % 2 = 0 := hmod
        have h2m : 2 * (idx / 2) = idx := by omega
        have h2m1 : 2 * (idx / 2) + 1 = siblingIdx idx := by simp [siblingIdx, hmod]; omega
        have hL' : gCur = _ := (if_pos hmod' : left = gCur).symm.trans hL
        have hR' : gSib = _ := (if_pos hmod' : right = gSib).symm.trans hR
        exact ⟨⟨hL'.trans (congrArg (labelNode v) (hfn _ _ _ _ h2m)), (congrArg disclosed (hfn _ _ _ _ h2m)).mp hdL⟩,
          ⟨hR'.trans (congrArg (labelNode v) (hfn _ _ _ _ h2m1)), (congrArg disclosed (hfn _ _ _ _ h2m1)).mp hdR⟩⟩
      · have hmod' : ¬ (leaf.val / 2 ^ h0 % 2 = 0) := hmod
        have h2m : 2 * (idx / 2) = siblingIdx idx := by simp [siblingIdx, hmod]; omega
        have h2m1 : 2 * (idx / 2) + 1 = idx := by omega
        have hL' : gSib = _ := (if_neg hmod' : left = gSib).symm.trans hL
        have hR' : gCur = _ := (if_neg hmod' : right = gCur).symm.trans hR
        exact ⟨⟨hR'.trans (congrArg (labelNode v) (hfn _ _ _ _ h2m1)), (congrArg disclosed (hfn _ _ _ _ h2m1)).mp hdR⟩,
          ⟨hL'.trans (congrArg (labelNode v) (hfn _ _ _ _ h2m)), (congrArg disclosed (hfn _ _ _ _ h2m)).mp hdL⟩⟩
    have hcurBack := bgsGuardChainM_edge_backward hrun pos s owner j ⟨idx, hidxLt⟩
      (bgsCap j.val) 0 (by omega) cur (by simpa only [Nat.zero_add] using hguards.1.1)
      (by simpa only [Nat.zero_add] using hguards.1.2)
    have hcurSite : labelNode v (bgsEdgeLabel pos s owner j ⟨idx, hidxLt⟩ 0 (Nat.zero_le _)) =
        v.nv (bgsTreeNodeSite pos s owner h0 (leaf.val / 2 ^ h0) (by omega)
          (div_pow_lt (Nat.lt_of_lt_of_eq leaf.isLt bgsT_eq) (by omega : h0 ≤ BGS_L))) := by
      have hfnN : ∀ d1 d2 : Fin BGS_L, d1 = d2 → ∀ (i1 : Fin (2 ^ d1.val)) (i2 : Fin (2 ^ d2.val)),
          i1.val = i2.val → labelNode v (.inr (.bgsNode pos s owner d1 i1)) = v.nv (.bgsNode pos s owner d2 i2) := by
        rintro d1 _ rfl i1 i2 hi; cases Fin.ext hi; rfl
      have hfnL : ∀ i1 i2 : Fin BGS_T, i1 = i2 →
          labelNode v (.inr (.bgsLeaf pos s owner i1)) = v.nv (.bgsLeaf pos s owner i2) := by
        rintro i1 _ rfl; rfl
      unfold bgsEdgeLabel
      rcases Nat.eq_zero_or_pos h0 with hz | hp
      · subst hz
        have hj5 : j.val = 5 := by dsimp [j]; have := bgsL_eq; omega
        simp only [hj5, ↓reduceDIte]
        exact hfnL _ _ (Fin.ext rfl)
      · obtain ⟨h0', rfl⟩ : ∃ h0', h0 = h0' + 1 := ⟨h0 - 1, by omega⟩
        have hne5 : j.val ≠ 5 := by dsimp [j]; have := bgsL_eq; omega
        simp only [hne5, ↓reduceDIte]
        exact hfnN _ _ (Fin.ext (by dsimp [j]; have := bgsL_eq; omega)) _ _ rfl
    have hgSib' : evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val j.val (siblingIdx idx)
        (bgsCap j.val - e) e (sigLayer.getD j.val 0)) =
        labelNode v (bgsEdgeLabel pos s owner j ⟨siblingIdx idx, hsibLt⟩ (bgsCap j.val) le_rfl) :=
      (congrArg (fun n => evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val j.val n
        (bgsCap j.val - e) e (sigLayer.getD j.val 0))) hx1).symm.trans hguards.2.1
    have hsibBack := bgsGuardChainM_edge_backward hrun pos s owner j ⟨siblingIdx idx, hsibLt⟩
      e (bgsCap j.val - e) (by rw [Nat.sub_add_cancel heLe]) (sigLayer.getD j.val 0)
      (by simp only [Nat.sub_add_cancel heLe]; exact hgSib')
      (by simp only [Nat.sub_add_cancel heLe]; exact hguards.2.2)
    refine ⟨hcurBack.1.trans hcurSite, fun j' hj1 hj2 => ?_⟩
    by_cases hjeq : h0 = BGS_L - 1 - j'.val
    · have hjEq' : j' = j := Fin.ext (by dsimp [j]; unfold BGS_L at *; omega)
      subst hjEq'
      intro nodeIdx st
      have hn : nodeIdx.val = siblingIdx idx := by
        show siblingIdx (leaf.val / 2 ^ (BGS_L - 1 - j.val)) = siblingIdx idx
        have hjj : BGS_L - 1 - j.val = h0 := by dsimp [j]; have := bgsL_eq; omega
        rw [hjj]
      have hfnE : ∀ (n1 n2 : Fin (2 ^ (j.val + 1))), n1.val = n2.val → ∀ (st : Nat) (hst1 hst2 : st ≤ bgsCap j.val),
          (sigLayer.getD j.val 0 = labelNode v (bgsEdgeLabel pos s owner j n2 st hst2) ∧
            disclosed (bgsEdgeLabel pos s owner j n2 st hst2)) →
          (sigLayer.getD j.val 0 = labelNode v (bgsEdgeLabel pos s owner j n1 st hst1) ∧
            disclosed (bgsEdgeLabel pos s owner j n1 st hst1)) := by
        rintro n1 n2 hn' st _ _ hx; cases Fin.ext hn'; exact hx
      exact hfnE nodeIdx ⟨siblingIdx idx, hsibLt⟩ hn st _ _ hsibBack
    · have hj1' : h0 + 1 ≤ BGS_L - 1 - j'.val := by omega
      exact hrest j' hj1' (by omega)

theorem bgsVerifyLayerM_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (pos : Fin (2 ^ H_TOTAL)) (s : Fin BGS_R) (owner leaf : Fin BGS_T)
    (cw : BgsDigits) (hcw : ∀ j : Fin 7, (cw j).val ≤ bgsCap j.val)
    (childRoot : Option Node) (hnone : ¬ s.val + 1 < BGS_R → childRoot = none)
    (hsome : s.val + 1 < BGS_R → ∃ cr, childRoot = some cr)
    (sigLayer : List Node) (hsigLen : sigLayer.length = BGS_L + 1)
    (hroot : evalWithAnswerFn h (bgsVerifyLayerM pos.val s.val owner.val leaf.val cw childRoot sigLayer) =
      v.nv (bgsOwnerRootSite pos s owner)) :
    (∀ hlt : s.val + 1 < BGS_R, childRoot = some (v.nv (bgsOwnerRootSite pos ⟨s.val + 1, hlt⟩ leaf))) ∧
    sigLayer = bgsSavedNodes v pos s owner leaf cw ∧
    disclosed (bgsLeafLabel pos s owner leaf (bgsCap BGS_L - (cw ⟨6, by decide⟩).val) (Nat.sub_le _ _)) ∧
    ∀ j : Fin BGS_L, disclosed (bgsEdgeLabel pos s owner j
      ⟨siblingIdx (leaf.val / 2 ^ (BGS_L - 1 - j.val)), by
        have h1 := siblingIdx_div_pow_lt (h := BGS_L) (lvl := BGS_L - 1 - j.val)
          (by simpa [BGS_T, BGS_L] using leaf.isLt) (by have := j.isLt; unfold BGS_L at *; omega)
        rwa [show BGS_L - (BGS_L - 1 - j.val) = j.val + 1 by have := j.isLt; unfold BGS_L at *; omega] at h1⟩
      (bgsCap j.val - (cw ⟨j.val, by have := j.isLt; unfold BGS_L at *; omega⟩).val) (Nat.sub_le _ _)) := by
  unfold bgsVerifyLayerM at hroot
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hroot
  have hdiv : leaf.val / 2 ^ 6 = 0 := Nat.div_eq_of_lt (by simpa [BGS_T] using leaf.isLt)
  have hclimbEq :
      evalWithAnswerFn h (bgsVerifyOwnerClimbM pos.val s.val owner.val cw sigLayer BGS_L 0 (leaf.val / 2 ^ 0)
        (ansNode (h (wireBgsLeaf pos.val 0 s.val owner.val leaf.val
          (evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val BGS_L leaf.val
            (bgsCap BGS_L - (cw ⟨6, by decide⟩).val) (cw ⟨6, by decide⟩).val (sigLayer.getD BGS_L 0)))
          childRoot)))) =
      v.nv (bgsTreeNodeSite pos s owner (0 + BGS_L) ((leaf.val / 2 ^ 0) / 2 ^ BGS_L) (by decide)
        (by rw [pow_zero, Nat.div_one, show BGS_L = 6 by rfl, hdiv]; decide)) := by
    have htop6 : bgsTreeNodeSite pos s owner (0 + BGS_L) ((leaf.val / 2 ^ 0) / 2 ^ BGS_L) (by decide)
          (by rw [pow_zero, Nat.div_one, show BGS_L = 6 by rfl, hdiv]; decide) =
        bgsOwnerRootSite pos s owner := by
      have hfn : ∀ a b ha hb, a = BGS_L → b = 0 →
          bgsTreeNodeSite pos s owner a b ha hb = bgsOwnerRootSite pos s owner := by
        rintro _ _ _ _ rfl rfl; exact bgsTreeNodeSite_top pos s owner
      exact hfn _ _ _ _ (Nat.zero_add _) (by simpa [pow_zero, Nat.div_one, BGS_L] using hdiv)
    rw [htop6]; simpa only [pow_zero, Nat.div_one] using hroot
  obtain ⟨hleafEq, hedge⟩ := bgsVerifyOwnerClimbM_backward hrun pos s owner leaf cw hcw sigLayer BGS_L 0 rfl _ hclimbEq
  simp only [pow_zero, Nat.div_one, bgsTreeNodeSite, Fin.eta] at hleafEq
  set gEnd := evalWithAnswerFn h (bgsGuardChainM pos.val s.val owner.val BGS_L leaf.val
    (bgsCap BGS_L - (cw ⟨6, by decide⟩).val) (cw ⟨6, by decide⟩).val (sigLayer.getD BGS_L 0))
  let sLeaf : Site := .bgsLeaf pos s owner leaf
  have hfrLeaf : frame (wireBgsLeaf pos.val 0 s.val owner.val leaf.val gEnd childRoot) =
      some (sLeaf, if s.val + 1 < BGS_R then [gEnd, childRoot.getD 0] else [gEnd]) := by
    by_cases hlast : s.val + 1 < BGS_R
    · obtain ⟨cr, hcr⟩ := hsome hlast
      subst hcr
      have hsq : siteQuery sLeaf [gEnd, cr] = wireBgsLeaf pos.val 0 s.val owner.val leaf.val gEnd (some cr) := by
        simp [sLeaf, siteQuery, hlast]
      simpa [hlast, ← hsq] using frame_siteQuery sLeaf [gEnd, cr] (by simp [sLeaf, parents_length_bgsLeaf, hlast])
    · rw [hnone hlast]
      have hsq : siteQuery sLeaf [gEnd] = wireBgsLeaf pos.val 0 s.val owner.val leaf.val gEnd none := by
        simp [sLeaf, siteQuery, hlast]
      simpa [hlast, ← hsq] using frame_siteQuery sLeaf [gEnd] (by simp [sLeaf, parents_length_bgsLeaf, hlast])
  have hne : sLeaf ≠ topRootSite := by intro hc; dsimp only [sLeaf, topRootSite] at hc; cases hc
  have hmatch : matchesSite v sLeaf (ansNode (h (wireBgsLeaf pos.val 0 s.val owner.val leaf.val gEnd childRoot))) := by
    unfold matchesSite; rw [if_neg hne]; exact hleafEq
  obtain ⟨hxsLeaf, hpdLeaf⟩ := hrun.circuitBind _ sLeaf _ hfrLeaf hmatch
  have hleafCap : bgsLeafLabel pos s owner leaf (bgsCap BGS_L) le_rfl =
      .inr (.bgsLeafChain pos s owner leaf ⟨bgsCap BGS_L - 1, by decide⟩) := rfl
  have hgEndEq : gEnd = labelNode v (bgsLeafLabel pos s owner leaf (bgsCap BGS_L) le_rfl) ∧
      disclosed (bgsLeafLabel pos s owner leaf (bgsCap BGS_L) le_rfl) := by
    by_cases hlast : s.val + 1 < BGS_R
    · simp only [hlast, ↓reduceIte, ↓reduceDIte, sLeaf, parents, List.map_cons, List.map_nil,
        List.cons.injEq, and_true, labelNode] at hxsLeaf
      refine ⟨hxsLeaf.1.trans (congrArg (labelNode v) hleafCap.symm), ?_⟩
      rw [hleafCap]; exact hpdLeaf _ (by simp [sLeaf, parents, hlast])
    · simp only [hlast, ↓reduceIte, ↓reduceDIte, sLeaf, parents, List.map_cons, List.map_nil,
        List.cons.injEq, and_true, labelNode] at hxsLeaf
      refine ⟨hxsLeaf.trans (congrArg (labelNode v) hleafCap.symm), ?_⟩
      rw [hleafCap]; exact hpdLeaf _ (by simp [sLeaf, parents, hlast])
  have he6 : (cw ⟨6, by decide⟩).val ≤ bgsCap BGS_L := hcw ⟨6, by decide⟩
  have hleafBack := bgsGuardChainM_leaf_backward hrun pos s owner leaf (cw ⟨6, by decide⟩).val
    (bgsCap BGS_L - (cw ⟨6, by decide⟩).val) (by rw [Nat.sub_add_cancel he6]) (sigLayer.getD BGS_L 0)
    (by simpa only [Nat.sub_add_cancel he6] using hgEndEq.1)
    (by simpa only [Nat.sub_add_cancel he6] using hgEndEq.2)
  refine ⟨?_, ?_, hleafBack.2, ?_⟩
  · intro hlast
    obtain ⟨cr, hcr⟩ := hsome hlast
    subst hcr
    simp only [hlast, ↓reduceIte, ↓reduceDIte, sLeaf, parents, List.map_cons, List.map_nil,
      List.cons.injEq, and_true, Option.getD_some, labelNode] at hxsLeaf
    rw [hxsLeaf.2]; rfl
  · apply List.ext_getElem
    · simp [hsigLen, bgsSavedNodes, bgsSavedEdges]
    · intro i hi1 hi2
      have hget : sigLayer.getD i 0 = sigLayer[i]?.getD 0 := List.getD_eq_getElem?_getD
      rw [List.getElem?_eq_getElem hi1, Option.getD_some] at hget
      rw [← hget]
      by_cases hi6 : i < BGS_L
      · let j : Fin BGS_L := ⟨i, hi6⟩
        have hstep := (hedge j (by dsimp [j]; omega) (by dsimp [j]; have : BGS_L = 6 := rfl; omega)).1
        rw [hstep]
        unfold bgsSavedNodes bgsSavedEdges
        have hfin : (List.finRange BGS_L)[i]'(by simp [hi6]) = j := Fin.ext (by simp [j])
        have hfn : ∀ (d1 d2 : Fin BGS_L), d1 = d2 →
            ∀ (n1 : Fin (2 ^ (d1.val + 1))) (n2 : Fin (2 ^ (d2.val + 1))), n1.val = n2.val →
            ∀ (s1 s2 : Nat) hs1 hs2, s1 = s2 →
            labelNode v (bgsEdgeLabel pos s owner d1 n1 s1 hs1) =
            labelNode v (bgsEdgeLabel pos s owner d2 n2 s2 hs2) := by
          rintro d1 _ rfl n1 n2 hn s1 _ _ _ rfl; cases Fin.ext hn; rfl
        simp [hi6, List.getElem_finRange]
        exact hfn _ _ hfin.symm _ _ (by simp [j]) _ _ _ _ (by simp [j])
      · have hi6' : i = BGS_L := by omega
        subst hi6'
        rw [hleafBack.1]
        unfold bgsSavedNodes bgsSavedEdges
        simp
  · intro j
    exact (hedge j (by omega) (by have := j.isLt; unfold BGS_L at *; omega)).2

theorem bgsVerifyLayersM_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) :
    ∀ (rem : Nat) (_hrem : rem ≤ BGS_R) (childOpt : Option Node),
      (rem = BGS_R → childOpt = none) →
      (rem < BGS_R → ∃ cr, childOpt = some cr) →
      evalWithAnswerFn h (bgsVerifyLayersM gd nodes rem childOpt) =
        v.nv (bgsOwnerRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨0, by decide⟩ gd.uIdx) →
      (∀ (hlt : rem < BGS_R), childOpt = some (v.nv (bgsOwnerRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩ ⟨rem, hlt⟩
        (bgsOpenOwner gd ⟨rem, hlt⟩)))) ∧
      ∀ (s : Fin BGS_R), s.val < rem →
        bgsLayerCovered signedDigests gd s ∧
        sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1) = canonicalBgsLayerNodes v gd s := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  intro rem
  induction rem with
  | zero =>
    intro _ childOpt _ hsome heq
    obtain ⟨cr, hcr⟩ := hsome (by decide)
    subst hcr
    unfold bgsVerifyLayersM at heq
    simp only [evalWithAnswerFn_pure, Option.getD_some] at heq
    refine ⟨fun _ => by rw [heq]; rfl, fun s hs => by omega⟩
  | succ rem ih =>
    intro hrem childOpt htop hsome heq
    have hsLt : rem < BGS_R := by unfold BGS_R at hrem ⊢; omega
    let s : Fin BGS_R := ⟨rem, hsLt⟩
    unfold bgsVerifyLayersM at heq
    simp only [hsLt, ↓reduceDIte, evalWithAnswerFn_bind] at heq
    have hopen : (if hs : rem = 0 then gd.uIdx.val
        else if hsLt' : rem - 1 < BGS_R then (gd.leaves ⟨rem - 1, hsLt'⟩).val
        else 0) = (bgsOpenOwner gd s).val := by
      simp only [bgsOpenOwner, openOwner, s]
      by_cases h0 : rem = 0
      · simp [h0]
      · have h1 : rem - 1 < BGS_R := by omega
        simp [h0, h1]
    set layerRoot := evalWithAnswerFn h (bgsVerifyLayerM gd.pos.toNat rem
      (if hs : rem = 0 then gd.uIdx.val else if hsLt' : rem - 1 < BGS_R then (gd.leaves ⟨rem - 1, hsLt'⟩).val else 0)
      (gd.leaves ⟨rem, hsLt⟩).val (bgsUnrank (gd.ranks ⟨rem, hsLt⟩)) childOpt
      (sliceNodes nodes (bgsLayerSigBase rem) (BGS_L + 1)))
    have hih := ih (by omega) (some layerRoot) (fun hc => by unfold BGS_R at hc hrem; omega) (fun _ => ⟨layerRoot, rfl⟩) heq
    have hrootNext : evalWithAnswerFn h (bgsVerifyLayerM pos.val s.val (bgsOpenOwner gd s).val (gd.leaves s).val
        (bgsUnrank (gd.ranks s)) childOpt (sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1))) =
        v.nv (bgsOwnerRootSite pos s (bgsOpenOwner gd s)) := by
      have h2 := Option.some.inj (hih.1 hsLt)
      change layerRoot = _ at h2
      rw [← hopen]
      exact h2
    have hlayer := bgsVerifyLayerM_backward hrun pos s (bgsOpenOwner gd s) (gd.leaves s)
      (bgsUnrank (gd.ranks s)) (bgsUnrank_cap _) childOpt
      (fun hnot => htop (by dsimp only [s] at hnot; unfold BGS_R at hnot hrem ⊢; omega))
      (fun hlast => hsome (by dsimp only [s] at hlast; unfold BGS_R at hlast hrem ⊢; omega))
      (sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1))
      (by simp [sliceNodes])
      hrootNext
    obtain ⟨hchild, hslice, hleafDisc, hedgeDisc⟩ := hlayer
    have hcovS : bgsLayerCovered signedDigests gd s := by
      refine ⟨?_, ?_⟩
      · obtain ⟨sd, hmem, hposEq, hownEq, hlfEq, hstLe⟩ :=
          hrun.bgsLeafDisclosed pos s (bgsOpenOwner gd s) (gd.leaves s) _ (Nat.sub_le _ _) hleafDisc
        refine ⟨sd, hmem, BitVec.eq_of_toNat_eq hposEq, Fin.ext (by simpa [bgsOpenOwner] using congrArg Fin.val hownEq),
          hlfEq, ?_⟩
        have h1 := (bgsUnrank_cap (gd.ranks s) ⟨6, by decide⟩)
        have h2 := (bgsUnrank_cap (sd.ranks s) ⟨6, by decide⟩)
        change bgsCap BGS_L - (bgsUnrank (sd.ranks s) ⟨6, by decide⟩).val ≤
            bgsCap BGS_L - (bgsUnrank (gd.ranks s) ⟨6, by decide⟩).val at hstLe
        have hcap6 : bgsCap BGS_L = 5 := rfl
        omega
      · intro j
        have hj7 : j.val < 7 := by have := j.isLt; unfold BGS_L at *; omega
        have hdiscJ := hedgeDisc j
        obtain ⟨sd, hmem, hposEq, hownEq, hdisj⟩ := hrun.bgsEdgeDisclosed pos s (bgsOpenOwner gd s) j _ _ (Nat.sub_le _ _) hdiscJ
        refine ⟨sd, hmem, BitVec.eq_of_toNat_eq hposEq, Fin.ext (by simpa [bgsOpenOwner] using congrArg Fin.val hownEq), ?_⟩
        rcases hdisj with hon | ⟨hsibEq, hstLe⟩
        · exact Or.inl (by simpa [BGS_L] using hon)
        · right
          have hdivEq : (sd.leaves s).val / 2 ^ (5 - j.val) = (gd.leaves s).val / 2 ^ (5 - j.val) :=
            siblingIdx_inj (by simpa [BGS_L] using hsibEq)
          refine ⟨hdivEq, ?_⟩
          have h1 := bgsUnrank_cap (gd.ranks s) ⟨j.val, hj7⟩
          have h2 := bgsUnrank_cap (sd.ranks s) ⟨j.val, hj7⟩
          dsimp only at h1 h2
          change bgsCap j.val - (bgsUnrank (sd.ranks s) ⟨j.val, hj7⟩).val ≤
              bgsCap j.val - (bgsUnrank (gd.ranks s) ⟨j.val, hj7⟩).val at hstLe
          omega
    refine ⟨?_, ?_⟩
    · intro hlt
      exact hchild hlt
    · intro s' hs'
      by_cases hseq : s'.val = rem
      · have hsEq : s' = s := Fin.ext hseq
        subst hsEq
        exact ⟨hcovS, hslice⟩
      · exact hih.2 s' (by omega)

theorem bgsVerifyMerkleM_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (pos : Fin (2 ^ H_TOTAL)) (uIdx : Fin BGS_O) :
    ∀ (auth : List Node) (h0 : Nat) (hh : h0 + auth.length = BGS_U) (cur : Node),
      (∀ i < auth.length, nz (bgsMerkleNarrow (h0 + i)) (auth.getD i 0) = auth.getD i 0) →
      evalWithAnswerFn h (bgsVerifyMerkleM pos.val h0 (uIdx.val / 2 ^ h0) auth cur) =
        v.nv (forestRootSite pos) →
      cur = siteVal v (bgsMerkleSite pos h0 (uIdx.val / 2 ^ h0) (by omega)
        (by have := div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega : h0 ≤ BGS_U); exact this)) ∧
      auth = (List.finRange auth.length).map (fun i =>
        siteVal v (bgsMerkleSite pos (h0 + i.val) (siblingIdx ((uIdx.val / 2 ^ h0) / 2 ^ i.val)) (by omega)
          (by have hn := div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega : h0 ≤ BGS_U)
              have h1 := siblingIdx_div_pow_lt hn (by omega : i.val < BGS_U - h0)
              rwa [show BGS_U - h0 - i.val = BGS_U - (h0 + i.val) by omega] at h1))) := by
  intro auth
  induction auth with
  | nil =>
    intro h0 hh cur _ heq
    have h0U : h0 = BGS_U := by simp at hh; omega
    subst h0U
    simp only [bgsVerifyMerkleM, evalWithAnswerFn_pure] at heq
    have hdiv0 : uIdx.val / 2 ^ BGS_U = 0 := Nat.div_eq_of_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt)
    have htop : bgsMerkleSite pos BGS_U (uIdx.val / 2 ^ BGS_U) le_rfl (by simp [hdiv0]) = forestRootSite pos := by
      have hfn : ∀ b, b = 0 → ∀ hb : b < 2 ^ (BGS_U - BGS_U),
          bgsMerkleSite pos BGS_U b le_rfl hb = forestRootSite pos := by
        rintro b rfl _; rfl
      exact hfn _ hdiv0 _
    exact ⟨heq.trans ((congrArg v.nv htop.symm).trans (siteVal_forestRoot' v pos _ htop).symm), rfl⟩
  | cons sib rest ih =>
    intro h0 hh cur hfix heq
    have hfix0 : nz (bgsMerkleNarrow h0) sib = sib := by simpa using hfix 0 (by simp)
    have h0Lt : h0 < BGS_U := by simp at hh; omega
    let hFin : Fin BGS_U := ⟨h0, h0Lt⟩
    let nidx := uIdx.val / 2 ^ h0
    have hn : nidx < 2 ^ (BGS_U - h0) := div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (le_of_lt h0Lt)
    have hn2 : nidx / 2 < 2 ^ (BGS_U - (h0 + 1)) := by
      have := div_pow_lt hn (by omega : 1 ≤ BGS_U - h0)
      rwa [show BGS_U - h0 - 1 = BGS_U - (h0 + 1) by omega] at this
    unfold bgsVerifyMerkleM at heq
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hfix0] at heq
    have hdiv2 : uIdx.val / 2 ^ (h0 + 1) = nidx / 2 := by
      dsimp [nidx]; rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [← hdiv2] at heq
    obtain ⟨hmid, hrest⟩ := ih (h0 + 1) (by simp at hh ⊢; omega) _ (fun i hi => by
      have := hfix (i + 1) (by simp; omega)
      simpa [show h0 + (i + 1) = h0 + 1 + i by omega] using this) heq
    let idxFin : Fin (2 ^ (BGS_U - 1 - hFin.val)) :=
      ⟨nidx / 2, by rwa [show BGS_U - 1 - hFin.val = BGS_U - (h0 + 1) by dsimp [hFin]; omega]⟩
    have hmSite : bgsMerkleSite pos (h0 + 1) (uIdx.val / 2 ^ (h0 + 1)) (by omega)
        (div_pow_lt (by simpa [BGS_O, BGS_U] using uIdx.isLt) (by omega : h0 + 1 ≤ BGS_U)) =
        .bgsMerkle pos hFin idxFin := by
      have hfn : ∀ b (hb : b < 2 ^ (BGS_U - (h0 + 1))), b = nidx / 2 →
          bgsMerkleSite pos (h0 + 1) b (by omega) hb = .bgsMerkle pos hFin idxFin := by
        rintro b _ rfl; rfl
      exact hfn _ _ hdiv2
    rw [hmSite] at hmid
    set left := if nidx % 2 = 0 then cur else sib
    set right := if nidx % 2 = 0 then sib else cur
    let mSite : Site := .bgsMerkle pos hFin idxFin
    have hfr : frame (wireBgsMerkle pos.val 0 h0 (nidx / 2) left right) = some (mSite, [left, right]) := by
      have hsq : siteQuery mSite [left, right] = wireBgsMerkle pos.val 0 h0 (nidx / 2) left right := by
        simp [mSite, siteQuery, hFin, idxFin]
      rw [← hsq]; exact frame_siteQuery mSite [left, right] rfl
    have hne : mSite ≠ topRootSite := by intro hc; dsimp only [mSite, topRootSite] at hc; cases hc
    have hw : wireBgsMerkle pos.val 0 h0 (uIdx.val / 2 ^ (h0 + 1))
        (if (uIdx.val / 2 ^ h0) % 2 = 0 then cur else sib)
        (if (uIdx.val / 2 ^ h0) % 2 = 0 then sib else cur) =
        wireBgsMerkle pos.val 0 h0 (nidx / 2) left right := by
      rw [hdiv2]
    rw [hw] at hmid
    have hmatch : matchesSite v mSite
        (nz (siteNarrow mSite) (ansNode (h (wireBgsMerkle pos.val 0 h0 (nidx / 2) left right)))) := by
      unfold matchesSite; rw [if_neg hne]; exact hmid
    obtain ⟨hxs, _⟩ := hrun.circuitBind _ mSite [left, right] hfr hmatch
    simp only [mSite, parents, List.map_cons, List.map_nil, labelNode, List.cons.injEq, and_true] at hxs
    obtain ⟨hL, hR⟩ := hxs
    have hcur_sib : cur = siteVal v (bgsMerkleSite pos h0 nidx (le_of_lt h0Lt) hn) ∧
        sib = siteVal v (bgsMerkleSite pos h0 (siblingIdx nidx) (le_of_lt h0Lt) (siblingIdx_lt_pow (by omega) hn)) := by
      have hfn : ∀ (b1 b2 : Nat) (hb1 : b1 < 2 ^ (BGS_U - h0)) (hb2 : b2 < 2 ^ (BGS_U - h0)),
          b1 = b2 → bgsMerkleSite pos h0 b1 (le_of_lt h0Lt) hb1 = bgsMerkleSite pos h0 b2 (le_of_lt h0Lt) hb2 := by
        rintro b1 _ _ _ rfl; rfl
      by_cases hmod : nidx % 2 = 0
      · have h2m : 2 * (nidx / 2) = nidx := by omega
        have h2m1 : 2 * (nidx / 2) + 1 = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        exact ⟨hL.trans (congrArg (siteVal v) (hfn _ _ _ _ h2m)), hR.trans (congrArg (siteVal v) (hfn _ _ _ _ h2m1))⟩
      · have h2m : 2 * (nidx / 2) = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        have h2m1 : 2 * (nidx / 2) + 1 = nidx := by omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        exact ⟨hR.trans (congrArg (siteVal v) (hfn _ _ _ _ h2m1)), hL.trans (congrArg (siteVal v) (hfn _ _ _ _ h2m))⟩
    refine ⟨hcur_sib.1, ?_⟩
    have hmap : ∀ m (hm : h0 + m = BGS_U) (hmEq : m = rest.length + 1),
        (List.finRange m).map (fun i : Fin m =>
          siteVal v (bgsMerkleSite pos (h0 + i.val) (siblingIdx ((uIdx.val / 2 ^ h0) / 2 ^ i.val)) (by omega)
            (by have hn' := div_pow_lt (Nat.lt_of_lt_of_eq uIdx.isLt bgsO_eq)
                  (by omega : h0 ≤ BGS_U)
                have hi := i.isLt
                have h1 := siblingIdx_div_pow_lt hn' (by omega : i.val < BGS_U - h0)
                rwa [show BGS_U - h0 - i.val = BGS_U - (h0 + i.val) by omega] at h1))) =
        siteVal v (bgsMerkleSite pos h0 (siblingIdx nidx) (le_of_lt h0Lt) (siblingIdx_lt_pow (by omega) hn)) ::
        (List.finRange rest.length).map (fun i =>
          siteVal v (bgsMerkleSite pos (h0 + 1 + i.val) (siblingIdx ((uIdx.val / 2 ^ (h0 + 1)) / 2 ^ i.val)) (by omega)
            (by have hn' := div_pow_lt (Nat.lt_of_lt_of_eq uIdx.isLt bgsO_eq)
                  (by omega : h0 + 1 ≤ BGS_U)
                have hi := i.isLt
                have h1 := siblingIdx_div_pow_lt hn' (by omega : i.val < BGS_U - (h0 + 1))
                rwa [show BGS_U - (h0 + 1) - i.val = BGS_U - (h0 + 1 + i.val) by omega] at h1))) := by
      intro m hm hmEq; subst hmEq; rw [map_finRange_succ_cons]; apply congrArg₂ List.cons
      · simp only [Nat.add_zero, pow_zero, Nat.div_one]; rfl
      · apply List.map_congr_left; intro i _
        have h1 : h0 + (i.val + 1) = h0 + 1 + i.val := by omega
        have h2 : (uIdx.val / 2 ^ h0) / 2 ^ (i.val + 1) = (uIdx.val / 2 ^ (h0 + 1)) / 2 ^ i.val := by
          rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add, show h0 + (i.val + 1) = h0 + 1 + i.val by omega]
        have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ BGS_U) (ha2 : a2 ≤ BGS_U)
            (hb1 : b1 < 2 ^ (BGS_U - a1)) (hb2 : b2 < 2 ^ (BGS_U - a2)),
            a1 = a2 → b1 = b2 → bgsMerkleSite pos a1 b1 ha1 hb1 = bgsMerkleSite pos a2 b2 ha2 hb2 := by
          rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
        exact congrArg (siteVal v) (hfn _ _ _ _ _ _ _ _ h1 (by rw [h2]))
    rw [hmap (sib :: rest).length hh rfl, hcur_sib.2]; exact congrArg (List.cons _) hrest

theorem bgsVerifyFtsM_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node)
    (hfix : ∀ k : Fin TOTAL_NODES, nz (sigNarrow k.val) (nodes k) = nodes k)
    (hfts : evalWithAnswerFn h (bgsVerifyFtsM gd nodes) = v.nv (forestRootSite ⟨gd.pos.toNat, gd.pos.isLt⟩)) :
    bgsDigestCovered signedDigests gd ∧
    (∀ s : Fin BGS_R, sliceNodes nodes (bgsLayerSigBase s.val) (BGS_L + 1) = canonicalBgsLayerNodes v gd s) ∧
    sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U = bgsMerkleAuthPath v ⟨gd.pos.toNat, gd.pos.isLt⟩ gd.uIdx := by
  let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  unfold bgsVerifyFtsM at hfts
  rw [evalWithAnswerFn_bind] at hfts
  have hm := bgsVerifyMerkleM_backward hrun pos gd.uIdx (sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U) 0
    (by simp [sliceNodes]) _ (fun i hi => sliceNodes_fix nodes hfix _ _ i (by simpa [sliceNodes] using hi) _
      (fun _ => by rw [Nat.zero_add]; exact sigNarrow_uAuth i (by simpa [sliceNodes] using hi)))
    (by simpa [pow_zero, Nat.div_one] using hfts)
  have howner0 : evalWithAnswerFn h (bgsVerifyLayersM gd nodes BGS_R none) =
      v.nv (bgsOwnerRootSite pos ⟨0, by decide⟩ gd.uIdx) := by
    have hu : (⟨gd.uIdx.val, by simpa [BGS_T, BGS_O] using gd.uIdx.isLt⟩ : Fin BGS_T) = gd.uIdx := Fin.ext rfl
    simpa [pow_zero, Nat.div_one, bgsMerkleSite, hu, siteVal, siteNarrow, bgsOwnerRootSite, nz] using hm.1
  have hl := bgsVerifyLayersM_backward hrun gd nodes BGS_R le_rfl none (fun _ => rfl) (fun h => by unfold BGS_R at h; omega) howner0
  refine ⟨fun s => (hl.2 s s.isLt).1, fun s => (hl.2 s s.isLt).2, ?_⟩
  rw [hm.2]
  unfold bgsMerkleAuthPath
  apply map_finRange_congr (by simp [sliceNodes])
  intro i _ _
  simp only [Nat.zero_add, pow_zero, Nat.div_one]
  rfl

theorem chainM_ht_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) :
    ∀ steps start (hst : start + steps ≤ htW l.val - 1) (nd : Node),
      evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val start steps nd) =
        labelNode v (htChainLabel l tree leaf ci (start + steps) hst) →
      disclosed (htChainLabel l tree leaf ci (start + steps) hst) →
      nd = labelNode v (htChainLabel l tree leaf ci start (by omega)) ∧
      disclosed (htChainLabel l tree leaf ci start (by omega)) := by
  intro steps
  induction steps with
  | zero =>
    intro start hst nd heq hdisc
    simp only [chainM, evalWithAnswerFn_pure, Nat.add_zero] at heq hdisc ⊢
    exact ⟨heq, hdisc⟩
  | succ steps ih =>
    intro start hst nd heq hdisc
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    have hstepEq : evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val (start + 1) steps
        (ansNode (h (wireF l.val tree.val leaf.val ci.val start nd)))) =
        labelNode v (htChainLabel l tree leaf ci (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : disclosed (htChainLabel l tree leaf ci (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let s : Site := .htF l tree leaf ci ⟨start, by omega⟩
    have hfr : frame (wireF l.val tree.val leaf.val ci.val start nd) = some (s, [nd]) := by
      have hsq : siteQuery s [nd] = wireF l.val tree.val leaf.val ci.val start nd := rfl
      rw [← hsq]; exact frame_siteQuery s [nd] rfl
    have hne : s ≠ topRootSite := by intro hc; dsimp only [s, topRootSite] at hc; cases hc
    have hmatch : matchesSite v s (ansNode (h (wireF l.val tree.val leaf.val ci.val start nd))) := by
      unfold matchesSite; rw [if_neg hne]; exact hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ s [nd] hfr hmatch
    simp only [s, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [s, parents])⟩

private theorem eval_goChains_spec (h : Hash) (layer tree leaf maxStep : Nat)
    (vf : Nat → Nat) :
    ∀ (cs : List Node) (ci : Nat) (acc : List Node),
      evalWithAnswerFn h (verifyTreeM.goChains layer tree leaf vf maxStep ci cs acc) =
        acc.reverse ++ (List.finRange cs.length).map fun i =>
          evalWithAnswerFn h (chainM layer tree leaf (ci + i.val)
            (maxStep - vf (ci + i.val)) (vf (ci + i.val)) cs[i.val]) := by
  intro cs
  induction cs with
  | nil => intro ci acc; simp [verifyTreeM.goChains]
  | cons nd rest ih =>
    intro ci acc
    simp only [verifyTreeM.goChains, evalWithAnswerFn_bind]
    rw [ih (ci + 1), List.reverse_cons, List.append_assoc, List.singleton_append]
    apply congrArg (acc.reverse ++ ·)
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      cases i with
      | zero => simp
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_finRange]
        congr 1; simp [show ci + 1 + j = ci + (j + 1) by omega]

theorem authClimbM_ht_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) :
    ∀ (auth : List Node) (lvl nidx : Nat) (hl : lvl + auth.length ≤ htHeight l.val)
      (hn : nidx < 2 ^ (htHeight l.val - lvl)) (cur : Node),
      (∀ i < auth.length, nz (htNarrow l.val (lvl + i)) (auth.getD i 0) = auth.getD i 0) →
      matchesSite v (htTreeLabel l tree (lvl + auth.length) (nidx / 2 ^ auth.length) hl
          (by have := div_pow_lt hn (by omega : auth.length ≤ htHeight l.val - lvl)
              rwa [show htHeight l.val - lvl - auth.length = htHeight l.val - (lvl + auth.length) by omega] at this))
        (evalWithAnswerFn h (authClimbM l.val tree.val lvl nidx auth cur)) →
      matchesSite v (htTreeLabel l tree lvl nidx (by omega) hn) cur ∧
      auth = (List.finRange auth.length).map fun i =>
        siteVal v (htTreeLabel l tree (lvl + i.val) (siblingIdx (nidx / 2 ^ i.val)) (by omega)
          (by have := siblingIdx_div_pow_lt hn (by omega : i.val < htHeight l.val - lvl)
              rwa [show htHeight l.val - lvl - i.val = htHeight l.val - (lvl + i.val) by omega] at this)) := by
  intro auth
  induction auth with
  | nil =>
    intro lvl nidx hl hn cur _ hmatch
    simp only [authClimbM, evalWithAnswerFn_pure, List.length_nil, Nat.add_zero, pow_zero,
      Nat.div_one] at hmatch
    exact ⟨hmatch, rfl⟩
  | cons sib rest ih =>
    intro lvl nidx hl hn cur hfix hmatch
    have hfix0 : nz (htNarrow l.val lvl) sib = sib := by simpa using hfix 0 (by simp)
    have hl' : lvl + rest.length + 1 ≤ htHeight l.val := by simp only [List.length_cons] at hl; omega
    simp only [authClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hfix0] at hmatch
    have hn2 : nidx / 2 < 2 ^ (htHeight l.val - (lvl + 1)) := by
      have := div_pow_lt hn (by omega : 1 ≤ htHeight l.val - lvl)
      rwa [show htHeight l.val - (lvl + 1) = htHeight l.val - lvl - 1 by omega]
    set left := if nidx % 2 = 0 then cur else sib
    set right := if nidx % 2 = 0 then sib else cur
    have hpair : (if nidx % 2 = 0 then (cur, sib) else (sib, cur)) = (left, right) := by
      by_cases hmod : nidx % 2 = 0 <;> simp [left, right, hmod]
    have hEqNext :
        matchesSite v (htTreeLabel l tree (lvl + 1 + rest.length) ((nidx / 2) / 2 ^ rest.length) (by omega)
            (by have := div_pow_lt hn2 (by omega : rest.length ≤ htHeight l.val - (lvl + 1))
                rwa [show htHeight l.val - (lvl + 1) - rest.length = htHeight l.val - (lvl + 1 + rest.length) by omega] at this))
          (evalWithAnswerFn h (authClimbM l.val tree.val (lvl + 1) (nidx / 2) rest
            (nz (htNarrow l.val (lvl + 1)) (ansNode (h (wireH l.val tree.val (nidx / 2) lvl left right)))))) := by
      have h1 : lvl + (sib :: rest).length = lvl + 1 + rest.length := by simp; omega
      have h2 : nidx / 2 ^ (sib :: rest).length = (nidx / 2) / 2 ^ rest.length := by
        rw [Nat.div_div_eq_div_mul, List.length_cons, pow_succ']
      have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
          (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
          a1 = a2 → b1 = b2 →
          htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
        rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
      rw [hfn _ _ _ _ _ _ _ _ h1.symm h2.symm]
      exact hmatch
    obtain ⟨hmid, hrest⟩ := ih (lvl + 1) (nidx / 2) (by omega) hn2 _ (fun i hi => by
      have := hfix (i + 1) (by simp; omega)
      simpa [show lvl + (i + 1) = lvl + 1 + i by omega] using this) hEqNext
    let hFin : Fin (htHeight l.val) := ⟨lvl, by omega⟩
    let idxFin : Fin (2 ^ (htHeight l.val - 1 - hFin.val)) :=
      ⟨nidx / 2, by rwa [show htHeight l.val - 1 - hFin.val = htHeight l.val - (lvl + 1) by dsimp only [hFin]; omega]⟩
    let s : Site := .htH l tree hFin idxFin
    have hfr : frame (wireH l.val tree.val (nidx / 2) lvl left right) = some (s, [left, right]) := by
      have hsq : siteQuery s [left, right] = wireH l.val tree.val (nidx / 2) lvl left right := rfl
      rw [← hsq]; exact frame_siteQuery s [left, right] rfl
    have hsSite : htTreeLabel l tree (lvl + 1) (nidx / 2) (by omega) hn2 = s := rfl
    rw [hsSite] at hmid
    obtain ⟨hxs, _⟩ := hrun.circuitBind _ s [left, right] hfr hmid
    simp only [s, hFin, idxFin, parents, List.map_cons, List.map_nil, labelNode, List.cons.injEq, and_true] at hxs
    obtain ⟨hL, hR⟩ := hxs
    have hcur_sib : matchesSite v (htTreeLabel l tree lvl nidx (by omega) hn) cur ∧
        sib = siteVal v (htTreeLabel l tree lvl (siblingIdx nidx) (by omega) (siblingIdx_lt_pow (by omega) hn)) := by
      have hfn : ∀ (b1 b2 : Nat) (hb1 : b1 < 2 ^ (htHeight l.val - lvl)) (hb2 : b2 < 2 ^ (htHeight l.val - lvl)),
          b1 = b2 → htTreeLabel l tree lvl b1 (by omega) hb1 = htTreeLabel l tree lvl b2 (by omega) hb2 := by
        rintro b1 _ _ _ rfl; rfl
      by_cases hmod : nidx % 2 = 0
      · have h2m : 2 * (nidx / 2) = nidx := by omega
        have h2m1 : 2 * (nidx / 2) + 1 = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        exact ⟨matchesSite_of_eq (hL.trans (congrArg (siteVal v) (hfn _ _ _ _ h2m))),
               hR.trans (congrArg (siteVal v) (hfn _ _ _ _ h2m1))⟩
      · have h2m : 2 * (nidx / 2) = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        have h2m1 : 2 * (nidx / 2) + 1 = nidx := by omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        exact ⟨matchesSite_of_eq (hR.trans (congrArg (siteVal v) (hfn _ _ _ _ h2m1))),
               hL.trans (congrArg (siteVal v) (hfn _ _ _ _ h2m))⟩
    refine ⟨hcur_sib.1, ?_⟩
    have hmap : ∀ m (hm : lvl + m ≤ htHeight l.val) (hmEq : m = rest.length + 1),
        (List.finRange m).map (fun i : Fin m =>
          siteVal v (htTreeLabel l tree (lvl + i.val) (siblingIdx (nidx / 2 ^ i.val)) (by omega)
            (by have hi := i.isLt
                have := siblingIdx_div_pow_lt hn (by omega : i.val < htHeight l.val - lvl)
                rwa [show htHeight l.val - lvl - i.val = htHeight l.val - (lvl + i.val) by omega] at this))) =
        siteVal v (htTreeLabel l tree lvl (siblingIdx nidx) (by omega) (siblingIdx_lt_pow (by omega) hn)) ::
        (List.finRange rest.length).map (fun i =>
          siteVal v (htTreeLabel l tree (lvl + 1 + i.val) (siblingIdx ((nidx / 2) / 2 ^ i.val)) (by omega)
            (by have hi := i.isLt
                have := siblingIdx_div_pow_lt hn2 (by omega : i.val < htHeight l.val - (lvl + 1))
                rwa [show htHeight l.val - (lvl + 1) - i.val = htHeight l.val - (lvl + 1 + i.val) by omega] at this))) := by
      intro m hm hmEq; subst hmEq; rw [map_finRange_succ_cons]; apply congrArg₂ List.cons
      · simp only [Nat.add_zero, pow_zero, Nat.div_one]
      · apply List.map_congr_left; intro i _
        have h1 : lvl + (i.val + 1) = lvl + 1 + i.val := by omega
        have h2 : siblingIdx (nidx / 2 ^ (i.val + 1)) = siblingIdx ((nidx / 2) / 2 ^ i.val) := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
            (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
            a1 = a2 → b1 = b2 →
            htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
          rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
        exact congrArg (siteVal v) (hfn _ _ _ _ _ _ _ _ h1 h2)
    rw [hmap (sib :: rest).length hl rfl, hcur_sib.2]; exact congrArg (List.cons _) hrest

theorem verifyTreeM_ht_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (vHt : WotsDigits)
    (hvValid : wotsValid l.val vHt)
    (chains auth : List Node) (hchLen : chains.length = htL l.val) (hauthLen : auth.length = htHeight l.val)
    (hfix : ∀ i < auth.length, nz (htNarrow l.val i) (auth.getD i 0) = auth.getD i 0)
    (hroot : matchesSite v (htTreeLabel l tree (htHeight l.val) 0 le_rfl (by simp))
        (evalWithAnswerFn h (verifyTreeM l.val tree.val leaf.val (htHeight l.val)
          (htVf vHt) chains auth))) :
    auth = htAuthPath v l tree leaf (htHeight l.val) le_rfl ∧
    chains = htSavedChains v l tree leaf vHt ∧
    ∀ ci : Fin (htL l.val), disclosed (htChainLabel l tree leaf ci
      (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (htL_le_23 l.val)⟩).val) (Nat.sub_le _ _)) := by
  unfold verifyTreeM at hroot
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hroot
  set endpoints := evalWithAnswerFn h (verifyTreeM.goChains l.val tree.val leaf.val (htVf vHt) (htW l.val - 1) 0 chains []) with hend_def
  have hclimb : matchesSite v (htTreeLabel l tree (0 + auth.length) (leaf.val / 2 ^ auth.length) (by omega)
        (by rw [hauthLen, Nat.zero_add, Nat.sub_self, pow_zero]; exact Nat.div_lt_of_lt_mul (by rw [mul_one]; exact leaf.isLt)))
      (evalWithAnswerFn h (authClimbM l.val tree.val 0 leaf.val auth
        (nz (htNarrow l.val 0) (ansNode (h (wireWotsLeaf l.val tree.val leaf.val endpoints)))))) := by
    have hdiv : leaf.val / 2 ^ auth.length = 0 := Nat.div_eq_of_lt (by rw [hauthLen]; exact leaf.isLt)
    have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
        (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
        a1 = a2 → b1 = b2 →
        htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
      rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
    rw [hfn _ (htHeight l.val) _ 0 _ le_rfl _ (by simp) (by omega) hdiv]
    exact hroot
  obtain ⟨hleafMatch, hauthEq⟩ := authClimbM_ht_backward hrun l tree auth 0 leaf.val (by omega)
    (by simp only [Nat.sub_zero]; exact leaf.isLt) _ (fun i hi => by simpa using hfix i hi) hclimb
  have hendSpec := eval_goChains_spec h l.val tree.val leaf.val (htW l.val - 1) (htVf vHt) chains 0 []
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add] at hendSpec
  rw [← hend_def] at hendSpec
  have hendLen : endpoints.length = htL l.val := by rw [hendSpec]; simp [hchLen]
  let sLeaf : Site := .htLeaf l tree leaf
  have hfrLeaf : frame (wireWotsLeaf l.val tree.val leaf.val endpoints) = some (sLeaf, endpoints) :=
    frame_siteQuery sLeaf endpoints (by simp [sLeaf, hendLen])
  obtain ⟨hendEq, hendDisc⟩ := hrun.circuitBind _ sLeaf endpoints hfrLeaf hleafMatch
  have hchainsStep : ∀ ci : Fin (htL l.val),
      chains[ci.val]'(by omega) = labelNode v (htChainLabel l tree leaf ci
        (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (htL_le_23 l.val)⟩).val) (Nat.sub_le _ _)) ∧
      disclosed (htChainLabel l tree leaf ci
        (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (htL_le_23 l.val)⟩).val) (Nat.sub_le _ _)) := by
    intro ci
    have h23 : ci.val < 23 := lt_of_lt_of_le ci.isLt (htL_le_23 l.val)
    have hciLen : ci.val < endpoints.length := by omega
    have hget : endpoints[ci.val]'hciLen = labelNode v (htChainLabel l tree leaf ci (htW l.val - 1) le_rfl) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendEq
      simp only [List.getElem?_eq_getElem hciLen, sLeaf, parents, List.getElem?_map,
        List.getElem?_eq_getElem (by simp : ci.val < (List.finRange (htL l.val)).length),
        List.getElem_finRange, Option.map_some, Option.some.injEq] at hg
      exact hg
    have hget2 : endpoints[ci.val]'hciLen =
        evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val
          (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val) (vHt ⟨ci.val, h23⟩).val (chains[ci.val]'(by omega))) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendSpec
      have hfinLen : ci.val < (List.finRange chains.length).length := by simp [hchLen]
      rw [List.getElem?_eq_getElem hciLen, List.getElem?_map, List.getElem?_eq_getElem hfinLen,
          List.getElem_finRange, Option.map_some] at hg
      injection hg with hg'
      simp only [Fin.val_cast, htVf, h23, ↓reduceDIte] at hg'
      exact hg'
    have hvLe : (vHt ⟨ci.val, h23⟩).val ≤ htW l.val - 1 := by
      have := hvValid.1 ⟨ci.val, h23⟩; omega
    have haddMax : htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val + (vHt ⟨ci.val, h23⟩).val = htW l.val - 1 := by omega
    have hchEq : evalWithAnswerFn h (chainM l.val tree.val leaf.val ci.val
        (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val) (vHt ⟨ci.val, h23⟩).val (chains[ci.val]'(by omega))) =
        labelNode v (htChainLabel l tree leaf ci
          (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val + (vHt ⟨ci.val, h23⟩).val) (by omega)) := by
      rw [← hget2, hget]; simp only [haddMax]
    have hdiscMax : disclosed (htChainLabel l tree leaf ci
        (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val + (vHt ⟨ci.val, h23⟩).val) (by omega)) := by
      have hm : htChainLabel l tree leaf ci (htW l.val - 1) le_rfl ∈ parents sLeaf := by
        simp only [sLeaf, parents, List.mem_map]
        exact ⟨ci, List.mem_finRange ci, rfl⟩
      simpa only [haddMax] using hendDisc _ hm
    exact chainM_ht_backward hrun l tree leaf ci (vHt ⟨ci.val, h23⟩).val
      (htW l.val - 1 - (vHt ⟨ci.val, h23⟩).val) (by omega) _ hchEq hdiscMax
  refine ⟨?_, ?_, fun ci => (hchainsStep ci).2⟩
  · rw [hauthEq]; unfold htAuthPath
    exact map_finRange_congr hauthLen _ _ (fun i _ _ => by simp only [Nat.zero_add])
  · apply List.ext_getElem
    · simp [hchLen, htSavedChains]
    · intro i h1 h2
      simp only [htSavedChains, List.getElem_map, List.getElem_finRange]
      exact (hchainsStep ⟨i, by omega⟩).1

theorem verifyHtLoop_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (nodes : Fin TOTAL_NODES → Node) (ctrsHt : Fin D_LAYERS → BitVec 24)
    (hfix : ∀ k : Fin TOTAL_NODES, nz (sigNarrow k.val) (nodes k) = nodes k)
    (pos : Fin (2 ^ H_TOTAL)) (frRoot topRoot : Node)
    (hver : evalWithAnswerFn h (verifyHtLoop nodes ctrsHt D_LAYERS pos.val frRoot) = some topRoot)
    (htop : nodeLo topRoot = nodeLo (v.nv topRootSite)) :
    frRoot = v.nv (forestRootSite pos) ∧
    ∀ l : Fin D_LAYERS,
      let w := wotsLeafOfPos l pos
      ∃ ctr0 cw0,
        signedWots w = some (ctr0, cw0) ∧
        ctrsHt l = BitVec.ofNat 24 ctr0 ∧
        sliceNodes nodes (htSigBase l.val) (htL l.val) = htSavedChains v l w.tree w.leaf cw0 ∧
        sliceNodes nodes (htSigBase l.val + htL l.val) (htHeight l.val) =
          htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl := by
  let reqMsg : (rem : Nat) → rem ≤ D_LAYERS → Node → Prop := fun rem hrem nd =>
    if h4 : rem = D_LAYERS then nd = v.nv (forestRootSite pos)
    else if h0 : rem = 0 then matchesSite v topRootSite nd
    else
      let prevL : Fin D_LAYERS := ⟨D_LAYERS - 1 - rem, by unfold D_LAYERS at hrem ⊢; omega⟩
      nd = siteVal v (htTreeLabel prevL (wotsLeafOfPos prevL pos).tree (htHeight prevL.val) 0 le_rfl (by simp))
  let layerOK : Fin D_LAYERS → Prop := fun l =>
    let w := wotsLeafOfPos l pos
    ∃ ctr0 cw0,
      signedWots w = some (ctr0, cw0) ∧
      ctrsHt l = BitVec.ofNat 24 ctr0 ∧
      sliceNodes nodes (htSigBase l.val) (htL l.val) = htSavedChains v l w.tree w.leaf cw0 ∧
      sliceNodes nodes (htSigBase l.val + htL l.val) (htHeight l.val) =
        htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ D_LAYERS) (curRoot : Node),
      evalWithAnswerFn h (verifyHtLoop nodes ctrsHt rem (pos.val / 2 ^ htBitOffset (D_LAYERS - rem)) curRoot) =
        some topRoot →
      reqMsg rem hrem curRoot ∧
      ∀ i : Fin rem, layerOK ⟨D_LAYERS - rem + i.val, by unfold D_LAYERS at hrem ⊢; omega⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro _ curRoot heq
      simp only [verifyHtLoop, evalWithAnswerFn_pure, Option.some.injEq] at heq
      subst heq
      refine ⟨?_, fun i => Fin.elim0 i⟩
      simp only [reqMsg, show ¬ (0 = D_LAYERS) by decide, ↓reduceDIte, matchesSite, ↓reduceIte]
      exact htop
    | succ rem ih =>
      intro hrem curRoot heq
      unfold verifyHtLoop at heq
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
      set l : Fin D_LAYERS := ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩
      have hl_eq : l.val = D_LAYERS - (rem + 1) := rfl
      set w := wotsLeafOfPos l pos
      have htree_eq : (pos.val / 2 ^ htBitOffset (D_LAYERS - (rem + 1))) / 2 ^ htHeight l.val = w.tree.val := by
        rw [← hl_eq, ht_remPos_div]; rfl
      have hleaf_eq : (pos.val / 2 ^ htBitOffset (D_LAYERS - (rem + 1))) % 2 ^ htHeight l.val = w.leaf.val := by
        rw [← hl_eq, ht_remPos_mod]; rfl
      rw [htree_eq, hleaf_eq] at heq
      split at heq
      · simp at heq
      · rename_i vHt hdec0
        have hdec : decodeWots l.val (h (wireHWots l.val w.tree.val w.leaf.val (ctrsHt l).toNat curRoot)) = some vHt := hdec0
        have hvValid : wotsValid l.val vHt := ((decodeWots_some_iff l.val _ vHt).mp hdec).2
        rw [evalWithAnswerFn_bind] at heq
        have htreeNext : w.tree.val = pos.val / 2 ^ htBitOffset (D_LAYERS - rem) := by
          by_cases hrem0 : rem = 0
          · subst hrem0
            have hl3 : l.val = 3 := by dsimp only [l, D_LAYERS]
            change htTree l.val pos.val = pos.val / 2 ^ htBitOffset D_LAYERS
            rw [hl3, htTree_three_eq_zero pos.isLt]
            symm; exact Nat.div_eq_of_lt (by simp [D_LAYERS, htBitOffset]; exact pos.isLt)
          · have hlt3 : l.val < 3 := by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega
            have hsucc : l.val + 1 = D_LAYERS - rem := by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega
            change htTree l.val pos.val = pos.val / 2 ^ htBitOffset (D_LAYERS - rem)
            rw [← hsucc]; exact ht_remPos_next l.val hlt3 pos.val
        set nextRoot := evalWithAnswerFn h (verifyTreeM l.val w.tree.val w.leaf.val
          (htHeight l.val) (htVf vHt)
          (sliceNodes nodes (htSigBase l.val) (htL l.val))
          (sliceNodes nodes (htSigBase l.val + htL l.val) (htHeight l.val)))
        rw [htreeNext] at heq
        obtain ⟨hreqNext, hlayersNext⟩ := ih (by omega) nextRoot heq
        have hnextMatch : matchesSite v (htTreeLabel l w.tree (htHeight l.val) 0 le_rfl (by simp)) nextRoot := by
          by_cases hrem0 : rem = 0
          · subst hrem0
            simp only [reqMsg, show ¬ (0 = D_LAYERS) by decide, ↓reduceDIte] at hreqNext
            have hl3 : l = ⟨3, by decide⟩ := Fin.ext (by dsimp only [l, D_LAYERS])
            have htopL : htTreeLabel l w.tree (htHeight l.val) 0 le_rfl (by simp) = topRootSite := by
              have htree0 : w.tree.val = 0 := by
                change htTree l.val pos.val = 0
                rw [hl3]; exact htTree_three_eq_zero pos.isLt
              have hfn : ∀ (l1 : Fin D_LAYERS) (t1 : Fin (2 ^ htTreeBits l1.val)),
                  l1 = ⟨3, by decide⟩ → t1.val = 0 →
                  htTreeLabel l1 t1 (htHeight l1.val) 0 le_rfl (by simp) = topRootSite := by
                intro l1 t1 hl1 ht1
                subst hl1
                have ht1' : t1 = ⟨0, by decide⟩ := Fin.ext ht1
                subst ht1'; rfl
              exact hfn l w.tree hl3 htree0
            rw [htopL]; exact hreqNext
          · have hne4 : rem ≠ D_LAYERS := by unfold D_LAYERS at hrem ⊢; omega
            simp only [reqMsg, hne4, hrem0, ↓reduceDIte] at hreqNext
            have hlEq : l = ⟨D_LAYERS - 1 - rem, by unfold D_LAYERS at hrem ⊢; omega⟩ :=
              Fin.ext (by dsimp only [l, D_LAYERS]; omega)
            have hfn : ∀ l1 l2 : Fin D_LAYERS, l1 = l2 →
                htTreeLabel l1 (wotsLeafOfPos l1 pos).tree (htHeight l1.val) 0 le_rfl (by simp) =
                htTreeLabel l2 (wotsLeafOfPos l2 pos).tree (htHeight l2.val) 0 le_rfl (by simp) := by
              rintro l1 _ rfl; rfl
            rw [hfn l ⟨D_LAYERS - 1 - rem, by unfold D_LAYERS at hrem ⊢; omega⟩ hlEq]
            exact matchesSite_of_eq hreqNext
        have hchLen : (sliceNodes nodes (htSigBase l.val) (htL l.val)).length = htL l.val := by
          simp [sliceNodes]
        have hauthLen : (sliceNodes nodes (htSigBase l.val + htL l.val) (htHeight l.val)).length = htHeight l.val := by
          simp [sliceNodes]
        obtain ⟨hauthEq, hchEq, hdiscAll⟩ :=
          verifyTreeM_ht_backward hrun l w.tree w.leaf vHt hvValid _ _ hchLen hauthLen
            (fun i hi => sliceNodes_fix nodes hfix _ _ i (by simpa [sliceNodes] using hi) _
              (fun _ => sigNarrow_htAuth l.val l.isLt i (by simpa [sliceNodes] using hi))) hnextMatch
        have h0Lt : 0 < htL w.l.val := htL_pos w.l.val
        obtain ⟨ctr0, cw0, hsw0, _⟩ := hrun.htDisclosed w ⟨0, h0Lt⟩ _ (Nat.sub_le _ _) (hdiscAll ⟨0, h0Lt⟩)
        have hcwValid : wotsValid l.val cw0 := hrun.signedWotsValid w ctr0 cw0 hsw0
        have hle : ∀ ci : Fin 23, (vHt ci).val ≤ (cw0 ci).val := by
          intro ci
          by_cases hlt : ci.val < htL l.val
          · obtain ⟨ctr0', cw0', hsw', hstepLe⟩ :=
              hrun.htDisclosed w ⟨ci.val, hlt⟩ _ (Nat.sub_le _ _) (hdiscAll ⟨ci.val, hlt⟩)
            rw [hsw0] at hsw'
            injection hsw' with hp
            have hcwEq : cw0 = cw0' := (Prod.mk.inj hp).2
            subst hcwEq
            have h1 := hvValid.1 ci
            have h2 := hcwValid.1 ci
            change htW l.val - 1 - (cw0 ci).val ≤ htW l.val - 1 - (vHt ci).val at hstepLe
            omega
          · have h0 : (vHt ci).val = 0 := hvValid.2.1 ci (by omega)
            omega
        have hvEq : cw0 = vHt := wots_incomparable l.val hcwValid hvValid hle
        subst hvEq
        obtain ⟨hctrMod, hcurEq⟩ := hrun.wotsBind w (ctrsHt l).toNat curRoot ctr0 cw0 hsw0 hdec
        have hctrBv : ctrsHt l = BitVec.ofNat 24 ctr0 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat]
          have hlt := (ctrsHt l).isLt
          have hctrLt : ctr0 < 2 ^ 24 := lt_of_eq_of_lt hctrMod.symm (Nat.mod_lt _ (by decide))
          rw [← Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hctrLt]
          exact hctrMod
        have hlayerL : layerOK l := ⟨ctr0, cw0, hsw0, hctrBv, hchEq, hauthEq⟩
        refine ⟨?_, ?_⟩
        · by_cases hrem3 : rem = 3
          · subst hrem3
            simp only [reqMsg, D_LAYERS, ↓reduceDIte]
            have hl0 : l = ⟨0, by decide⟩ := Fin.ext (by dsimp only [l, D_LAYERS])
            rw [hcurEq]; simp only [w, hl0, honestMsgSite_wotsLeafOfPos_zero]
          · have hne4 : rem + 1 ≠ D_LAYERS := by unfold D_LAYERS at hrem ⊢; omega
            simp only [reqMsg, hne4, Nat.add_one_ne_zero, ↓reduceDIte]
            rw [hcurEq]
            have hl_mk : l = ⟨(3 - (rem + 1)) + 1, by unfold D_LAYERS at hrem ⊢; omega⟩ :=
              Fin.ext (by dsimp only [l]; unfold D_LAYERS at hrem ⊢; omega)
            have hlt3 : 3 - (rem + 1) < 3 := by omega
            simp only [w, hl_mk]
            rw [honestMsgSite_wotsLeafOfPos_succ (3 - (rem + 1)) hlt3 pos]
            have heq3 : D_LAYERS - 1 - (rem + 1) = 3 - (rem + 1) := by unfold D_LAYERS; omega
            have hfn : ∀ l1 l2 : Fin D_LAYERS, l1 = l2 →
                htTreeLabel l1 (wotsLeafOfPos l1 pos).tree (htHeight l1.val) 0 le_rfl (by simp) =
                htTreeLabel l2 (wotsLeafOfPos l2 pos).tree (htHeight l2.val) 0 le_rfl (by simp) := by
              rintro l1 _ rfl; rfl
            rw [hfn _ ⟨3 - (rem + 1), by unfold D_LAYERS; omega⟩ (Fin.ext heq3), ← htTreeLabel_top]
            exact (siteVal_htTreeLabel_top v ⟨3 - (rem + 1), by unfold D_LAYERS; omega⟩ (by simp only; omega) _ _).symm
        · intro i
          by_cases hi : i.val = 0
          · have hle : (⟨D_LAYERS - (rem + 1) + i.val, by unfold D_LAYERS at hrem ⊢; omega⟩ : Fin D_LAYERS) = l :=
              Fin.ext (by dsimp only [l, D_LAYERS]; omega)
            rw [hle]; exact hlayerL
          · have hle : (⟨D_LAYERS - (rem + 1) + i.val, by unfold D_LAYERS at hrem ⊢; omega⟩ : Fin D_LAYERS) =
                ⟨D_LAYERS - rem + (i.val - 1), by unfold D_LAYERS at hrem ⊢; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hle]; exact hlayersNext ⟨i.val - 1, by omega⟩
  have h4 := hloop D_LAYERS le_rfl frRoot (by
    simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one]
    exact hver)
  refine ⟨?_, ?_⟩
  · simpa only [reqMsg, D_LAYERS, ↓reduceDIte] using h4.1
  · intro l
    have hl0 : (⟨D_LAYERS - D_LAYERS + l.val, by unfold D_LAYERS at *; omega⟩ : Fin D_LAYERS) = l :=
      Fin.ext (by dsimp only; omega)
    have hl := h4.2 l
    rw [hl0] at hl
    exact hl

/-- Deterministic forgery localization and canonical signature reconstruction:
    any accepting signature under `GoodVerificationRun` has its BGS-CC FTS digest covered
    by `signedDigests`, and its `184` nodes and `4` HT counters are uniquely determined
    by `(gd, v, signedWots)`. -/
theorem localize_forgery {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    {msg : Message} {sig : Bytes S_BYTES}
    (hver : evalWithAnswerFn h (verifyIdeal (msg, nodeLo (v.nv topRootSite), sig)) = some ()) :
    ∃ (p : ParsedSig) (gd : GoodDigest) (ctrs : Fin D_LAYERS → Nat) (cws : Fin D_LAYERS → WotsDigits),
      decodeSig sig = some p ∧
      decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg)) = some gd ∧
      bgsDigestCovered signedDigests gd ∧
      (∀ l : Fin D_LAYERS, signedWots (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) = some (ctrs l, cws l)) ∧
      p.nodes = canonicalSigNodes v gd cws ∧
      p.ctrsHt = (fun l => BitVec.ofNat 24 (ctrs l)) ∧
      sig = encodeSig {
        r := p.r
        nodes := canonicalSigNodes v gd cws
        ctrFts := p.ctrFts
        ctrsHt := fun l => BitVec.ofNat 24 (ctrs l)
      } := by
  unfold verifyIdeal at hver
  dsimp only at hver
  cases hdec : decodeSig sig with
  | none => rw [hdec] at hver; simp at hver
  | some p =>
    rw [hdec] at hver
    dsimp only at hver
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
    cases hmsg : decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg)) with
    | none => rw [hmsg] at hver; simp at hver
    | some gd =>
      rw [hmsg] at hver
      dsimp only at hver
      rw [evalWithAnswerFn_bind] at hver
      set frRoot := evalWithAnswerFn h (bgsVerifyFtsM gd p.nodes) with hfr_def
      rw [evalWithAnswerFn_bind] at hver
      cases hht : evalWithAnswerFn h (verifyHtLoop p.nodes p.ctrsHt D_LAYERS gd.pos.toNat frRoot) with
      | none => rw [hht] at hver; simp at hver
      | some topRoot =>
        rw [hht] at hver
        dsimp only at hver
        split_ifs at hver with htop
        · let pos : Fin (2 ^ H_TOTAL) := ⟨gd.pos.toNat, gd.pos.isLt⟩
          have hfixP : ∀ k : Fin TOTAL_NODES, nz (sigNarrow k.val) (p.nodes k) = p.nodes k := fun k =>
            congrFun (congrArg ParsedSig.nodes (decodeSig_sanitize hdec)) k
          obtain ⟨hfrEq, hhtAll⟩ := verifyHtLoop_backward hrun p.nodes p.ctrsHt hfixP pos frRoot topRoot hht htop
          rw [hfr_def] at hfrEq
          obtain ⟨hcov, hbgsLayers, hbgsAuth⟩ := bgsVerifyFtsM_backward hrun gd p.nodes hfixP hfrEq
          let ctrs : Fin D_LAYERS → Nat := fun l =>
            Classical.choose (hhtAll l)
          let cws : Fin D_LAYERS → WotsDigits := fun l =>
            Classical.choose (Classical.choose_spec (hhtAll l))
          have hlayerSpec : ∀ l : Fin D_LAYERS,
              let w := wotsLeafOfPos l pos
              signedWots w = some (ctrs l, cws l) ∧
              p.ctrsHt l = BitVec.ofNat 24 (ctrs l) ∧
              sliceNodes p.nodes (htSigBase l.val) (htL l.val) = htSavedChains v l w.tree w.leaf (cws l) ∧
              sliceNodes p.nodes (htSigBase l.val + htL l.val) (htHeight l.val) =
                htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl :=
            fun l => Classical.choose_spec (Classical.choose_spec (hhtAll l))
          have hnodesEq : p.nodes = canonicalSigNodes v gd cws :=
            canonicalSigNodes_eq_of_slices v gd cws p.nodes
              hbgsLayers hbgsAuth
              (fun l => (hlayerSpec l).2.2.1)
              (fun l => (hlayerSpec l).2.2.2)
          have hctrsEq : p.ctrsHt = fun l => BitVec.ofNat 24 (ctrs l) :=
            funext fun l => (hlayerSpec l).2.1
          have hsigEq : sig = encodeSig {
              r := p.r
              nodes := canonicalSigNodes v gd cws
              ctrFts := p.ctrFts
              ctrsHt := fun l => BitVec.ofNat 24 (ctrs l) } := by
            have hpEq : p = {
                r := p.r
                nodes := canonicalSigNodes v gd cws
                ctrFts := p.ctrFts
                ctrsHt := fun l => BitVec.ofNat 24 (ctrs l) } := by
              cases p; dsimp only at hnodesEq hctrsEq; rw [hnodesEq, hctrsEq]
            rw [← hpEq]
            exact (encodeSig_of_decodeSig hdec).symm
          exact ⟨p, gd, ctrs, cws, rfl, hmsg, hcov, fun l => (hlayerSpec l).1, hnodesEq, hctrsEq, hsigEq⟩
        · simp at hver

/-- Under `GoodVerificationRun` and `AgreesOnCircuit`, any accepting signature sharing `(r, ctrFts)`
    with the honest signing output at the same `(msg, signedWots)` must be byte-for-byte equal to
    `signIdeal` (discharging the non-triviality check `sig ∉ signingLog`). -/
theorem localize_forgery_eq_honest {h : Hash} {sk : SecretKey} {v : CircuitVals}
    {disclosed : Label → Prop} {signedWots : WotsLeaf → Option (Nat × WotsDigits)}
    {signedDigests : List GoodDigest}
    (hag : AgreesOnCircuit h (skSeedOf sk) v)
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (hsw : ∀ (w : WotsLeaf) (ctr0 : Nat) (cw0 : WotsDigits),
      signedWots w = some (ctr0, cw0) →
      evalWithAnswerFn h (searchLoop (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
        (decodeWots w.l.val) (htMaxCtr w.l.val) 0) = some (ctr0, cw0))
    {msg : Message} {sig sig' : Bytes S_BYTES}
    (hver : evalWithAnswerFn h (verifyIdeal (msg, nodeLo (v.nv topRootSite), sig)) = some ())
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig')
    (hmatch : ∀ p p', decodeSig sig = some p → decodeSig sig' = some p' →
      p.r = p'.r ∧ p.ctrFts = p'.ctrFts) :
    sig = sig' := by
  obtain ⟨p, gd, ctrs, cws, hdec, hmsg, _, hswAll, _, _, hsigEq⟩ := localize_forgery hrun hver
  obtain ⟨ctrFts', gd', ctrs', cws', hf', hS', hsigEq'⟩ := eval_signIdeal_honest hag hsg
  let p' : ParsedSig := {
    r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
    nodes := canonicalSigNodes v gd' cws'
    ctrFts := BitVec.ofNat 26 ctrFts'
    ctrsHt := fun l => BitVec.ofNat 24 (ctrs' l)
  }
  obtain ⟨_, hctrFtsLt, hmsg'⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_FTS 0 ctrFts' gd' hf'
  have hfits : Encodable p' := by
    intro l
    have hs := hS' l
    dsimp only at hs
    obtain ⟨_, hct, _⟩ := evalWithAnswerFn_searchLoop_some h _ _ (htMaxCtr l.val) 0 (ctrs' l) (cws' l) hs
    have hlt24 : htMaxCtr l.val ≤ 2 ^ 24 := by
      have hcases : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 := by
        have := l.isLt; unfold D_LAYERS at this; omega
      rcases hcases with h0 | h1 | h2 | h3 <;> simp [htMaxCtr, htCtrBits, *]
    have hmod : (BitVec.ofNat 24 (ctrs' l)).toNat = ctrs' l := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by simpa using hct) hlt24)
    simpa [p', hmod] using hct
  have hdec' : decodeSig sig' = some (sanitizeSig p') := by rw [hsigEq']; exact decodeSig_encodeSig p' hfits
  obtain ⟨hrEq, hctrFtsEq⟩ := hmatch p (sanitizeSig p') hdec hdec'
  simp only [sanitizeSig] at hrEq hctrFtsEq
  have hctrFtsNat : p.ctrFts.toNat = ctrFts' := by
    rw [hctrFtsEq]
    simp only [p', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simpa [M_FTS, FTS_CTR_BITS] using hctrFtsLt)
  have hgdEq : gd = gd' := by
    rw [hctrFtsNat, hrEq] at hmsg
    rw [hmsg] at hmsg'
    injection hmsg'
  subst hgdEq
  have hctrsEq : ctrs = ctrs' ∧ cws = cws' := by
    have hpt : ∀ l : Fin D_LAYERS, ctrs l = ctrs' l ∧ cws l = cws' l := by
      intro l
      have h1 := hsw (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩) (ctrs l) (cws l) (hswAll l)
      have h2 := hS' l
      dsimp only at h2
      have h1' : evalWithAnswerFn h (searchLoop (fun c =>
          wireHWots l.val (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩).tree.val
            (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩).leaf.val c
            (v.nv (honestMsgSite (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩))))
          (decodeWots l.val) (htMaxCtr l.val) 0) = some (ctrs l, cws l) :=
        (congrArg (fun x : Nat => evalWithAnswerFn h (searchLoop (fun c =>
          wireHWots x (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩).tree.val
            (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩).leaf.val c
            (v.nv (honestMsgSite (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩))))
          (decodeWots x) (htMaxCtr x) 0)) (show l.val = (wotsLeafOfPos l ⟨gd.pos.toNat, gd.pos.isLt⟩).l.val from rfl)).trans h1
      rw [h1'] at h2
      injection h2 with hp
      exact Prod.mk.inj hp
    exact ⟨funext fun l => (hpt l).1, funext fun l => (hpt l).2⟩
  rcases hctrsEq with ⟨rfl, rfl⟩
  rw [hsigEq, hsigEq']
  apply congrArg encodeSig
  change ({ r := p.r, nodes := canonicalSigNodes v gd cws, ctrFts := p.ctrFts,
            ctrsHt := fun l => BitVec.ofNat 24 (ctrs l) } : ParsedSig) = p'
  simp only [p', hrEq, hctrFtsEq]

end ShrincsGolfCandidate.Bgs4.Security.Circuit
