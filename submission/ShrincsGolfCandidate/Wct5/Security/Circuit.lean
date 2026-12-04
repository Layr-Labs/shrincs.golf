import ShrincsGolfCandidate.Wct5.Scheme

/-!
# WCT5-H43 Circuit DAG, Query Framing, Planted Overlay, and Forgery Localization

Defines the circuit address space (`Seed`, `Site`, `Label`, `WotsLeaf`) for heterogeneous `WCT5-H43`
with `DecidableEq` only (never instantiating `Fintype` on large address spaces), exact
query framing/unframing (`siteQuery` / `frame`, `prfFrame`), the 129+127 bit split
(`combineSiteAns` / `splitSiteAns`), the planted circuit overlay (`CircuitVals`,
`circuitOverlay`, `AgreesOnCircuit`), honest evaluation theorems (`eval_keygenIdeal_honest`,
`eval_signWctLoop_honest`, `eval_signHtLoop_honest`, `eval_signIdeal_honest`), and
deterministic forgery localization (`localize_forgery`, `localize_forgery_eq_honest`).
-/

namespace ShrincsGolfCandidate.Wct5.Security.Circuit

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Wire
open ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Scheme

attribute [local irreducible] wctUnrank

/-! ### 1. Hypertree Bit-Layout Arithmetic and Circuit Address Types -/

/-- Number of tree-index bits at hypertree layer `l` (`0..4`). -/
def htTreeBits : Nat → Nat
  | 0 => 34
  | 1 => 25
  | 2 => 16
  | 3 => 8
  | _ => 0

theorem htHeight_pos (l : Nat) : 0 < htHeight l := by
  unfold htHeight; split_ifs <;> omega

theorem htHeight_le_nine (l : Nat) : htHeight l ≤ 9 := by
  unfold htHeight; split_ifs <;> omega

theorem htL_pos (l : Nat) : 0 < htL l := by
  unfold htL; split_ifs <;> omega

theorem htL_le_21 (l : Nat) : htL l ≤ 21 := by
  unfold htL; split_ifs <;> omega

theorem htW_pos (l : Nat) : 1 < htW l := by
  unfold htW; split_ifs <;> omega

theorem htW_sub_one_le_71 (l : Nat) : htW l - 1 ≤ 71 := by
  unfold htW; split_ifs <;> omega

theorem wctHeight_pos (j : Nat) : 0 < wctHeight j := by
  unfold wctHeight; split_ifs <;> omega

theorem wctHeight_le_ten (j : Nat) : wctHeight j ≤ 10 := by
  unfold wctHeight; split_ifs <;> omega

theorem htTreeBits_le_34 (l : Nat) : htTreeBits l ≤ 34 := by
  cases l with
  | zero => decide
  | succ l => cases l with
    | zero => decide
    | succ l => cases l with
      | zero => decide
      | succ l => cases l with
        | zero => decide
        | succ l => simp [htTreeBits]

theorem htBitOffset_add_height_add_treeBits (l : Nat) (hl : l < 5) :
    htBitOffset l + htHeight l + htTreeBits l = 43 := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

theorem htBitOffset_succ (l : Nat) (hl : l < 4) :
    htBitOffset (l + 1) = htBitOffset l + htHeight l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem htTreeBits_eq_add (l : Nat) (hl : l < 4) :
    htTreeBits l = htHeight (l + 1) + htTreeBits (l + 1) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem htTree_lt (l : Nat) (hl : l < 5) {pos : Nat} (hpos : pos < 2 ^ 43) :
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

theorem ht_remPos_next (l : Nat) (hl : l < 4) (pos : Nat) :
    htTree l pos = pos / 2 ^ htBitOffset (l + 1) := by
  rw [htTree, htBitOffset_succ l hl]

theorem htTree_mul_add_leaf_eq_div (l : Nat) (pos : Nat) :
    htTree l pos * 2 ^ htHeight l + htLeaf l pos = pos / 2 ^ htBitOffset l := by
  rw [← ht_remPos_div l pos, ← ht_remPos_mod l pos, Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem htTree_zero_mul_add_leaf (pos : Nat) :
    htTree 0 pos * 512 + htLeaf 0 pos = pos := by
  have h := htTree_mul_add_leaf_eq_div 0 pos
  simpa [htHeight, htBitOffset] using h

theorem htTree_succ_mul_add_leaf (l : Nat) (hl : l < 4) (pos : Nat) :
    htTree (l + 1) pos * 2 ^ htHeight (l + 1) + htLeaf (l + 1) pos = htTree l pos := by
  rw [htTree_mul_add_leaf_eq_div, ht_remPos_next l hl]

theorem htTree_four_eq_zero {pos : Nat} (hpos : pos < 2 ^ 43) : htTree 4 pos = 0 := by
  have h := htTree_lt 4 (by decide) hpos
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

/-- Step-0 chain seed addresses (PRF outputs). -/
inductive Seed where
  | wct (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val)) (chain : Fin WCT_LC)
  | ht (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (chain : Fin (htL l.val))
  deriving DecidableEq

/-- Internal circuit hash sites (`TAG_CIRCUIT`). -/
inductive Site where
  | wctF (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val)) (chain : Fin WCT_LC) (step : Fin (WCT_WC - 1))
  | wctLeaf (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val))
  | wctH (j : Fin 5) (pos : Fin (2 ^ 43)) (h : Fin (wctHeight j.val)) (idx : Fin (2 ^ (wctHeight j.val - 1 - h.val)))
  | forestRoot (pos : Fin (2 ^ 43))
  | htF (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (chain : Fin (htL l.val)) (step : Fin (htW l.val - 1))
  | htLeaf (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
  | htH (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (h : Fin (htHeight l.val)) (idx : Fin (2 ^ (htHeight l.val - 1 - h.val)))
  deriving DecidableEq

/-- Top-level hypertree root site (`l = 4, tree = 0, height = 8, idx = 0`). -/
def topRootSite : Site :=
  .htH ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨0, by decide⟩

/-- A wire label in the circuit DAG: either a step-0 PRF seed or an internal hash site. -/
abbrev Label := Seed ⊕ Site

/-- Address of a hypertree WOTS+C leaf. -/
structure WotsLeaf where
  l : Fin 5
  tree : Fin (2 ^ htTreeBits l.val)
  leaf : Fin (2 ^ htHeight l.val)
  deriving DecidableEq

/-- The WOTS+C leaf visited at layer `l` along global 43-bit position `pos`. -/
def wotsLeafOfPos (l : Fin 5) (pos : Fin (2 ^ 43)) : WotsLeaf :=
  { l := l
    tree := ⟨htTree l.val pos.val, htTree_lt l.val l.isLt pos.isLt⟩
    leaf := ⟨htLeaf l.val pos.val, htLeaf_lt l.val pos.val⟩ }

/-- The child-root site honestly signed by WOTS+C leaf `w`. -/
def honestMsgSite (w : WotsLeaf) : Site :=
  if h0 : w.l.val = 0 then
    .forestRoot ⟨w.tree.val * 512 + w.leaf.val, by
      have htr : w.tree.val < 2 ^ 34 := by simpa [h0, htTreeBits] using w.tree.isLt
      have hlf : w.leaf.val < 512 := by simpa [h0, htHeight] using w.leaf.isLt
      omega⟩
  else
    let prevL : Fin 5 := ⟨w.l.val - 1, by omega⟩
    let childTree : Fin (2 ^ htTreeBits prevL.val) :=
      ⟨w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val, by
        have heq : htTreeBits prevL.val = htHeight w.l.val + htTreeBits w.l.val := by
          have := htTreeBits_eq_add (w.l.val - 1) (by omega)
          rwa [show w.l.val - 1 + 1 = w.l.val by omega] at this
        rw [heq, pow_add, Nat.mul_comm (2 ^ htHeight w.l.val)]
        have htr := w.tree.isLt
        have hlf := w.leaf.isLt
        have h1 : w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val <
            (w.tree.val + 1) * 2 ^ htHeight w.l.val := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (w.tree.val + 1) * 2 ^ htHeight w.l.val ≤
            2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val :=
          Nat.mul_le_mul_right _ htr
        exact lt_of_lt_of_le h1 h2⟩
    .htH prevL childTree ⟨htHeight prevL.val - 1, by have := htHeight_pos prevL.val; omega⟩
      ⟨0, by simp⟩

theorem honestMsgSite_wotsLeafOfPos_zero (pos : Fin (2 ^ 43)) :
    honestMsgSite (wotsLeafOfPos ⟨0, by decide⟩ pos) = .forestRoot pos := by
  unfold honestMsgSite wotsLeafOfPos
  simp only [↓reduceDIte]
  congr 1
  apply Fin.ext
  exact htTree_zero_mul_add_leaf pos.val

theorem honestMsgSite_wotsLeafOfPos_succ (l : Nat) (hl : l < 4) (pos : Fin (2 ^ 43)) :
    honestMsgSite (wotsLeafOfPos ⟨l + 1, by omega⟩ pos) =
      .htH ⟨l, by omega⟩ ⟨htTree l pos.val, htTree_lt l (by omega) pos.isLt⟩
        ⟨htHeight l - 1, by dsimp only; have := htHeight_pos l; omega⟩ ⟨0, by simp⟩ := by
  unfold honestMsgSite wotsLeafOfPos
  simp only [Nat.add_one_ne_zero, ↓reduceDIte]
  congr 1
  apply Fin.ext
  exact htTree_succ_mul_add_leaf l hl pos.val

/-- Label at step `st` (`0..WCT_WC-1`) along a WCT hash chain. -/
def wctChainLabel (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val)) (chain : Fin WCT_LC)
    (st : Nat) (h : st ≤ WCT_WC - 1) : Label :=
  match st with
  | 0 => .inl (.wct j pos child chain)
  | k + 1 => .inr (.wctF j pos child chain ⟨k, by omega⟩)

/-- Label at step `st` (`0..htW l - 1`) along an HT WOTS+C hash chain. -/
def htChainLabel (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (chain : Fin (htL l.val)) (st : Nat) (h : st ≤ htW l.val - 1) : Label :=
  match st with
  | 0 => .inl (.ht l tree leaf chain)
  | k + 1 => .inr (.htF l tree leaf chain ⟨k, by omega⟩)

/-- Site at level `lvl` (`0..wctHeight j`) and index `idx` inside a WCT Merkle tree. -/
def wctTreeLabel (j : Fin 5) (pos : Fin (2 ^ 43)) (lvl idx : Nat)
    (hl : lvl ≤ wctHeight j.val) (hi : idx < 2 ^ (wctHeight j.val - lvl)) : Site :=
  match lvl with
  | 0 => .wctLeaf j pos ⟨idx, by simpa using hi⟩
  | h + 1 =>
    .wctH j pos ⟨h, by omega⟩
      ⟨idx, by rwa [show wctHeight j.val - 1 - h = wctHeight j.val - (h + 1) by omega]⟩

/-- Site at level `lvl` (`0..htHeight l`) and index `idx` inside an HT Merkle tree. -/
def htTreeLabel (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (lvl idx : Nat)
    (hl : lvl ≤ htHeight l.val) (hi : idx < 2 ^ (htHeight l.val - lvl)) : Site :=
  match lvl with
  | 0 => .htLeaf l tree ⟨idx, by simpa using hi⟩
  | h + 1 =>
    .htH l tree ⟨h, by omega⟩
      ⟨idx, by rwa [show htHeight l.val - 1 - h = htHeight l.val - (h + 1) by omega]⟩

theorem htTreeLabel_top (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) :
    htTreeLabel l tree (htHeight l.val) 0 le_rfl (by simp) =
      .htH l tree ⟨htHeight l.val - 1, by have := htHeight_pos l.val; omega⟩ ⟨0, by simp⟩ := by
  rcases l with ⟨l, hl⟩
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem wctTreeLabel_top (j : Fin 5) (pos : Fin (2 ^ 43)) :
    wctTreeLabel j pos (wctHeight j.val) 0 le_rfl (by simp) =
      .wctH j pos ⟨wctHeight j.val - 1, by have := wctHeight_pos j.val; omega⟩ ⟨0, by simp⟩ := by
  rcases j with ⟨j, hj⟩
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem htTreeLabel_topRootSite :
    htTreeLabel ⟨4, by decide⟩ ⟨0, by decide⟩ (htHeight 4) 0 le_rfl (by decide) = topRootSite := rfl

/-! ### 2. DAG Parents, Query Framing, 129+127 Bit Split, and PRF Framing -/

private theorem two_mul_add_one_lt_pow {a m n : Nat} (ha : a < 2 ^ m) (hmn : n = m + 1) :
    2 * a + 1 < 2 ^ n := by
  subst hmn
  rw [pow_succ]
  omega

/-- Exact ordered list of parent wire labels feeding into circuit site `s`. -/
def parents (s : Site) : List Label :=
  match s with
  | .wctF j pos child chain step =>
    [wctChainLabel j pos child chain step.val (by omega)]
  | .wctLeaf j pos child =>
    (List.finRange WCT_LC).map fun c => wctChainLabel j pos child c (WCT_WC - 1) le_rfl
  | .wctH j pos h idx =>
    [.inr (wctTreeLabel j pos h.val (2 * idx.val) (by omega)
        (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))),
     .inr (wctTreeLabel j pos h.val (2 * idx.val + 1) (by omega)
        (two_mul_add_one_lt_pow idx.isLt (by omega)))]
  | .forestRoot pos =>
    (List.finRange 5).map fun j =>
      .inr (.wctH j pos ⟨wctHeight j.val - 1, by have := wctHeight_pos j.val; omega⟩ ⟨0, by simp⟩)
  | .htF l tree leaf chain step =>
    [htChainLabel l tree leaf chain step.val (by omega)]
  | .htLeaf l tree leaf =>
    (List.finRange (htL l.val)).map fun c => htChainLabel l tree leaf c (htW l.val - 1) le_rfl
  | .htH l tree h idx =>
    [.inr (htTreeLabel l tree h.val (2 * idx.val) (by omega)
        (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))),
     .inr (htTreeLabel l tree h.val (2 * idx.val + 1) (by omega)
        (two_mul_add_one_lt_pow idx.isLt (by omega)))]

@[simp] theorem parents_length_wctF (j pos child chain step) :
    (parents (.wctF j pos child chain step)).length = 1 := rfl
@[simp] theorem parents_length_wctLeaf (j pos child) :
    (parents (.wctLeaf j pos child)).length = WCT_LC := by simp [parents]
@[simp] theorem parents_length_wctH (j pos h idx) :
    (parents (.wctH j pos h idx)).length = 2 := rfl
@[simp] theorem parents_length_forestRoot (pos) :
    (parents (.forestRoot pos)).length = 5 := by simp [parents]
@[simp] theorem parents_length_htF (l tree leaf chain step) :
    (parents (.htF l tree leaf chain step)).length = 1 := rfl
@[simp] theorem parents_length_htLeaf (l tree leaf) :
    (parents (.htLeaf l tree leaf)).length = htL l.val := by simp [parents]
@[simp] theorem parents_length_htH (l tree h idx) :
    (parents (.htH l tree h idx)).length = 2 := rfl

theorem parents_length_le_22 (s : Site) : (parents s).length ≤ 22 := by
  cases s with
  | htLeaf l _ _ => simp only [parents_length_htLeaf]; have := htL_le_21 l.val; omega
  | _ => simp [WCT_LC]

/-- Strict topological depth on the circuit DAG (`u ∈ parents s → labelDepth u < labelDepth (.inr s)`). -/
def labelDepth : Label → Nat
  | .inl _ => 0
  | .inr (.wctF _ _ _ _ step) => step.val + 1
  | .inr (.wctLeaf _ _ _) => 43
  | .inr (.wctH _ _ h _) => 44 + h.val
  | .inr (.forestRoot _) => 54
  | .inr (.htF _ _ _ _ step) => step.val + 1
  | .inr (.htLeaf _ _ _) => 72
  | .inr (.htH _ _ h _) => 73 + h.val

theorem labelDepth_wctChainLabel (j pos child chain st h) :
    labelDepth (wctChainLabel j pos child chain st h) = st := by
  cases st <;> rfl

theorem labelDepth_htChainLabel (l tree leaf chain st h) :
    labelDepth (htChainLabel l tree leaf chain st h) = st := by
  cases st <;> rfl

theorem labelDepth_wctTreeLabel (j pos lvl idx hl hi) :
    labelDepth (.inr (wctTreeLabel j pos lvl idx hl hi)) = 43 + lvl := by
  cases lvl with
  | zero => rfl
  | succ k => simp [wctTreeLabel, labelDepth]; omega

theorem labelDepth_htTreeLabel (l tree lvl idx hl hi) :
    labelDepth (.inr (htTreeLabel l tree lvl idx hl hi)) = 72 + lvl := by
  cases lvl with
  | zero => rfl
  | succ k => simp [htTreeLabel, labelDepth]; omega

theorem labelDepth_parent_lt (s : Site) {u : Label} (hu : u ∈ parents s) :
    labelDepth u < labelDepth (.inr s) := by
  cases s with
  | wctF j pos child chain step =>
    simp only [parents, List.mem_singleton] at hu
    subst hu
    rw [labelDepth_wctChainLabel]; simp [labelDepth]
  | wctLeaf j pos child =>
    simp only [parents, List.mem_map] at hu
    rcases hu with ⟨c, _, rfl⟩
    rw [labelDepth_wctChainLabel]; simp [labelDepth, WCT_WC]
  | wctH j pos h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> (rw [labelDepth_wctTreeLabel]; simp [labelDepth])
  | forestRoot pos =>
    simp only [parents, List.mem_map] at hu
    rcases hu with ⟨j, _, rfl⟩
    have := wctHeight_le_ten j.val
    simp [labelDepth]; omega
  | htF l tree leaf chain step =>
    simp only [parents, List.mem_singleton] at hu
    subst hu
    rw [labelDepth_htChainLabel]; simp [labelDepth]
  | htLeaf l tree leaf =>
    simp only [parents, List.mem_map] at hu
    rcases hu with ⟨c, _, rfl⟩
    have := htW_sub_one_le_71 l.val
    rw [labelDepth_htChainLabel]; simp [labelDepth]; omega
  | htH l tree h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> (rw [labelDepth_htTreeLabel]; simp [labelDepth])

/-- Construct the exact wire `Query` for circuit site `s` on input nodes `xs`. -/
def siteQuery (s : Site) (xs : List Node) : Query :=
  match s with
  | .wctF j pos child chain step =>
    wireF true j.val pos.val child.val chain.val step.val (xs.getD 0 0)
  | .wctLeaf j pos child =>
    wireWctLeaf j.val pos.val child.val xs
  | .wctH j pos h idx =>
    wireH true j.val pos.val idx.val (h.val + 1) (xs.getD 0 0) (xs.getD 1 0)
  | .forestRoot pos =>
    wireForestRoot pos.val xs
  | .htF l tree leaf chain step =>
    wireF false l.val tree.val leaf.val chain.val step.val (xs.getD 0 0)
  | .htLeaf l tree leaf =>
    wireWotsLeaf l.val tree.val leaf.val xs
  | .htH l tree h idx =>
    wireH false l.val tree.val idx.val (h.val + 1) (xs.getD 0 0) (xs.getD 1 0)

theorem queryTag_siteQuery (s : Site) (xs : List Node) :
    queryTag (siteQuery s xs) = TAG_CIRCUIT := by
  cases s <;> simp only [siteQuery, wireF, wireWctLeaf, wireH, wireForestRoot, wireWotsLeaf,
    queryTag_wireCircuit]

/-- Extract `n` 129-bit nodes from payload words `2..2+2n-1` of `q` using high-bit mask `hiMask`. -/
def extractNodes (q : Query) (hiMask n : Nat) : List Node :=
  (List.range n).map fun i =>
    mkNodeWords (unpackWord q.2 (2 + 2 * i)) (unpackWord q.2 (2 + 2 * i + 1))
      (decide ((hiMask / 2 ^ i) % 2 = 1))

@[simp] theorem extractNodes_length (q : Query) (hiMask n : Nat) :
    (extractNodes q hiMask n).length = n := by
  simp [extractNodes]

/-- Helper for `frame` taking already-extracted header fields. -/
def frameFromFields (q : Query) (kind layer tree idx1 idx2 step hiMask : Nat) :
    Option (Site × List Node) :=
  let cand : Option (Site × List Node) :=
    if kind = KIND_F_HT then
      if hl : layer < 5 then
        if htr : tree < 2 ^ htTreeBits layer then
          if hlf : idx1 < 2 ^ htHeight layer then
            if hch : idx2 < htL layer then
              if hst : step < htW layer - 1 then
                some (.htF ⟨layer, hl⟩ ⟨tree, htr⟩ ⟨idx1, hlf⟩ ⟨idx2, hch⟩ ⟨step, hst⟩,
                      extractNodes q hiMask 1)
              else none
            else none
          else none
        else none
      else none
    else if kind = KIND_WOTS_LEAF then
      if hl : layer < 5 then
        if htr : tree < 2 ^ htTreeBits layer then
          if hlf : idx1 < 2 ^ htHeight layer then
            some (.htLeaf ⟨layer, hl⟩ ⟨tree, htr⟩ ⟨idx1, hlf⟩, extractNodes q hiMask (htL layer))
          else none
        else none
      else none
    else if kind = KIND_H_HT then
      if hl : layer < 5 then
        if htr : tree < 2 ^ htTreeBits layer then
          if hh : 1 ≤ idx2 ∧ idx2 ≤ htHeight layer then
            if hidx : idx1 < 2 ^ (htHeight layer - 1 - (idx2 - 1)) then
              some (.htH ⟨layer, hl⟩ ⟨tree, htr⟩ ⟨idx2 - 1, by dsimp only; omega⟩ ⟨idx1, hidx⟩,
                    extractNodes q hiMask 2)
            else none
          else none
        else none
      else none
    else if kind = KIND_F_WCT then
      if hj : layer < 5 then
        if hpos : tree < 2 ^ 43 then
          if hch : idx1 < 2 ^ wctHeight layer then
            if hci : idx2 < WCT_LC then
              if hst : step < WCT_WC - 1 then
                some (.wctF ⟨layer, hj⟩ ⟨tree, hpos⟩ ⟨idx1, hch⟩ ⟨idx2, hci⟩ ⟨step, hst⟩,
                      extractNodes q hiMask 1)
              else none
            else none
          else none
        else none
      else none
    else if kind = KIND_WCT_LEAF then
      if hj : layer < 5 then
        if hpos : tree < 2 ^ 43 then
          if hch : idx1 < 2 ^ wctHeight layer then
            some (.wctLeaf ⟨layer, hj⟩ ⟨tree, hpos⟩ ⟨idx1, hch⟩, extractNodes q hiMask WCT_LC)
          else none
        else none
      else none
    else if kind = KIND_H_WCT then
      if hj : layer < 5 then
        if hpos : tree < 2 ^ 43 then
          if hh : 1 ≤ idx2 ∧ idx2 ≤ wctHeight layer then
            if hidx : idx1 < 2 ^ (wctHeight layer - 1 - (idx2 - 1)) then
              some (.wctH ⟨layer, hj⟩ ⟨tree, hpos⟩ ⟨idx2 - 1, by dsimp only; omega⟩ ⟨idx1, hidx⟩,
                    extractNodes q hiMask 2)
            else none
          else none
        else none
      else none
    else if kind = KIND_FOREST_ROOT then
      if hpos : tree < 2 ^ 43 then
        some (.forestRoot ⟨tree, hpos⟩, extractNodes q hiMask 5)
      else none
    else none
  match cand with
  | none => none
  | some (s, xs) =>
    if q = siteQuery s xs ∧ xs.length = (parents s).length then some (s, xs) else none

/-- Decidable inverse of `siteQuery`: recovers `(s, xs)` from any valid circuit query `q`. -/
def frame (q : Query) : Option (Site × List Node) :=
  let w0 := (unpackWord q.2 0).toNat
  let tree := (unpackWord q.2 1).toNat
  frameFromFields q ((w0 / 2 ^ 8) % 16) ((w0 / 2 ^ 12) % 16) tree
    ((w0 / 2 ^ 16) % 4096) ((w0 / 2 ^ 28) % 128) ((w0 / 2 ^ 35) % 128) ((w0 / 2 ^ 42) % 2 ^ 22)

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
    (hj : j < 128) (hs : s < 128) (hh : h < 2 ^ 22) :
    let w := (packHdr0 t k l i j s h).toNat
    (w / 2 ^ 8) % 16 = k ∧
    (w / 2 ^ 12) % 16 = l ∧
    (w / 2 ^ 16) % 4096 = i ∧
    (w / 2 ^ 28) % 128 = j ∧
    (w / 2 ^ 35) % 128 = s ∧
    (w / 2 ^ 42) % 2 ^ 22 = h := by
  dsimp only
  have hw : (packHdr0 t k l i j s h).toNat =
      t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 35 + h * 2 ^ 42 := by
    simp only [packHdr0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hh]
    have hlt : t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 35 + h * 2 ^ 42 < 2 ^ 64 := by
      have hle : t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 35 + h * 2 ^ 42 ≤
          255 + 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 127 * 2 ^ 28 + 127 * 2 ^ 35 + (2 ^ 22 - 1) * 2 ^ 42 := by
        gcongr <;> omega
      exact lt_of_le_of_lt hle (by norm_num)
    exact Nat.mod_eq_of_lt hlt
  rw [hw]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem hiMaskOf_lt_22 {ns : List Node} (hlen : ns.length ≤ 22) :
    hiMaskOf ns < 2 ^ 22 := by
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
  | wctF j pos child chain step =>
    simp only [parents_length_wctF] at hlen
    rcases List.length_eq_one_iff.mp hlen with ⟨x, rfl⟩
    generalize hq_def : siteQuery (.wctF j pos child chain step) [x] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_F_WCT j.val pos.val child.val chain.val step.val [x] :=
      hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_F_WCT j.val child.val chain.val step.val (hiMaskOf [x]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have hw1 : (unpackWord q.2 1).toNat = pos.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_trans pos.isLt (by norm_num))
    have hch4096 : child.val < 4096 :=
      lt_of_lt_of_le child.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (wctHeight_le_ten j.val)) (by decide))
    have hci128 : chain.val < 128 := by have := chain.isLt; simp [WCT_LC] at this; omega
    have hst128 : step.val < 128 := by have := step.isLt; simp [WCT_WC] at this; omega
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_F_WCT j.val child.val chain.val step.val (hiMaskOf [x])
      (by decide) (by decide) (by omega) hch4096 hci128 hst128 (hiMaskOf_lt_22 (ns := [x]) (by simp))
    have hns : extractNodes q (hiMaskOf [x]) 1 = [x] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, KIND_F_WCT, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT,
      show ¬ (3 = 0) by decide, show ¬ (3 = 1) by decide, show ¬ (3 = 2) by decide,
      j.isLt, pos.isLt, child.isLt, chain.isLt, step.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩
  | wctLeaf j pos child =>
    simp only [parents_length_wctLeaf] at hlen
    generalize hq_def : siteQuery (.wctLeaf j pos child) xs = q
    have hsq : q = wireCircuit 2 (by decide) KIND_WCT_LEAF j.val pos.val child.val 0 0 xs := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_WCT_LEAF j.val child.val 0 0 (hiMaskOf xs) := by
      rw [hsq]; exact wireCircuit_word0 2 (by decide) _ _ _ _ _ _ _
    have hw1 : (unpackWord q.2 1).toNat = pos.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_trans pos.isLt (by norm_num))
    have hch4096 : child.val < 4096 :=
      lt_of_lt_of_le child.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (wctHeight_le_ten j.val)) (by decide))
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_WCT_LEAF j.val child.val 0 0 (hiMaskOf xs)
      (by decide) (by decide) (by omega) hch4096 (by decide) (by decide)
      (hiMaskOf_lt_22 (by rw [hlen]; simp [WCT_LC]))
    have hns : extractNodes q (hiMaskOf xs) WCT_LC = xs := by
      rw [hsq]
      have h := extractNodes_wireCircuit 2 (by decide) KIND_WCT_LEAF j.val pos.val child.val 0 0 xs
        (by rw [hlen]; simp [WCT_LC])
      rwa [hlen] at h
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, KIND_WCT_LEAF, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, KIND_F_WCT,
      show ¬ (4 = 0) by decide, show ¬ (4 = 1) by decide, show ¬ (4 = 2) by decide, show ¬ (4 = 3) by decide,
      j.isLt, pos.isLt, child.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, by rw [hlen, parents_length_wctLeaf]⟩
  | wctH j pos h idx =>
    simp only [parents_length_wctH] at hlen
    rcases List.length_eq_two.mp hlen with ⟨x0, x1, rfl⟩
    generalize hq_def : siteQuery (.wctH j pos h idx) [x0, x1] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_H_WCT j.val pos.val idx.val (h.val + 1) 0 [x0, x1] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_H_WCT j.val idx.val (h.val + 1) 0 (hiMaskOf [x0, x1]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have hw1 : (unpackWord q.2 1).toNat = pos.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_trans pos.isLt (by norm_num))
    have hidx4096 : idx.val < 4096 := by
      have h1 := idx.isLt
      have h2 := wctHeight_le_ten j.val
      have h3 : wctHeight j.val - 1 - h.val ≤ 10 := by omega
      exact lt_of_lt_of_le h1 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h3) (by decide))
    have hh128 : h.val + 1 < 128 := by have := h.isLt; have := wctHeight_le_ten j.val; omega
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_H_WCT j.val idx.val (h.val + 1) 0 (hiMaskOf [x0, x1])
      (by decide) (by decide) (by omega) hidx4096 hh128 (by decide) (hiMaskOf_lt_22 (ns := [x0, x1]) (by simp))
    have hns : extractNodes q (hiMaskOf [x0, x1]) 2 = [x0, x1] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x0, x1] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    have hhRange : 1 ≤ h.val + 1 ∧ h.val + 1 ≤ wctHeight j.val := by have := h.isLt; omega
    simp only [hns, KIND_H_WCT, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, KIND_F_WCT, KIND_WCT_LEAF,
      show ¬ (5 = 0) by decide, show ¬ (5 = 1) by decide, show ¬ (5 = 2) by decide,
      show ¬ (5 = 3) by decide, show ¬ (5 = 4) by decide,
      j.isLt, pos.isLt, hhRange, Nat.add_sub_cancel, idx.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, rfl⟩
  | forestRoot pos =>
    simp only [parents_length_forestRoot] at hlen
    generalize hq_def : siteQuery (.forestRoot pos) xs = q
    have hsq : q = wireCircuit 2 (by decide) KIND_FOREST_ROOT 0 pos.val 0 0 0 xs := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_FOREST_ROOT 0 0 0 0 (hiMaskOf xs) := by
      rw [hsq]; exact wireCircuit_word0 2 (by decide) _ _ _ _ _ _ _
    have hw1 : (unpackWord q.2 1).toNat = pos.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (lt_trans pos.isLt (by norm_num))
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_FOREST_ROOT 0 0 0 0 (hiMaskOf xs)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hiMaskOf_lt_22 (by omega))
    have hns : extractNodes q (hiMaskOf xs) 5 = xs := by
      rw [hsq]
      have h := extractNodes_wireCircuit 2 (by decide) KIND_FOREST_ROOT 0 pos.val 0 0 0 xs (by omega)
      rwa [hlen] at h
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    simp only [hns, KIND_FOREST_ROOT, KIND_F_HT, KIND_WOTS_LEAF, KIND_H_HT, KIND_F_WCT, KIND_WCT_LEAF,
      KIND_H_WCT,
      show ¬ (6 = 0) by decide, show ¬ (6 = 1) by decide, show ¬ (6 = 2) by decide,
      show ¬ (6 = 3) by decide, show ¬ (6 = 4) by decide, show ¬ (6 = 5) by decide,
      pos.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
    exact if_pos ⟨hq_def.symm, by rw [hlen, parents_length_forestRoot]⟩
  | htF l tree leaf chain step =>
    simp only [parents_length_htF] at hlen
    rcases List.length_eq_one_iff.mp hlen with ⟨x, rfl⟩
    generalize hq_def : siteQuery (.htF l tree leaf chain step) [x] = q
    have hsq : q = wireCircuit 1 (by decide) KIND_F_HT l.val tree.val leaf.val chain.val step.val [x] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_F_HT l.val leaf.val chain.val step.val (hiMaskOf [x]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have htr64 : tree.val < 2 ^ 64 :=
      lt_of_lt_of_le tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_34 l.val) (by decide)))
    have hw1 : (unpackWord q.2 1).toNat = tree.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt htr64
    have hlf4096 : leaf.val < 4096 :=
      lt_of_lt_of_le leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_nine l.val)) (by decide))
    have hch128 : chain.val < 128 := by have := chain.isLt; have := htL_le_21 l.val; omega
    have hst128 : step.val < 128 := by have := step.isLt; have := htW_sub_one_le_71 l.val; omega
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_F_HT l.val leaf.val chain.val step.val (hiMaskOf [x])
      (by decide) (by decide) (by omega) hlf4096 hch128 hst128 (hiMaskOf_lt_22 (ns := [x]) (by simp))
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
      lt_of_lt_of_le tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_34 l.val) (by decide)))
    have hw1 : (unpackWord q.2 1).toNat = tree.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt htr64
    have hlf4096 : leaf.val < 4096 :=
      lt_of_lt_of_le leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_nine l.val)) (by decide))
    have hxs22 : xs.length ≤ 22 := by rw [hlen]; have := htL_le_21 l.val; omega
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_WOTS_LEAF l.val leaf.val 0 0 (hiMaskOf xs)
      (by decide) (by decide) (by omega) hlf4096 (by decide) (by decide) (hiMaskOf_lt_22 hxs22)
    have hns : extractNodes q (hiMaskOf xs) (htL l.val) = xs := by
      rw [hsq]
      have h := extractNodes_wireCircuit 6 (by decide) KIND_WOTS_LEAF l.val tree.val leaf.val 0 0 xs
        (by rw [hlen]; have := htL_le_21 l.val; omega)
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
    have hsq : q = wireCircuit 1 (by decide) KIND_H_HT l.val tree.val idx.val (h.val + 1) 0 [x0, x1] := hq_def.symm
    have hw0 : unpackWord q.2 0 =
        packHdr0 TAG_CIRCUIT KIND_H_HT l.val idx.val (h.val + 1) 0 (hiMaskOf [x0, x1]) := by
      rw [hsq]; exact wireCircuit_word0 1 (by decide) _ _ _ _ _ _ _
    have htr64 : tree.val < 2 ^ 64 :=
      lt_of_lt_of_le tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_34 l.val) (by decide)))
    have hw1 : (unpackWord q.2 1).toNat = tree.val := by
      rw [hsq, wireCircuit_word1, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt htr64
    have hidx4096 : idx.val < 4096 := by
      have h1 := idx.isLt
      have h2 := htHeight_le_nine l.val
      have h3 : htHeight l.val - 1 - h.val ≤ 9 := by omega
      exact lt_of_lt_of_le h1 (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h3) (by decide))
    have hh128 : h.val + 1 < 128 := by have := h.isLt; have := htHeight_le_nine l.val; omega
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_H_HT l.val idx.val (h.val + 1) 0 (hiMaskOf [x0, x1])
      (by decide) (by decide) (by omega) hidx4096 hh128 (by decide) (hiMaskOf_lt_22 (ns := [x0, x1]) (by simp))
    have hns : extractNodes q (hiMaskOf [x0, x1]) 2 = [x0, x1] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x0, x1] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    have hhRange : 1 ≤ h.val + 1 ∧ h.val + 1 ≤ htHeight l.val := by have := h.isLt; omega
    simp only [hns, KIND_H_HT, KIND_F_HT, KIND_WOTS_LEAF, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide,
      l.isLt, tree.isLt, hhRange, Nat.add_sub_cancel, idx.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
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
  | .wct j pos child chain => wirePrf true j.val pos.val child.val (chain.val / 2) skSeed
  | .ht l tree leaf chain => wirePrf false l.val tree.val leaf.val (chain.val / 2) skSeed

/-- Helper for `prfFrame` taking already-extracted header fields. -/
def prfFrameFromFields (skSeed : BitVec 128) (q : Query) (kind layer tree leaf pair : Nat) :
    Option (Seed × Option Seed) :=
  if kind = 1 then
    if hj : layer < 5 then
      if hpos : tree < 2 ^ 43 then
        if hch : leaf < 2 ^ wctHeight layer then
          if hp : pair < 2 then
            if q = wirePrf true layer tree leaf pair skSeed then
              let s0 : Seed := .wct ⟨layer, hj⟩ ⟨tree, hpos⟩ ⟨leaf, hch⟩
                ⟨2 * pair, by simp [WCT_LC]; omega⟩
              let s1 : Seed := .wct ⟨layer, hj⟩ ⟨tree, hpos⟩ ⟨leaf, hch⟩
                ⟨2 * pair + 1, by simp [WCT_LC]; omega⟩
              some (s0, some s1)
            else none
          else none
        else none
      else none
    else none
  else if kind = 0 then
    if hl : layer < 5 then
      if htr : tree < 2 ^ htTreeBits layer then
        if hlf : leaf < 2 ^ htHeight layer then
          if hp : pair < (htL layer + 1) / 2 then
            if q = wirePrf false layer tree leaf pair skSeed then
              let s0 : Seed := .ht ⟨layer, hl⟩ ⟨tree, htr⟩ ⟨leaf, hlf⟩ ⟨2 * pair, by dsimp only; omega⟩
              let s1 : Option Seed :=
                if h1 : 2 * pair + 1 < htL layer then
                  some (.ht ⟨layer, hl⟩ ⟨tree, htr⟩ ⟨leaf, hlf⟩ ⟨2 * pair + 1, h1⟩)
                else none
              some (s0, s1)
            else none
          else none
        else none
      else none
    else none
  else none

/-- Decidable inverse of valid `wirePrf` queries under `skSeed`. -/
def prfFrame (skSeed : BitVec 128) (q : Query) : Option (Seed × Option Seed) :=
  let w0 := (unpackWord q.2 0).toNat
  let tree := (unpackWord q.2 1).toNat
  prfFrameFromFields skSeed q ((w0 / 2 ^ 8) % 16) ((w0 / 2 ^ 12) % 16) tree
    ((w0 / 2 ^ 16) % 4096) ((w0 / 2 ^ 28) % 128)

private theorem wirePrf_word0 (isWct : Bool) (l tr lf p : Nat) (skSeed : BitVec 128) :
    unpackWord (wirePrf isWct l tr lf p skSeed).2 0 =
      packHdr0 TAG_PRF (if isWct then 1 else 0) l lf p 0 0 := by
  rw [wirePrf, query_word 1 (by decide) _ (by decide)]; rfl

private theorem wirePrf_word1 (isWct : Bool) (l tr lf p : Nat) (skSeed : BitVec 128) :
    unpackWord (wirePrf isWct l tr lf p skSeed).2 1 = BitVec.ofNat 64 tr := by
  rw [wirePrf, query_word 1 (by decide) _ (by decide)]; rfl

theorem prfFrame_wirePrf_wct (skSeed : BitVec 128)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val)) (pair : Fin 2) :
    prfFrame skSeed (wirePrf true j.val pos.val child.val pair.val skSeed) =
      some (.wct j pos child ⟨2 * pair.val, by simp [WCT_LC]; omega⟩,
            some (.wct j pos child ⟨2 * pair.val + 1, by simp [WCT_LC]; omega⟩)) := by
  generalize hq_def : wirePrf true j.val pos.val child.val pair.val skSeed = q
  have hw0 : unpackWord q.2 0 =
      packHdr0 TAG_PRF 1 j.val child.val pair.val 0 0 := by
    rw [← hq_def]; exact wirePrf_word0 true _ _ _ _ _
  have hw1 : (unpackWord q.2 1).toNat = pos.val := by
    rw [← hq_def, wirePrf_word1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_trans pos.isLt (by norm_num))
  have hch4096 : child.val < 4096 :=
    lt_of_lt_of_le child.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (wctHeight_le_ten j.val)) (by decide))
  have hf := packHdr0_fields_extract TAG_PRF 1 j.val child.val pair.val 0 0
    (by decide) (by decide) (by omega) hch4096 (by omega) (by decide) (by decide)
  unfold prfFrame
  dsimp only at hf ⊢
  rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1]
  unfold prfFrameFromFields
  simp only [j.isLt, pos.isLt, child.isLt, pair.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
  exact if_pos hq_def.symm

theorem prfFrame_wirePrf_ht (skSeed : BitVec 128)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (pair : Fin ((htL l.val + 1) / 2)) :
    prfFrame skSeed (wirePrf false l.val tree.val leaf.val pair.val skSeed) =
      some (.ht l tree leaf ⟨2 * pair.val, by omega⟩,
            if h1 : 2 * pair.val + 1 < htL l.val then
              some (.ht l tree leaf ⟨2 * pair.val + 1, h1⟩)
            else none) := by
  generalize hq_def : wirePrf false l.val tree.val leaf.val pair.val skSeed = q
  have hw0 : unpackWord q.2 0 =
      packHdr0 TAG_PRF 0 l.val leaf.val pair.val 0 0 := by
    rw [← hq_def]; exact wirePrf_word0 false _ _ _ _ _
  have htr64 : tree.val < 2 ^ 64 :=
    lt_of_lt_of_le tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_34 l.val) (by decide)))
  have hw1 : (unpackWord q.2 1).toNat = tree.val := by
    rw [← hq_def, wirePrf_word1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt htr64
  have hlf4096 : leaf.val < 4096 :=
    lt_of_lt_of_le leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_nine l.val)) (by decide))
  have hp128 : pair.val < 128 := by have := pair.isLt; have := htL_le_21 l.val; omega
  have hf := packHdr0_fields_extract TAG_PRF 0 l.val leaf.val pair.val 0 0
    (by decide) (by decide) (by omega) hlf4096 hp128 (by decide) (by decide)
  unfold prfFrame
  dsimp only at hf ⊢
  rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1]
  unfold prfFrameFromFields
  simp only [show ¬ (0 = 1) by decide, l.isLt, tree.isLt, leaf.isLt, pair.isLt,
    ↓reduceIte, ↓reduceDIte, Fin.eta]
  exact if_pos hq_def.symm

theorem wirePrf_of_prfFrame {skSeed : BitVec 128} {q : Query} {s0 : Seed} {os1 : Option Seed}
    (hf : prfFrame skSeed q = some (s0, os1)) :
    q = seedPrfQuery skSeed s0 ∧ (∀ s1, os1 = some s1 → q = seedPrfQuery skSeed s1) := by
  unfold prfFrame prfFrameFromFields at hf
  dsimp only at hf
  set w0 := (unpackWord q.2 0).toNat
  set tree := (unpackWord q.2 1).toNat
  set kind := (w0 / 2 ^ 8) % 16
  set layer := (w0 / 2 ^ 12) % 16
  set leaf := (w0 / 2 ^ 16) % 4096
  set pair := (w0 / 2 ^ 28) % 128
  by_cases hk1 : kind = 1
  · rw [if_pos hk1] at hf
    by_cases hj : layer < 5
    · rw [dif_pos hj] at hf
      by_cases hpos : tree < 2 ^ 43
      · rw [dif_pos hpos] at hf
        by_cases hch : leaf < 2 ^ wctHeight layer
        · rw [dif_pos hch] at hf
          by_cases hp : pair < 2
          · rw [dif_pos hp] at hf
            by_cases hq : q = wirePrf true layer tree leaf pair skSeed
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
        · rw [dif_neg hch] at hf; cases hf
      · rw [dif_neg hpos] at hf; cases hf
    · rw [dif_neg hj] at hf; cases hf
  · rw [if_neg hk1] at hf
    by_cases hk0 : kind = 0
    · rw [if_pos hk0] at hf
      by_cases hl : layer < 5
      · rw [dif_pos hl] at hf
        by_cases htr : tree < 2 ^ htTreeBits layer
        · rw [dif_pos htr] at hf
          by_cases hlf : leaf < 2 ^ htHeight layer
          · rw [dif_pos hlf] at hf
            by_cases hp : pair < (htL layer + 1) / 2
            · rw [dif_pos hp] at hf
              by_cases hq : q = wirePrf false layer tree leaf pair skSeed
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
  cases s0 <;> simp only [seedPrfQuery, queryTag_wirePrf]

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

/-- 129-bit node value carried on wire label `u`. -/
def labelNode (v : CircuitVals) : Label → Node
  | .inl s => seedNode (v.sv s)
  | .inr s => v.nv s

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

theorem circuitOverlay_prf_wct (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val)) (pair : Fin 2) :
    circuitOverlay base skSeed v (wirePrf true j.val pos.val child.val pair.val skSeed) =
      combinePrfAns (v.sv (.wct j pos child ⟨2 * pair.val, by simp [WCT_LC]; omega⟩))
                    (v.sv (.wct j pos child ⟨2 * pair.val + 1, by simp [WCT_LC]; omega⟩)) :=
  circuitOverlay_of_prfFrame_some (prfFrame_wirePrf_wct skSeed j pos child pair)

theorem circuitOverlay_prf_ht_lo (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (pair : Fin ((htL l.val + 1) / 2)) :
    (circuitOverlay base skSeed v (wirePrf false l.val tree.val leaf.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val, by omega⟩) := by
  have hpf := prfFrame_wirePrf_ht skSeed l tree leaf pair
  by_cases h1 : 2 * pair.val + 1 < htL l.val
  · rw [dif_pos h1] at hpf
    rw [circuitOverlay_of_prfFrame_some hpf, extractLo_combinePrfAns]
  · rw [dif_neg h1] at hpf
    rw [circuitOverlay_of_prfFrame_none hpf, extractLo_combinePrfAns]

theorem circuitOverlay_prf_ht_hi (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (pair : Fin ((htL l.val + 1) / 2)) (h1 : 2 * pair.val + 1 < htL l.val) :
    (circuitOverlay base skSeed v (wirePrf false l.val tree.val leaf.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val + 1, h1⟩) := by
  have hpf := prfFrame_wirePrf_ht skSeed l tree leaf pair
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
  prfWctLo : ∀ (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val)) (pair : Fin 2),
    (h (wirePrf true j.val pos.val child.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.wct j pos child ⟨2 * pair.val, by simp [WCT_LC]; omega⟩)
  prfWctHi : ∀ (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val)) (pair : Fin 2),
    (h (wirePrf true j.val pos.val child.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.wct j pos child ⟨2 * pair.val + 1, by simp [WCT_LC]; omega⟩)
  prfHtLo : ∀ (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
      (pair : Fin ((htL l.val + 1) / 2)),
    (h (wirePrf false l.val tree.val leaf.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val, by omega⟩)
  prfHtHi : ∀ (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
      (pair : Fin ((htL l.val + 1) / 2)) (h1 : 2 * pair.val + 1 < htL l.val),
    (h (wirePrf false l.val tree.val leaf.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val + 1, h1⟩)
  site : ∀ s : Site, ansNode (h (canonicalQuery v s)) = v.nv s

theorem circuitOverlay_agrees (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) :
    AgreesOnCircuit (circuitOverlay base skSeed v) skSeed v where
  prfWctLo j pos child pair := by rw [circuitOverlay_prf_wct, extractLo_combinePrfAns]
  prfWctHi j pos child pair := by rw [circuitOverlay_prf_wct, extractHi_combinePrfAns]
  prfHtLo := circuitOverlay_prf_ht_lo base skSeed v
  prfHtHi := circuitOverlay_prf_ht_hi base skSeed v
  site s := by rw [circuitOverlay_canonicalQuery, ansNode_combineSiteAns]

/-! ### Canonical Signature Components and Slice Helpers -/

private theorem map_finRange_succ {α : Type} (n : Nat) (f : Fin (n + 1) → α) :
    (List.finRange (n + 1)).map f =
      (List.finRange n).map (fun i => f ⟨i.val, by omega⟩) ++ [f ⟨n, by omega⟩] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_finRange] at h1
    by_cases hi : i < n
    · simp [List.getElem_append_left, hi]
    · have hin : i = n := by omega
      subst hin
      simp [List.getElem_append_right]

private theorem map_finRange_succ_cons {α : Type} (n : Nat) (f : Fin (n + 1) → α) :
    (List.finRange (n + 1)).map f =
      f ⟨0, by omega⟩ :: (List.finRange n).map (fun i => f ⟨i.val + 1, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    cases i with
    | zero => simp
    | succ k => simp

private theorem flatMap_finRange_succ_cons {α : Type} (n : Nat) (f : Fin (n + 1) → List α) :
    (List.finRange (n + 1)).flatMap f =
      f ⟨0, by omega⟩ ++ (List.finRange n).flatMap (fun i => f ⟨i.val + 1, by omega⟩) := by
  have h1 : List.finRange (n + 1) = ⟨0, by omega⟩ :: (List.finRange n).map (fun i => ⟨i.val + 1, by omega⟩) := by
    simpa using map_finRange_succ_cons n id
  rw [h1, List.flatMap_cons, List.flatMap_map]

private theorem map_finRange_congr {α : Type} {m n : Nat} (hmn : m = n)
    (f : Fin m → α) (g : Fin n → α)
    (hfg : ∀ i (hi : i < m), f ⟨i, hi⟩ = g ⟨i, hmn ▸ hi⟩) :
    (List.finRange m).map f = (List.finRange n).map g := by
  subst hmn
  apply List.map_congr_left
  intro i _; exact hfg i.val i.isLt

/-- Canonical `WCT_LC` saved WCT chain nodes for a step function `vf`. -/
def wctSavedChainsOfFn (v : CircuitVals) (j : Fin 5) (pos : Fin (2 ^ 43))
    (child : Fin (2 ^ wctHeight j.val)) (vf : Nat → Nat) : List Node :=
  (List.finRange WCT_LC).map fun ci =>
    labelNode v (wctChainLabel j pos child ci (WCT_WC - 1 - vf ci.val) (Nat.sub_le _ _))

/-- Canonical `WCT_LC` saved WCT chain nodes for codeword rank `rank`. -/
def wctSavedChains (v : CircuitVals) (j : Fin 5) (pos : Fin (2 ^ 43))
    (child : Fin (2 ^ wctHeight j.val)) (rank : Fin WCT_M) : List Node :=
  (List.finRange WCT_LC).map fun ci =>
    labelNode v (wctChainLabel j pos child ci (WCT_WC - 1 - (wctUnrank rank ci).val) (Nat.sub_le _ _))

/-- Canonical WCT authentication path of length `height` (`≤ wctHeight j`) for leaf `child`. -/
def wctAuthPath (v : CircuitVals) (j : Fin 5) (pos : Fin (2 ^ 43))
    (child : Fin (2 ^ wctHeight j.val)) (height : Nat) (hh : height ≤ wctHeight j.val) : List Node :=
  (List.finRange height).map fun lvl =>
    v.nv (wctTreeLabel j pos lvl.val (siblingIdx (child.val / 2 ^ lvl.val))
      (by omega) (siblingIdx_div_pow_lt child.isLt (by omega)))

/-- Canonical `htL l` saved HT WOTS+C chain nodes for a step function `vf`. -/
def htSavedChainsOfFn (v : CircuitVals) (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (vf : Nat → Nat) : List Node :=
  (List.finRange (htL l.val)).map fun ci =>
    labelNode v (htChainLabel l tree leaf ci (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))

/-- Canonical `htL l` saved HT WOTS+C chain nodes for codeword `vHt`. -/
def htSavedChains (v : CircuitVals) (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (vHt : WotsDigits) : List Node :=
  (List.finRange (htL l.val)).map fun ci =>
    labelNode v (htChainLabel l tree leaf ci
      (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (htL_le_21 l.val)⟩).val)
      (Nat.sub_le _ _))

/-- Canonical HT authentication path of length `height` (`≤ htHeight l`) for leaf `leaf`. -/
def htAuthPath (v : CircuitVals) (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (height : Nat) (hh : height ≤ htHeight l.val) : List Node :=
  (List.finRange height).map fun lvl =>
    v.nv (htTreeLabel l tree lvl.val (siblingIdx (leaf.val / 2 ^ lvl.val))
      (by omega) (siblingIdx_div_pow_lt leaf.isLt (by omega)))

/-- Canonical 5 WCT tree roots feeding into `forestRoot pos`. -/
def canonicalWctRoots (v : CircuitVals) (pos : Fin (2 ^ 43)) : List Node :=
  (List.finRange 5).map fun j =>
    v.nv (.wctH j pos ⟨wctHeight j.val - 1, by have := wctHeight_pos j.val; omega⟩ ⟨0, by simp⟩)

/-- Canonical `WCT_LC + wctHeight j` signature nodes for WCT tree `j`. -/
def canonicalWctTreeNodes (v : CircuitVals) (j : Fin 5) (pos : Fin (2 ^ 43))
    (coord : Fin (2 ^ wctHeight j.val) × Fin WCT_M) : List Node :=
  wctSavedChains v j pos coord.1 coord.2 ++ wctAuthPath v j pos coord.1 (wctHeight j.val) le_rfl

/-- Canonical 66 WCT signature nodes across all 5 trees. -/
def canonicalWctNodes (v : CircuitVals) (pos : Fin (2 ^ 43))
    (coords : WctCoords) : List Node :=
  (List.finRange 5).flatMap fun j => canonicalWctTreeNodes v j pos (coords j)

/-- Canonical HT signature nodes (`htL l` chain + `htHeight l` auth) for layer `l`. -/
def canonicalHtLayerNodes (v : CircuitVals) (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (vHt : WotsDigits) : List Node :=
  htSavedChains v l tree leaf vHt ++ htAuthPath v l tree leaf (htHeight l.val) le_rfl

/-- Canonical 211-node signature payload list determined by `(v, gd, cws)`. -/
def canonicalSigNodesList (v : CircuitVals) (gd : GoodDigest) (cws : Fin 5 → WotsDigits) : List Node :=
  let pos : Fin (2 ^ 43) := ⟨gd.1.toNat, gd.1.isLt⟩
  canonicalWctNodes v pos gd.2 ++
    (List.finRange 5).flatMap fun l =>
      let w := wotsLeafOfPos l pos
      canonicalHtLayerNodes v l w.tree w.leaf (cws l)

/-- Canonical 211-node signature array `Fin TOTAL_NODES → Node`. -/
def canonicalSigNodes (v : CircuitVals) (gd : GoodDigest) (cws : Fin 5 → WotsDigits) :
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

theorem canonicalSigNodes_eq_of_slices (v : CircuitVals) (gd : GoodDigest) (cws : Fin 5 → WotsDigits)
    (nodes : Fin TOTAL_NODES → Node)
    (hwctCh : ∀ j : Fin 5,
      sliceNodes nodes (wctSigBase j.val) WCT_LC =
        wctSavedChains v j ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 j).1 (gd.2 j).2)
    (hwctAuth : ∀ j : Fin 5,
      sliceNodes nodes (wctSigBase j.val + WCT_LC) (wctHeight j.val) =
        wctAuthPath v j ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 j).1 (wctHeight j.val) le_rfl)
    (hhtCh : ∀ l : Fin 5,
      let w := wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩
      sliceNodes nodes (htSigBase l.val) (htL l.val) = htSavedChains v l w.tree w.leaf (cws l))
    (hhtAuth : ∀ l : Fin 5,
      let w := wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩
      sliceNodes nodes (htSigBase l.val + htL l.val) (htHeight l.val) =
        htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl) :
    nodes = canonicalSigNodes v gd cws := by
  have hfull : sliceNodes nodes 0 TOTAL_NODES = canonicalSigNodesList v gd cws := by
    have hfin5 : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
        ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
    have hsplit : sliceNodes nodes 0 TOTAL_NODES =
        (sliceNodes nodes 0 4 ++ sliceNodes nodes 4 10) ++
        (sliceNodes nodes 14 4 ++ sliceNodes nodes 18 9) ++
        (sliceNodes nodes 27 4 ++ sliceNodes nodes 31 9) ++
        (sliceNodes nodes 40 4 ++ sliceNodes nodes 44 9) ++
        (sliceNodes nodes 53 4 ++ sliceNodes nodes 57 9) ++
        (sliceNodes nodes 66 21 ++ sliceNodes nodes 87 9) ++
        (sliceNodes nodes 96 21 ++ sliceNodes nodes 117 9) ++
        (sliceNodes nodes 126 20 ++ sliceNodes nodes 146 9) ++
        (sliceNodes nodes 155 20 ++ sliceNodes nodes 175 8) ++
        (sliceNodes nodes 183 20 ++ sliceNodes nodes 203 8) := by
      have s0 := sliceNodes_add nodes 0 4 207
      have s1 := sliceNodes_add nodes 4 10 197
      have s2 := sliceNodes_add nodes 14 4 193
      have s3 := sliceNodes_add nodes 18 9 184
      have s4 := sliceNodes_add nodes 27 4 180
      have s5 := sliceNodes_add nodes 31 9 171
      have s6 := sliceNodes_add nodes 40 4 167
      have s7 := sliceNodes_add nodes 44 9 158
      have s8 := sliceNodes_add nodes 53 4 154
      have s9 := sliceNodes_add nodes 57 9 145
      have s10 := sliceNodes_add nodes 66 21 124
      have s11 := sliceNodes_add nodes 87 9 115
      have s12 := sliceNodes_add nodes 96 21 94
      have s13 := sliceNodes_add nodes 117 9 85
      have s14 := sliceNodes_add nodes 126 20 65
      have s15 := sliceNodes_add nodes 146 9 56
      have s16 := sliceNodes_add nodes 155 20 36
      have s17 := sliceNodes_add nodes 175 8 28
      have s18 := sliceNodes_add nodes 183 20 8
      change sliceNodes nodes 0 (4 + 207) = _
      rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
      simp only [List.append_assoc]
    rw [hsplit]
    unfold canonicalSigNodesList canonicalWctNodes canonicalWctTreeNodes canonicalHtLayerNodes
    dsimp only
    rw [hfin5]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have w0c : sliceNodes nodes 0 4 = wctSavedChains v ⟨0, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 ⟨0, by decide⟩).1 (gd.2 ⟨0, by decide⟩).2 := by
      have h := hwctCh ⟨0, by decide⟩; exact h
    have w0a : sliceNodes nodes 4 10 = wctAuthPath v ⟨0, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 ⟨0, by decide⟩).1 (wctHeight 0) le_rfl := by
      have h := hwctAuth ⟨0, by decide⟩; exact h
    have w1c : sliceNodes nodes 14 4 = wctSavedChains v ⟨1, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 ⟨1, by decide⟩).1 (gd.2 ⟨1, by decide⟩).2 := by
      have h := hwctCh ⟨1, by decide⟩; exact h
    have w1a : sliceNodes nodes 18 9 = wctAuthPath v ⟨1, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 ⟨1, by decide⟩).1 (wctHeight 1) le_rfl := by
      have h := hwctAuth ⟨1, by decide⟩; exact h
    have w2c : sliceNodes nodes 27 4 = wctSavedChains v ⟨2, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 ⟨2, by decide⟩).1 (gd.2 ⟨2, by decide⟩).2 := by
      have h := hwctCh ⟨2, by decide⟩; exact h
    have w2a : sliceNodes nodes 31 9 = wctAuthPath v ⟨2, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 ⟨2, by decide⟩).1 (wctHeight 2) le_rfl := by
      have h := hwctAuth ⟨2, by decide⟩; exact h
    have w3c : sliceNodes nodes 40 4 = wctSavedChains v ⟨3, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 ⟨3, by decide⟩).1 (gd.2 ⟨3, by decide⟩).2 := by
      have h := hwctCh ⟨3, by decide⟩; exact h
    have w3a : sliceNodes nodes 44 9 = wctAuthPath v ⟨3, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 ⟨3, by decide⟩).1 (wctHeight 3) le_rfl := by
      have h := hwctAuth ⟨3, by decide⟩; exact h
    have w4c : sliceNodes nodes 53 4 = wctSavedChains v ⟨4, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 ⟨4, by decide⟩).1 (gd.2 ⟨4, by decide⟩).2 := by
      have h := hwctCh ⟨4, by decide⟩; exact h
    have w4a : sliceNodes nodes 57 9 = wctAuthPath v ⟨4, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 ⟨4, by decide⟩).1 (wctHeight 4) le_rfl := by
      have h := hwctAuth ⟨4, by decide⟩; exact h
    have h0c : sliceNodes nodes 66 21 = htSavedChains v ⟨0, by decide⟩ (wotsLeafOfPos ⟨0, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).tree (wotsLeafOfPos ⟨0, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).leaf (cws ⟨0, by decide⟩) := by
      have h := hhtCh ⟨0, by decide⟩; exact h
    have h0a : sliceNodes nodes 87 9 = htAuthPath v ⟨0, by decide⟩ (wotsLeafOfPos ⟨0, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).tree (wotsLeafOfPos ⟨0, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).leaf (htHeight 0) le_rfl := by
      have h := hhtAuth ⟨0, by decide⟩; exact h
    have h1c : sliceNodes nodes 96 21 = htSavedChains v ⟨1, by decide⟩ (wotsLeafOfPos ⟨1, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).tree (wotsLeafOfPos ⟨1, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).leaf (cws ⟨1, by decide⟩) := by
      have h := hhtCh ⟨1, by decide⟩; exact h
    have h1a : sliceNodes nodes 117 9 = htAuthPath v ⟨1, by decide⟩ (wotsLeafOfPos ⟨1, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).tree (wotsLeafOfPos ⟨1, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).leaf (htHeight 1) le_rfl := by
      have h := hhtAuth ⟨1, by decide⟩; exact h
    have h2c : sliceNodes nodes 126 20 = htSavedChains v ⟨2, by decide⟩ (wotsLeafOfPos ⟨2, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).tree (wotsLeafOfPos ⟨2, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).leaf (cws ⟨2, by decide⟩) := by
      have h := hhtCh ⟨2, by decide⟩; exact h
    have h2a : sliceNodes nodes 146 9 = htAuthPath v ⟨2, by decide⟩ (wotsLeafOfPos ⟨2, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).tree (wotsLeafOfPos ⟨2, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).leaf (htHeight 2) le_rfl := by
      have h := hhtAuth ⟨2, by decide⟩; exact h
    have h3c : sliceNodes nodes 155 20 = htSavedChains v ⟨3, by decide⟩ (wotsLeafOfPos ⟨3, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).tree (wotsLeafOfPos ⟨3, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).leaf (cws ⟨3, by decide⟩) := by
      have h := hhtCh ⟨3, by decide⟩; exact h
    have h3a : sliceNodes nodes 175 8 = htAuthPath v ⟨3, by decide⟩ (wotsLeafOfPos ⟨3, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).tree (wotsLeafOfPos ⟨3, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).leaf (htHeight 3) le_rfl := by
      have h := hhtAuth ⟨3, by decide⟩; exact h
    have h4c : sliceNodes nodes 183 20 = htSavedChains v ⟨4, by decide⟩ (wotsLeafOfPos ⟨4, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).tree (wotsLeafOfPos ⟨4, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).leaf (cws ⟨4, by decide⟩) := by
      have h := hhtCh ⟨4, by decide⟩; exact h
    have h4a : sliceNodes nodes 203 8 = htAuthPath v ⟨4, by decide⟩ (wotsLeafOfPos ⟨4, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).tree (wotsLeafOfPos ⟨4, by decide⟩ ⟨gd.1.toNat, gd.1.isLt⟩).leaf (htHeight 4) le_rfl := by
      have h := hhtAuth ⟨4, by decide⟩; exact h
    rw [w0c, w0a, w1c, w1a, w2c, w2a, w3c, w3a, w4c, w4a,
        h0c, h0a, h1c, h1a, h2c, h2a, h3c, h3a, h4c, h4a]
    simp only [List.append_assoc]
  funext k
  unfold canonicalSigNodes
  rw [← hfull]
  simp only [sliceNodes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
    k.isLt, Nat.zero_add, Option.map_some, Option.getD_some, ↓reduceDIte, Fin.eta]

/-! ### Canonical Query Expansion Lemmas (opaque to `packWords`) -/

private theorem canonicalQuery_wctF (v : CircuitVals)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val)) (ci : Fin WCT_LC) (step : Fin (WCT_WC - 1)) :
    canonicalQuery v (.wctF j pos child ci step) =
      wireF true j.val pos.val child.val ci.val step.val
        (labelNode v (wctChainLabel j pos child ci step.val (by omega))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil, List.getD_cons_zero]

private theorem canonicalQuery_htF (v : CircuitVals)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (ci : Fin (htL l.val)) (step : Fin (htW l.val - 1)) :
    canonicalQuery v (.htF l tree leaf ci step) =
      wireF false l.val tree.val leaf.val ci.val step.val
        (labelNode v (htChainLabel l tree leaf ci step.val (by omega))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil, List.getD_cons_zero]

private theorem canonicalQuery_wctH (v : CircuitVals)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (h : Fin (wctHeight j.val)) (idx : Fin (2 ^ (wctHeight j.val - 1 - h.val))) :
    canonicalQuery v (.wctH j pos h idx) =
      wireH true j.val pos.val idx.val (h.val + 1)
        (v.nv (wctTreeLabel j pos h.val (2 * idx.val) (by omega)
          (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))))
        (v.nv (wctTreeLabel j pos h.val (2 * idx.val + 1) (by omega)
          (two_mul_add_one_lt_pow idx.isLt (by omega)))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, labelNode]

private theorem canonicalQuery_htH (v : CircuitVals)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (h : Fin (htHeight l.val))
    (idx : Fin (2 ^ (htHeight l.val - 1 - h.val))) :
    canonicalQuery v (.htH l tree h idx) =
      wireH false l.val tree.val idx.val (h.val + 1)
        (v.nv (htTreeLabel l tree h.val (2 * idx.val) (by omega)
          (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))))
        (v.nv (htTreeLabel l tree h.val (2 * idx.val + 1) (by omega)
          (two_mul_add_one_lt_pow idx.isLt (by omega)))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil,
    List.getD_cons_zero, List.getD_cons_succ, labelNode]

/-! ### Honest Evaluation Theorems under `AgreesOnCircuit` -/

theorem eval_chainM_wct_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val)) (ci : Fin WCT_LC) :
    ∀ steps start (hle : start + steps ≤ WCT_WC - 1),
      evalWithAnswerFn h (chainM true j.val pos.val child.val ci.val start steps
        (labelNode v (wctChainLabel j pos child ci start (by omega)))) =
      labelNode v (wctChainLabel j pos child ci (start + steps) hle) := by
  intro steps
  induction steps with
  | zero => intro start _; simp only [chainM, evalWithAnswerFn_pure, Nat.add_zero]
  | succ steps ih =>
    intro start hle
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hstep : ansNode (h (wireF true j.val pos.val child.val ci.val start
        (labelNode v (wctChainLabel j pos child ci start (by omega))))) =
        labelNode v (wctChainLabel j pos child ci (start + 1) (by omega)) := by
      rw [← canonicalQuery_wctF v j pos child ci ⟨start, by omega⟩, hag.site]
      rfl
    rw [hstep]
    have hih := ih (start + 1) (by omega)
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    rw [hih]; simp only [hadd]

theorem eval_chainM_ht_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) :
    ∀ steps start (hle : start + steps ≤ htW l.val - 1),
      evalWithAnswerFn h (chainM false l.val tree.val leaf.val ci.val start steps
        (labelNode v (htChainLabel l tree leaf ci start (by omega)))) =
      labelNode v (htChainLabel l tree leaf ci (start + steps) hle) := by
  intro steps
  induction steps with
  | zero => intro start _; simp only [chainM, evalWithAnswerFn_pure, Nat.add_zero]
  | succ steps ih =>
    intro start hle
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hstep : ansNode (h (wireF false l.val tree.val leaf.val ci.val start
        (labelNode v (htChainLabel l tree leaf ci start (by omega))))) =
        labelNode v (htChainLabel l tree leaf ci (start + 1) (by omega)) := by
      rw [← canonicalQuery_htF v l tree leaf ci ⟨start, by omega⟩, hag.site]
      rfl
    rw [hstep]
    have hih := ih (start + 1) (by omega)
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    rw [hih]; simp only [hadd]

private theorem eval_chainWithSave_wct_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val)) (ci : Fin WCT_LC)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV true j.val saveV) :
    evalWithAnswerFn h (chainWithSave true j.val pos.val child.val ci.val (WCT_WC - 1) saveV
      (seedNode (v.sv (.wct j pos child ci)))) =
    (labelNode v (wctChainLabel j pos child ci (WCT_WC - 1) le_rfl),
     match saveV with
     | none => none
     | some vf => some (labelNode v (wctChainLabel j pos child ci (WCT_WC - 1 - vf ci.val) (Nat.sub_le _ _)))) := by
  cases saveV with
  | none =>
    simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hc := eval_chainM_wct_honest hag j pos child ci (WCT_WC - 1) 0 (by simp [WCT_WC])
    simp only [Nat.zero_add] at hc
    simpa [wctChainLabel, labelNode] using hc
  | some vf =>
    have hle : vf ci.val ≤ WCT_WC - 1 := by
      have := hsv ci.val (by simp only [leafL, ↓reduceIte]; exact ci.isLt)
      simpa [leafMaxStep] using this
    simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have h1 : evalWithAnswerFn h (chainM true j.val pos.val child.val ci.val 0 (WCT_WC - 1 - vf ci.val)
        (seedNode (v.sv (.wct j pos child ci)))) =
        labelNode v (wctChainLabel j pos child ci (WCT_WC - 1 - vf ci.val) (Nat.sub_le _ _)) := by
      have hc := eval_chainM_wct_honest hag j pos child ci (WCT_WC - 1 - vf ci.val) 0 (by omega)
      simp only [Nat.zero_add] at hc
      exact hc
    have h2 : evalWithAnswerFn h (chainM true j.val pos.val child.val ci.val (WCT_WC - 1 - vf ci.val) (vf ci.val)
        (labelNode v (wctChainLabel j pos child ci (WCT_WC - 1 - vf ci.val) (Nat.sub_le _ _)))) =
        labelNode v (wctChainLabel j pos child ci (WCT_WC - 1) le_rfl) := by
      have hc := eval_chainM_wct_honest hag j pos child ci (vf ci.val) (WCT_WC - 1 - vf ci.val) (by omega)
      simp only [show WCT_WC - 1 - vf ci.val + vf ci.val = WCT_WC - 1 by omega] at hc
      exact hc
    rw [h1, h2]

private theorem eval_chainWithSave_ht_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val))
    (saveV : Option (Nat → Nat)) (hsv : validSaveV false l.val saveV) :
    evalWithAnswerFn h (chainWithSave false l.val tree.val leaf.val ci.val (htW l.val - 1) saveV
      (seedNode (v.sv (.ht l tree leaf ci)))) =
    (labelNode v (htChainLabel l tree leaf ci (htW l.val - 1) le_rfl),
     match saveV with
     | none => none
     | some vf => some (labelNode v (htChainLabel l tree leaf ci (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))) := by
  cases saveV with
  | none =>
    simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hc := eval_chainM_ht_honest hag l tree leaf ci (htW l.val - 1) 0 (by omega)
    simp only [Nat.zero_add] at hc
    simpa [htChainLabel, labelNode] using hc
  | some vf =>
    have hle : vf ci.val ≤ htW l.val - 1 := by
      have := hsv ci.val (by simp [leafL, ci.isLt])
      simpa [leafMaxStep] using this
    simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have h1 : evalWithAnswerFn h (chainM false l.val tree.val leaf.val ci.val 0 (htW l.val - 1 - vf ci.val)
        (seedNode (v.sv (.ht l tree leaf ci)))) =
        labelNode v (htChainLabel l tree leaf ci (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)) := by
      have hc := eval_chainM_ht_honest hag l tree leaf ci (htW l.val - 1 - vf ci.val) 0 (by omega)
      simp only [Nat.zero_add] at hc
      exact hc
    have h2 : evalWithAnswerFn h (chainM false l.val tree.val leaf.val ci.val (htW l.val - 1 - vf ci.val) (vf ci.val)
        (labelNode v (htChainLabel l tree leaf ci (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))) =
        labelNode v (htChainLabel l tree leaf ci (htW l.val - 1) le_rfl) := by
      have hc := eval_chainM_ht_honest hag l tree leaf ci (vf ci.val) (htW l.val - 1 - vf ci.val) (by omega)
      simp only [show htW l.val - 1 - vf ci.val + vf ci.val = htW l.val - 1 by omega] at hc
      exact hc
    rw [h1, h2]

theorem eval_leafM_wct_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val))
    (saveV : Option (Nat → Nat)) (hsv : validSaveV true j.val saveV) :
    evalWithAnswerFn h (leafM true skSeed j.val pos.val child.val saveV) =
      (v.nv (.wctLeaf j pos child),
       saveV.elim [] (wctSavedChainsOfFn v j pos child)) := by
  have hgo : ∀ (rem pair : Nat) (hpr : pair + rem = 2) (ends saved : List Node),
      ends = ((List.finRange (2 * pair)).map fun ci =>
        labelNode v (wctChainLabel j pos child ⟨ci.val, by simp [WCT_LC]; omega⟩ (WCT_WC - 1) le_rfl)).reverse →
      saved = (match saveV with
        | none => []
        | some vf => ((List.finRange (2 * pair)).map fun ci =>
            labelNode v (wctChainLabel j pos child ⟨ci.val, by simp [WCT_LC]; omega⟩
              (WCT_WC - 1 - vf ci.val) (Nat.sub_le _ _))).reverse) →
      evalWithAnswerFn h (leafM.goPairs true skSeed j.val pos.val child.val saveV WCT_LC (WCT_WC - 1) pair rem ends saved) =
        ((parents (.wctLeaf j pos child)).map (labelNode v),
         saveV.elim [] (wctSavedChainsOfFn v j pos child)) := by
    intro rem
    induction rem with
    | zero =>
      intro pair hpr ends saved hends hsaved
      have hp2 : pair = 2 := by omega
      subst hp2
      simp only [leafM.goPairs, evalWithAnswerFn_pure, hends, hsaved, List.reverse_reverse]
      refine Prod.ext ?_ ?_
      · simp only [parents, List.map_map]; rfl
      · cases saveV with
        | none => rfl
        | some vf => rfl
    | succ rem ih =>
      intro pair hpr ends saved hends hsaved
      unfold leafM.goPairs
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have hpLt : pair < 2 := by omega
      have hlo := hag.prfWctLo j pos child ⟨pair, hpLt⟩
      have hhi := hag.prfWctHi j pos child ⟨pair, hpLt⟩
      have hci1 : 2 * pair + 1 < WCT_LC := by simp [WCT_LC]; omega
      rw [hlo, hhi]
      simp only [hci1, ↓reduceIte, evalWithAnswerFn_bind]
      have hc0 := eval_chainWithSave_wct_honest hag j pos child ⟨2 * pair, by simp [WCT_LC]; omega⟩ saveV hsv
      have hc1 := eval_chainWithSave_wct_honest hag j pos child ⟨2 * pair + 1, hci1⟩ saveV hsv
      rw [hc0, hc1]
      dsimp only
      apply ih (pair + 1) (by omega)
      · rw [hends]
        have hStep : (List.finRange (2 * (pair + 1))).map
            (fun ci => labelNode v (wctChainLabel j pos child ⟨ci.val, by simp [WCT_LC]; omega⟩ (WCT_WC - 1) le_rfl)) =
            (List.finRange (2 * pair)).map
              (fun ci => labelNode v (wctChainLabel j pos child ⟨ci.val, by simp [WCT_LC]; omega⟩ (WCT_WC - 1) le_rfl)) ++
            [labelNode v (wctChainLabel j pos child ⟨2 * pair, by simp [WCT_LC]; omega⟩ (WCT_WC - 1) le_rfl),
             labelNode v (wctChainLabel j pos child ⟨2 * pair + 1, hci1⟩ (WCT_WC - 1) le_rfl)] := by
          have hA := map_finRange_congr (by omega : 2 * (pair + 1) = (2 * pair + 1) + 1)
            (fun ci : Fin (2 * (pair + 1)) => labelNode v (wctChainLabel j pos child ⟨ci.val, by simp [WCT_LC]; omega⟩ (WCT_WC - 1) le_rfl))
            (fun ci : Fin ((2 * pair + 1) + 1) => labelNode v (wctChainLabel j pos child ⟨ci.val, by simp [WCT_LC]; omega⟩ (WCT_WC - 1) le_rfl))
            (fun _ _ => rfl)
          rw [hA, map_finRange_succ, map_finRange_succ, List.append_assoc]; rfl
        rw [hStep, List.reverse_append]; rfl
      · cases saveV with
        | none => simp only [hsaved]
        | some vf =>
          dsimp only at hsaved ⊢
          rw [hsaved]
          have hStep : (List.finRange (2 * (pair + 1))).map
              (fun ci => labelNode v (wctChainLabel j pos child ⟨ci.val, by simp [WCT_LC]; omega⟩ (WCT_WC - 1 - vf ci.val) (Nat.sub_le _ _))) =
              (List.finRange (2 * pair)).map
                (fun ci => labelNode v (wctChainLabel j pos child ⟨ci.val, by simp [WCT_LC]; omega⟩ (WCT_WC - 1 - vf ci.val) (Nat.sub_le _ _))) ++
              [labelNode v (wctChainLabel j pos child ⟨2 * pair, by simp [WCT_LC]; omega⟩ (WCT_WC - 1 - vf (2 * pair)) (Nat.sub_le _ _)),
               labelNode v (wctChainLabel j pos child ⟨2 * pair + 1, hci1⟩ (WCT_WC - 1 - vf (2 * pair + 1)) (Nat.sub_le _ _))] := by
            have hA := map_finRange_congr (by omega : 2 * (pair + 1) = (2 * pair + 1) + 1)
              (fun ci : Fin (2 * (pair + 1)) => labelNode v (wctChainLabel j pos child ⟨ci.val, by simp [WCT_LC]; omega⟩ (WCT_WC - 1 - vf ci.val) (Nat.sub_le _ _)))
              (fun ci : Fin ((2 * pair + 1) + 1) => labelNode v (wctChainLabel j pos child ⟨ci.val, by simp [WCT_LC]; omega⟩ (WCT_WC - 1 - vf ci.val) (Nat.sub_le _ _)))
              (fun _ _ => rfl)
            rw [hA, map_finRange_succ, map_finRange_succ, List.append_assoc]; rfl
          rw [hStep, List.reverse_append]; rfl
  unfold leafM
  dsimp only
  simp only [leafL, leafMaxStep, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
    evalWithAnswerFn_pure]
  have hnum : (WCT_LC + 1) / 2 = 2 := by decide
  rw [hnum]
  have hgo0 := hgo 2 0 (by decide) [] [] (by simp) (by cases saveV <;> simp)
  generalize hgoEq : evalWithAnswerFn h (leafM.goPairs true skSeed j.val pos.val child.val saveV WCT_LC (WCT_WC - 1) 0 2 [] []) = goRes
  rw [hgoEq] at hgo0
  rcases goRes with ⟨ends, saved⟩
  injection hgo0 with hends hsaved
  dsimp only
  rw [hends, hsaved]
  have hleaf : ansNode (h (wireWctLeaf j.val pos.val child.val ((parents (.wctLeaf j pos child)).map (labelNode v)))) =
      v.nv (.wctLeaf j pos child) := hag.site (.wctLeaf j pos child)
  rw [hleaf]

theorem eval_leafM_ht_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (saveV : Option (Nat → Nat)) (hsv : validSaveV false l.val saveV) :
    evalWithAnswerFn h (leafM false skSeed l.val tree.val leaf.val saveV) =
      (v.nv (.htLeaf l tree leaf),
       saveV.elim [] (htSavedChainsOfFn v l tree leaf)) := by
  have hgo : ∀ (rem pair : Nat) (hpr : pair + rem = (htL l.val + 1) / 2) (ends saved : List Node),
      ends = ((List.finRange (min (htL l.val) (2 * pair))).map fun ci =>
        labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)).reverse →
      saved = (match saveV with
        | none => []
        | some vf => ((List.finRange (min (htL l.val) (2 * pair))).map fun ci =>
            labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))).reverse) →
      evalWithAnswerFn h (leafM.goPairs false skSeed l.val tree.val leaf.val saveV (htL l.val) (htW l.val - 1) pair rem ends saved) =
        ((parents (.htLeaf l tree leaf)).map (labelNode v),
         saveV.elim [] (htSavedChainsOfFn v l tree leaf)) := by
    intro rem
    induction rem with
    | zero =>
      intro pair hpr ends saved hends hsaved
      have hp : pair = (htL l.val + 1) / 2 := by omega
      subst hp
      have hmin : min (htL l.val) (2 * ((htL l.val + 1) / 2)) = htL l.val := by omega
      simp only [leafM.goPairs, evalWithAnswerFn_pure, hends, hsaved, List.reverse_reverse]
      refine Prod.ext ?_ ?_
      · simp only [parents, List.map_map]
        exact map_finRange_congr hmin _ _ (fun i hi => rfl)
      · cases saveV with
        | none => rfl
        | some vf =>
          dsimp only [htSavedChainsOfFn]
          rw [List.reverse_reverse]
          exact map_finRange_congr hmin _ _ (fun i hi => rfl)
    | succ rem ih =>
      intro pair hpr ends saved hends hsaved
      unfold leafM.goPairs
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have hpLt : pair < (htL l.val + 1) / 2 := by omega
      have hlo := hag.prfHtLo l tree leaf ⟨pair, hpLt⟩
      rw [hlo]
      have h2p : 2 * pair < htL l.val := by omega
      have hc0 := eval_chainWithSave_ht_honest hag l tree leaf ⟨2 * pair, h2p⟩ saveV hsv
      rw [hc0]
      dsimp only
      by_cases hci1 : 2 * pair + 1 < htL l.val
      · rw [if_pos hci1]
        simp only [evalWithAnswerFn_bind]
        have hhi := hag.prfHtHi l tree leaf ⟨pair, hpLt⟩ hci1
        rw [hhi]
        have hc1 := eval_chainWithSave_ht_honest hag l tree leaf ⟨2 * pair + 1, hci1⟩ saveV hsv
        rw [hc1]
        dsimp only
        apply ih (pair + 1) (by omega)
        · rw [hends]
          have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
              (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) =
              (List.finRange (min (htL l.val) (2 * pair))).map
                (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) ++
              [labelNode v (htChainLabel l tree leaf ⟨2 * pair, h2p⟩ (htW l.val - 1) le_rfl),
               labelNode v (htChainLabel l tree leaf ⟨2 * pair + 1, hci1⟩ (htW l.val - 1) le_rfl)] := by
            have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = (2 * pair + 1) + 1)
              (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun ci : Fin ((2 * pair + 1) + 1) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun _ _ => rfl)
            have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
              (fun ci : Fin (min (htL l.val) (2 * pair)) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun ci : Fin (2 * pair) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun _ _ => rfl)
            rw [hA, hB, map_finRange_succ, map_finRange_succ, List.append_assoc]; rfl
          rw [hStep, List.reverse_append]; rfl
        · cases saveV with
          | none => simp only [hsaved]
          | some vf =>
            dsimp only at hsaved ⊢
            rw [hsaved]
            have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
                (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) =
                (List.finRange (min (htL l.val) (2 * pair))).map
                  (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) ++
                [labelNode v (htChainLabel l tree leaf ⟨2 * pair, h2p⟩ (htW l.val - 1 - vf (2 * pair)) (Nat.sub_le _ _)),
                 labelNode v (htChainLabel l tree leaf ⟨2 * pair + 1, hci1⟩ (htW l.val - 1 - vf (2 * pair + 1)) (Nat.sub_le _ _))] := by
              have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = (2 * pair + 1) + 1)
                (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin ((2 * pair + 1) + 1) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ => rfl)
              have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
                (fun ci : Fin (min (htL l.val) (2 * pair)) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin (2 * pair) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ => rfl)
              rw [hA, hB, map_finRange_succ, map_finRange_succ, List.append_assoc]; rfl
            rw [hStep, List.reverse_append]; rfl
      · rw [if_neg hci1]
        apply ih (pair + 1) (by omega)
        · rw [hends]
          have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
              (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) =
              (List.finRange (min (htL l.val) (2 * pair))).map
                (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl)) ++
              [labelNode v (htChainLabel l tree leaf ⟨2 * pair, h2p⟩ (htW l.val - 1) le_rfl)] := by
            have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = 2 * pair + 1)
              (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun ci : Fin (2 * pair + 1) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun _ _ => rfl)
            have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
              (fun ci : Fin (min (htL l.val) (2 * pair)) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun ci : Fin (2 * pair) =>
                labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1) le_rfl))
              (fun _ _ => rfl)
            rw [hA, hB, map_finRange_succ]
          rw [hStep, List.reverse_append]; rfl
        · cases saveV with
          | none => simp only [hsaved]
          | some vf =>
            dsimp only at hsaved ⊢
            rw [hsaved]
            have hStep : (List.finRange (min (htL l.val) (2 * (pair + 1)))).map
                (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) =
                (List.finRange (min (htL l.val) (2 * pair))).map
                  (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _))) ++
                [labelNode v (htChainLabel l tree leaf ⟨2 * pair, h2p⟩ (htW l.val - 1 - vf (2 * pair)) (Nat.sub_le _ _))] := by
              have hA := map_finRange_congr (by omega : min (htL l.val) (2 * (pair + 1)) = 2 * pair + 1)
                (fun ci : Fin (min (htL l.val) (2 * (pair + 1))) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin (2 * pair + 1) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ => rfl)
              have hB := map_finRange_congr (by omega : min (htL l.val) (2 * pair) = 2 * pair)
                (fun ci : Fin (min (htL l.val) (2 * pair)) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin (2 * pair) =>
                  labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (htW l.val - 1 - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ => rfl)
              rw [hA, hB, map_finRange_succ]
            rw [hStep, List.reverse_append]; rfl
  unfold leafM
  dsimp only
  simp only [leafL, leafMaxStep, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind,
    evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  have hgo0 := hgo ((htL l.val + 1) / 2) 0 (by omega) [] [] (by simp) (by cases saveV <;> simp)
  generalize hgoEq : evalWithAnswerFn h (leafM.goPairs false skSeed l.val tree.val leaf.val saveV (htL l.val) (htW l.val - 1) 0 ((htL l.val + 1) / 2) [] []) = goRes
  rw [hgoEq] at hgo0
  rcases goRes with ⟨ends, saved⟩
  injection hgo0 with hends hsaved
  dsimp only
  rw [hends, hsaved]
  have hleaf : ansNode (h (wireWotsLeaf l.val tree.val leaf.val ((parents (.htLeaf l tree leaf)).map (labelNode v)))) =
      v.nv (.htLeaf l tree leaf) := hag.site (.htLeaf l tree leaf)
  rw [hleaf]

theorem eval_treehashM_wct_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (targetLeaf : Option Nat)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV true j.val saveV) :
    ∀ (height : Nat) (hh : height ≤ wctHeight j.val) (base : Nat) (hb : base < 2 ^ (wctHeight j.val - height)),
      let res := evalWithAnswerFn h (treehashM true skSeed j.val pos.val targetLeaf saveV height base)
      res.1 = v.nv (wctTreeLabel j pos height base hh hb) ∧
      (∀ (child : Fin (2 ^ wctHeight j.val)) (vf : Nat → Nat),
        targetLeaf = some child.val → saveV = some vf → child.val / 2 ^ height = base →
        res.2.1 = wctAuthPath v j pos child height hh ∧
        res.2.2 = wctSavedChainsOfFn v j pos child vf) := by
  intro height
  induction height with
  | zero =>
    intro hh base hb
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    let sv := match targetLeaf with | some tl => if tl = base then saveV else none | none => none
    have hsv' : validSaveV true j.val sv := by
      cases targetLeaf with
      | none => trivial
      | some tl =>
        dsimp only [sv]
        by_cases heq : tl = base
        · rw [if_pos heq]; exact hsv
        · rw [if_neg heq]; trivial
    have hbaseLt : base < 2 ^ wctHeight j.val := by simpa using hb
    have hlf := eval_leafM_wct_honest hag j pos ⟨base, hbaseLt⟩ sv hsv'
    change evalWithAnswerFn h (leafM true skSeed j.val pos.val base sv) = _ at hlf
    generalize hth : evalWithAnswerFn h (leafM true skSeed j.val pos.val base sv) = lr
    rw [hth] at hlf
    rcases lr with ⟨nd, svOut⟩
    injection hlf with hnd hsvd
    refine ⟨hnd, fun child vf htl hvf hdiv => ?_⟩
    subst htl hvf
    simp only [pow_zero, Nat.div_one] at hdiv
    have hce : child = ⟨base, hbaseLt⟩ := Fin.ext hdiv
    subst hce
    have hEqSv : sv = some vf := by simp [sv]
    rw [hEqSv] at hsvd
    exact ⟨by simp [wctAuthPath], hsvd⟩
  | succ height ih =>
    intro hh base hb
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hbL : 2 * base < 2 ^ (wctHeight j.val - height) :=
      Nat.lt_of_succ_lt (two_mul_add_one_lt_pow hb (by omega))
    have hbR : 2 * base + 1 < 2 ^ (wctHeight j.val - height) :=
      two_mul_add_one_lt_pow hb (by omega)
    have ihL := ih (by omega) (2 * base) hbL
    have ihR := ih (by omega) (2 * base + 1) hbR
    generalize hthL : evalWithAnswerFn h (treehashM true skSeed j.val pos.val targetLeaf saveV height (2 * base)) = resL
    generalize hthR : evalWithAnswerFn h (treehashM true skSeed j.val pos.val targetLeaf saveV height (2 * base + 1)) = resR
    rw [hthL] at ihL
    rw [hthR] at ihR
    rcases resL with ⟨left, authL, svL⟩
    rcases resR with ⟨right, authR, svR⟩
    dsimp only at ihL ihR ⊢
    have hroot : ansNode (h (wireH true j.val pos.val base (height + 1) left right)) =
        v.nv (wctTreeLabel j pos (height + 1) base hh hb) := by
      rw [ihL.1, ihR.1]
      have hq := canonicalQuery_wctH v j pos ⟨height, by omega⟩
        ⟨base, by rwa [show wctHeight j.val - 1 - height = wctHeight j.val - (height + 1) by omega]⟩
      dsimp only [wctTreeLabel] at hq ⊢
      rw [← hq, hag.site]
    have hfst : (evalWithAnswerFn h (match targetLeaf with
        | none => pure (ansNode (h (wireH true j.val pos.val base (height + 1) left right)), [], [])
        | some tl =>
          if tl / 2 ^ height = 2 * base then
            pure (ansNode (h (wireH true j.val pos.val base (height + 1) left right)), authL ++ [right], svL)
          else if tl / 2 ^ height = 2 * base + 1 then
            pure (ansNode (h (wireH true j.val pos.val base (height + 1) left right)), authR ++ [left], svR)
          else pure (ansNode (h (wireH true j.val pos.val base (height + 1) left right)), [], []))).1 =
        ansNode (h (wireH true j.val pos.val base (height + 1) left right)) := by
      cases targetLeaf with
      | none => rfl
      | some tl => dsimp only; split_ifs <;> rfl
    refine ⟨hfst.trans hroot, fun child vf htl hvf hdiv => ?_⟩
    subst htl hvf
    dsimp only
    have hcases : child.val / 2 ^ height = 2 * base ∨ child.val / 2 ^ height = 2 * base + 1 := by
      have h2 : (child.val / 2 ^ height) / 2 = base := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
      omega
    rcases hcases with hL | hR
    · simp only [hL, ↓reduceIte, evalWithAnswerFn_pure]
      obtain ⟨hauthL, hsvL⟩ := ihL.2 child vf rfl rfl hL
      refine ⟨?_, hsvL⟩
      rw [hauthL, ihR.1]
      unfold wctAuthPath
      rw [map_finRange_succ]
      congr 1
      simp only [hL, siblingIdx_two_mul]
    · have hne : ¬ (2 * base + 1 = 2 * base) := by omega
      simp only [hR, hne, ↓reduceIte, evalWithAnswerFn_pure]
      obtain ⟨hauthR, hsvR⟩ := ihR.2 child vf rfl rfl hR
      refine ⟨?_, hsvR⟩
      rw [hauthR, ihL.1]
      unfold wctAuthPath
      rw [map_finRange_succ]
      congr 1
      simp only [hR, siblingIdx_two_mul_add_one]

theorem eval_treehashM_ht_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (targetLeaf : Option Nat)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV false l.val saveV) :
    ∀ (height : Nat) (hh : height ≤ htHeight l.val) (base : Nat) (hb : base < 2 ^ (htHeight l.val - height)),
      let res := evalWithAnswerFn h (treehashM false skSeed l.val tree.val targetLeaf saveV height base)
      res.1 = v.nv (htTreeLabel l tree height base hh hb) ∧
      (∀ (leaf : Fin (2 ^ htHeight l.val)) (vf : Nat → Nat),
        targetLeaf = some leaf.val → saveV = some vf → leaf.val / 2 ^ height = base →
        res.2.1 = htAuthPath v l tree leaf height hh ∧
        res.2.2 = htSavedChainsOfFn v l tree leaf vf) := by
  intro height
  induction height with
  | zero =>
    intro hh base hb
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    let sv := match targetLeaf with | some tl => if tl = base then saveV else none | none => none
    have hsv' : validSaveV false l.val sv := by
      cases targetLeaf with
      | none => trivial
      | some tl =>
        dsimp only [sv]
        by_cases heq : tl = base
        · rw [if_pos heq]; exact hsv
        · rw [if_neg heq]; trivial
    have hbaseLt : base < 2 ^ htHeight l.val := by simpa using hb
    have hlf := eval_leafM_ht_honest hag l tree ⟨base, hbaseLt⟩ sv hsv'
    change evalWithAnswerFn h (leafM false skSeed l.val tree.val base sv) = _ at hlf
    generalize hth : evalWithAnswerFn h (leafM false skSeed l.val tree.val base sv) = lr
    rw [hth] at hlf
    rcases lr with ⟨nd, svOut⟩
    injection hlf with hnd hsvd
    refine ⟨hnd, fun leaf vf htl hvf hdiv => ?_⟩
    subst htl hvf
    simp only [pow_zero, Nat.div_one] at hdiv
    have hle : leaf = ⟨base, hbaseLt⟩ := Fin.ext hdiv
    subst hle
    have hEqSv : sv = some vf := by simp [sv]
    rw [hEqSv] at hsvd
    exact ⟨by simp [htAuthPath], hsvd⟩
  | succ height ih =>
    intro hh base hb
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hbL : 2 * base < 2 ^ (htHeight l.val - height) :=
      Nat.lt_of_succ_lt (two_mul_add_one_lt_pow hb (by omega))
    have hbR : 2 * base + 1 < 2 ^ (htHeight l.val - height) :=
      two_mul_add_one_lt_pow hb (by omega)
    have ihL := ih (by omega) (2 * base) hbL
    have ihR := ih (by omega) (2 * base + 1) hbR
    generalize hthL : evalWithAnswerFn h (treehashM false skSeed l.val tree.val targetLeaf saveV height (2 * base)) = resL
    generalize hthR : evalWithAnswerFn h (treehashM false skSeed l.val tree.val targetLeaf saveV height (2 * base + 1)) = resR
    rw [hthL] at ihL
    rw [hthR] at ihR
    rcases resL with ⟨left, authL, svL⟩
    rcases resR with ⟨right, authR, svR⟩
    dsimp only at ihL ihR ⊢
    have hroot : ansNode (h (wireH false l.val tree.val base (height + 1) left right)) =
        v.nv (htTreeLabel l tree (height + 1) base hh hb) := by
      rw [ihL.1, ihR.1]
      have hq := canonicalQuery_htH v l tree ⟨height, by omega⟩
        ⟨base, by rwa [show htHeight l.val - 1 - height = htHeight l.val - (height + 1) by omega]⟩
      dsimp only [htTreeLabel] at hq ⊢
      rw [← hq, hag.site]
    have hfst : (evalWithAnswerFn h (match targetLeaf with
        | none => pure (ansNode (h (wireH false l.val tree.val base (height + 1) left right)), [], [])
        | some tl =>
          if tl / 2 ^ height = 2 * base then
            pure (ansNode (h (wireH false l.val tree.val base (height + 1) left right)), authL ++ [right], svL)
          else if tl / 2 ^ height = 2 * base + 1 then
            pure (ansNode (h (wireH false l.val tree.val base (height + 1) left right)), authR ++ [left], svR)
          else pure (ansNode (h (wireH false l.val tree.val base (height + 1) left right)), [], []))).1 =
        ansNode (h (wireH false l.val tree.val base (height + 1) left right)) := by
      cases targetLeaf with
      | none => rfl
      | some tl => dsimp only; split_ifs <;> rfl
    refine ⟨hfst.trans hroot, fun leaf vf htl hvf hdiv => ?_⟩
    subst htl hvf
    dsimp only
    have hcases : leaf.val / 2 ^ height = 2 * base ∨ leaf.val / 2 ^ height = 2 * base + 1 := by
      have h2 : (leaf.val / 2 ^ height) / 2 = base := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hdiv
      omega
    rcases hcases with hL | hR
    · simp only [hL, ↓reduceIte, evalWithAnswerFn_pure]
      obtain ⟨hauthL, hsvL⟩ := ihL.2 leaf vf rfl rfl hL
      refine ⟨?_, hsvL⟩
      rw [hauthL, ihR.1]
      unfold htAuthPath
      rw [map_finRange_succ]
      congr 1
      simp only [hL, siblingIdx_two_mul]
    · have hne : ¬ (2 * base + 1 = 2 * base) := by omega
      simp only [hR, hne, ↓reduceIte, evalWithAnswerFn_pure]
      obtain ⟨hauthR, hsvR⟩ := ihR.2 leaf vf rfl rfl hR
      refine ⟨?_, hsvR⟩
      rw [hauthR, ihL.1]
      unfold htAuthPath
      rw [map_finRange_succ]
      congr 1
      simp only [hR, siblingIdx_two_mul_add_one]

theorem eval_keygenIdeal_honest {h : Hash} {sk : SecretKey} {v : CircuitVals}
    (hag : AgreesOnCircuit h (skSeedOf sk) v) :
    evalWithAnswerFn h (keygenIdeal sk) = some (nodeLo (v.nv topRootSite)) := by
  unfold keygenIdeal
  rw [evalWithAnswerFn_bind]
  have hth := (eval_treehashM_ht_honest hag ⟨4, by decide⟩ ⟨0, by decide⟩ none none trivial (htHeight 4) le_rfl 0 (by decide)).1
  generalize hres : evalWithAnswerFn h (treehashM false (skSeedOf sk) 4 0 none none (htHeight 4) 0) = res
  rw [hres] at hth
  rcases res with ⟨root, a, s⟩
  dsimp only at hth ⊢
  simp only [evalWithAnswerFn_pure, hth, htTreeLabel_topRootSite]

theorem eval_signWctLoop_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ 43)) (coords : WctCoords) :
    evalWithAnswerFn h (signWctLoop skSeed pos.val coords WCT_K [] []) =
      (canonicalWctRoots v pos, canonicalWctNodes v pos coords) := by
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ WCT_K) (roots accNodes : List Node),
      evalWithAnswerFn h (signWctLoop skSeed pos.val coords rem roots accNodes) =
        (roots.reverse ++ (List.finRange rem).map (fun i =>
            let j : Fin 5 := ⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩
            v.nv (.wctH j pos ⟨wctHeight j.val - 1, by have := wctHeight_pos j.val; omega⟩ ⟨0, by simp⟩)),
         accNodes ++ (List.finRange rem).flatMap (fun i =>
            let j : Fin 5 := ⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩
            canonicalWctTreeNodes v j pos (coords j))) := by
    intro rem
    induction rem with
    | zero =>
      intro _ roots accNodes
      simp [signWctLoop]
    | succ rem ih =>
      intro hrem roots accNodes
      unfold signWctLoop
      rw [evalWithAnswerFn_bind]
      set j : Fin 5 := ⟨WCT_K - (rem + 1), by unfold WCT_K at *; omega⟩
      set child : Fin (2 ^ wctHeight j.val) := (coords j).1
      set rank := (coords j).2
      set vf : Nat → Nat := fun ci => if hi : ci < WCT_LC then (wctUnrank rank ⟨ci, hi⟩).val else 0
      have hsv : validSaveV true j.val (some vf) := by
        intro ci hci
        simp only [leafL, leafMaxStep, ↓reduceIte] at hci ⊢
        simp only [vf, hci, ↓reduceDIte]
        have := (wctUnrank rank ⟨ci, hci⟩).isLt
        unfold WCT_WC
        omega
      have hdiv : child.val / 2 ^ wctHeight j.val = 0 := Nat.div_eq_of_lt child.isLt
      have hth := eval_treehashM_wct_honest hag j pos (some child.val) (some vf) hsv (wctHeight j.val) le_rfl 0 (by simp)
      generalize hthEq : evalWithAnswerFn h (treehashM true skSeed j.val pos.val (some child.val) (some vf) (wctHeight j.val) 0) = th
      rw [hthEq] at hth
      rcases th with ⟨rootJ, authJ, chainsJ⟩
      dsimp only at hth
      obtain ⟨hauthJ, hchainsJ⟩ := hth.2 child vf rfl rfl hdiv
      have hrootJ : rootJ = v.nv (.wctH j pos ⟨wctHeight j.val - 1, by have := wctHeight_pos j.val; omega⟩ ⟨0, by simp⟩) := by
        have htop : ∀ j' : Fin 5,
            wctTreeLabel j' pos (wctHeight j'.val) 0 le_rfl (by simp) =
            .wctH j' pos ⟨wctHeight j'.val - 1, by have := wctHeight_pos j'.val; omega⟩ ⟨0, by simp⟩ :=
          fun j' => by fin_cases j' <;> rfl
        rw [hth.1, htop j]
      have hchEq : chainsJ = wctSavedChains v j pos child rank := by
        rw [hchainsJ]
        unfold wctSavedChainsOfFn wctSavedChains
        apply List.map_congr_left
        intro ci _
        rcases ci with ⟨c, hc⟩
        change c < 4 at hc
        interval_cases c <;> rfl
      have hih := ih (by omega) (rootJ :: roots) (accNodes ++ chainsJ ++ authJ)
      rw [hih]
      refine Prod.ext ?_ ?_
      · rw [List.reverse_cons, List.append_assoc, List.singleton_append, map_finRange_succ_cons]
        apply congrArg (roots.reverse ++ ·)
        rw [hrootJ]
        apply congrArg₂ List.cons
        · have hj0 : j = ⟨WCT_K - (rem + 1) + 0, by unfold WCT_K at *; omega⟩ := by
            apply Fin.ext; dsimp only [j]; omega
          have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
              v.nv (.wctH j1 pos ⟨wctHeight j1.val - 1, by have := wctHeight_pos j1.val; omega⟩ ⟨0, by simp⟩) =
              v.nv (.wctH j2 pos ⟨wctHeight j2.val - 1, by have := wctHeight_pos j2.val; omega⟩ ⟨0, by simp⟩) := by
            rintro j1 _ rfl; rfl
          exact hfn j _ hj0
        · apply List.map_congr_left; intro i _
          have heq : (⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩ : Fin 5) =
              ⟨WCT_K - (rem + 1) + (i.val + 1), by unfold WCT_K at *; omega⟩ := by
            apply Fin.ext; dsimp only; unfold WCT_K at *; omega
          have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
              v.nv (.wctH j1 pos ⟨wctHeight j1.val - 1, by have := wctHeight_pos j1.val; omega⟩ ⟨0, by simp⟩) =
              v.nv (.wctH j2 pos ⟨wctHeight j2.val - 1, by have := wctHeight_pos j2.val; omega⟩ ⟨0, by simp⟩) := by
            rintro j1 _ rfl; rfl
          exact hfn _ _ heq
      · rw [List.append_assoc accNodes chainsJ authJ, List.append_assoc accNodes (chainsJ ++ authJ),
            flatMap_finRange_succ_cons]
        apply congrArg (accNodes ++ ·)
        rw [hchEq, hauthJ]
        apply congrArg₂ List.append
        · have hj0 : j = ⟨WCT_K - (rem + 1) + 0, by unfold WCT_K at *; omega⟩ := by
            apply Fin.ext; dsimp only [j]; omega
          change canonicalWctTreeNodes v j pos (coords j) = _
          rw [hj0]
        · apply List.flatMap_congr; intro i _
          have heq : (⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩ : Fin 5) =
              ⟨WCT_K - (rem + 1) + (i.val + 1), by unfold WCT_K at *; omega⟩ := by
            apply Fin.ext; dsimp only; unfold WCT_K at *; omega
          rw [heq]
  have h5 := hloop WCT_K le_rfl [] []
  rw [h5]
  refine Prod.ext ?_ ?_
  · unfold canonicalWctRoots
    simp only [List.reverse_nil, List.nil_append]
    apply map_finRange_congr (by decide : WCT_K = 5)
    intro i hi
    have hidx : (⟨WCT_K - WCT_K + i, by unfold WCT_K at hi ⊢; omega⟩ : Fin 5) = ⟨i, by unfold WCT_K at hi; omega⟩ := by
      apply Fin.ext; dsimp only; omega
    have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
        v.nv (.wctH j1 pos ⟨wctHeight j1.val - 1, by have := wctHeight_pos j1.val; omega⟩ ⟨0, by simp⟩) =
        v.nv (.wctH j2 pos ⟨wctHeight j2.val - 1, by have := wctHeight_pos j2.val; omega⟩ ⟨0, by simp⟩) := by
      rintro j1 _ rfl; rfl
    exact hfn _ _ hidx
  · unfold canonicalWctNodes
    simp only [List.nil_append]
    rw [show List.finRange WCT_K = List.finRange 5 from rfl]
    apply List.flatMap_congr; intro i _
    have hidx : (⟨WCT_K - WCT_K + i.val, by unfold WCT_K; omega⟩ : Fin 5) = i := by
      apply Fin.ext; dsimp only; omega
    rw [hidx]

theorem eval_signHtLoop_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ 43)) (accNodes allNodes : List Node) (ctrsHt : List (BitVec 24))
    (hsg : evalWithAnswerFn h (signHtLoop skSeed D_LAYERS pos.val (v.nv (.forestRoot pos)) accNodes []) =
      some (allNodes, ctrsHt)) :
    ∃ (ctrs : Fin 5 → Nat) (cws : Fin 5 → WotsDigits),
      (∀ l : Fin 5,
        let w := wotsLeafOfPos l pos
        evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
          (decodeWots l.val) M_WOTS 0) = some (ctrs l, cws l)) ∧
      allNodes = accNodes ++ (List.finRange 5).flatMap (fun l =>
        let w := wotsLeafOfPos l pos
        canonicalHtLayerNodes v l w.tree w.leaf (cws l)) ∧
      ctrsHt = (List.finRange 5).map (fun l => BitVec.ofNat 24 (ctrs l)) := by
  let searchAt : Fin 5 → Nat → WotsDigits → Prop := fun l ctr cw =>
    let w := wotsLeafOfPos l pos
    evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
      (decodeWots l.val) M_WOTS 0) = some (ctr, cw)
  let curMsg : (rem : Nat) → rem ≤ 5 → Node := fun rem hrem =>
    if h5 : rem = 5 then v.nv (.forestRoot pos)
    else
      let prevL : Fin 5 := ⟨4 - rem, by omega⟩
      v.nv (htTreeLabel prevL ⟨htTree prevL.val pos.val, htTree_lt prevL.val prevL.isLt pos.isLt⟩
        (htHeight prevL.val) 0 le_rfl (by simp))
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ 5) (accN : List Node) (accC : List (BitVec 24))
      (resN : List Node) (resC : List (BitVec 24)),
      evalWithAnswerFn h (signHtLoop skSeed rem (pos.val / 2 ^ htBitOffset (5 - rem)) (curMsg rem hrem) accN accC) =
        some (resN, resC) →
      ∃ (ctrs : Fin rem → Nat) (cws : Fin rem → WotsDigits),
        (∀ i : Fin rem, searchAt ⟨5 - rem + i.val, by omega⟩ (ctrs i) (cws i)) ∧
        resN = accN ++ (List.finRange rem).flatMap (fun i =>
          let l : Fin 5 := ⟨5 - rem + i.val, by omega⟩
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
      set l : Fin 5 := ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩
      have hl_eq : l.val = 5 - (rem + 1) := rfl
      set w := wotsLeafOfPos l pos
      have htree_eq : (pos.val / 2 ^ htBitOffset (5 - (rem + 1))) / 2 ^ htHeight l.val = w.tree.val := by
        rw [← hl_eq, ht_remPos_div]; rfl
      have hleaf_eq : (pos.val / 2 ^ htBitOffset (5 - (rem + 1))) % 2 ^ htHeight l.val = w.leaf.val := by
        rw [← hl_eq, ht_remPos_mod]; rfl
      have hcur_eq : curMsg (rem + 1) hrem = v.nv (honestMsgSite w) := by
        by_cases hrem4 : rem = 4
        · subst hrem4
          have hl0 : l = ⟨0, by decide⟩ := Fin.ext (by dsimp only [l, D_LAYERS])
          simp only [curMsg, ↓reduceDIte, w, hl0, honestMsgSite_wotsLeafOfPos_zero]
        · have hlpos : l.val = (4 - (rem + 1)) + 1 := by
            simp only [hl_eq]; omega
          have hl_mk : l = ⟨(4 - (rem + 1)) + 1, by omega⟩ := Fin.ext hlpos
          have hne5 : rem + 1 ≠ 5 := by omega
          simp only [curMsg, hne5, ↓reduceDIte, w, hl_mk]
          rw [honestMsgSite_wotsLeafOfPos_succ (4 - (rem + 1)) (by omega) pos]
          rw [htTreeLabel_top]
      have hfnEq :
          (fun c => wireHWots l.val ((pos.val / 2 ^ htBitOffset (5 - (rem + 1))) / 2 ^ htHeight l.val)
            ((pos.val / 2 ^ htBitOffset (5 - (rem + 1))) % 2 ^ htHeight l.val) c (curMsg (rem + 1) hrem)) =
          (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w))) := by
        funext c; rw [htree_eq, hleaf_eq, hcur_eq]
      have hsearchEq := congrArg (fun f => searchLoop f (decodeWots l.val) M_WOTS 0) hfnEq
      rw [show D_LAYERS - (rem + 1) = l.val from rfl, hsearchEq] at heq
      cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
          (decodeWots l.val) M_WOTS 0) with
      | none => rw [hs] at heq; simp at heq
      | some pW =>
        rw [hs] at heq
        rcases pW with ⟨ctrL, vHt⟩
        dsimp only at heq
        rw [evalWithAnswerFn_bind] at heq
        obtain ⟨_, _, hdecW⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_WOTS 0 ctrL vHt hs
        have hsv : validSaveV false l.val (some (htVf vHt)) :=
          htVf_validSaveV ((decodeWots_some_iff l.val _ vHt).mp hdecW).2
        have hdiv : w.leaf.val / 2 ^ htHeight l.val = 0 := Nat.div_eq_of_lt w.leaf.isLt
        have hth := eval_treehashM_ht_honest hag l w.tree (some w.leaf.val) (some (htVf vHt)) hsv (htHeight l.val) le_rfl 0 (by simp)
        rw [htree_eq, hleaf_eq] at heq
        generalize hthEq : evalWithAnswerFn h (treehashM false skSeed l.val w.tree.val (some w.leaf.val) (some (htVf vHt)) (htHeight l.val) 0) = th at heq
        rw [hthEq] at hth
        rcases th with ⟨nextRoot, authL, chainsL⟩
        dsimp only at hth heq
        obtain ⟨hauthL, hchainsL⟩ := hth.2 w.leaf (htVf vHt) rfl rfl hdiv
        have hchEq : chainsL = htSavedChains v l w.tree w.leaf vHt := by
          rw [hchainsL]
          unfold htSavedChainsOfFn htSavedChains
          apply List.map_congr_left
          intro ci _
          have h21 : ci.val < 21 := lt_of_lt_of_le ci.isLt (htL_le_21 l.val)
          simp only [htVf, h21, ↓reduceDIte]
        have htreeNext : w.tree.val = pos.val / 2 ^ htBitOffset (5 - rem) := by
          by_cases hrem0 : rem = 0
          · subst hrem0
            have hl4 : l.val = 4 := by dsimp only [l, D_LAYERS]
            change htTree l.val pos.val = pos.val / 2 ^ htBitOffset 5
            rw [hl4, htTree_four_eq_zero pos.isLt]
            symm
            exact Nat.div_eq_of_lt (by simp [htBitOffset])
          · have hlt4 : l.val < 4 := by omega
            have hsucc : l.val + 1 = 5 - rem := by omega
            change htTree l.val pos.val = pos.val / 2 ^ htBitOffset (5 - rem)
            rw [← hsucc]
            exact ht_remPos_next l.val hlt4 pos.val
        have hrootNext : nextRoot = curMsg rem (by omega) := by
          rw [hth.1]
          have hne5 : rem ≠ 5 := by omega
          simp only [curMsg, hne5, ↓reduceDIte]
          have hlEq : l = ⟨4 - rem, by omega⟩ := Fin.ext (by dsimp only [l, D_LAYERS]; omega)
          have hfn : ∀ l1 l2 : Fin 5, l1 = l2 →
              v.nv (htTreeLabel l1 (wotsLeafOfPos l1 pos).tree (htHeight l1.val) 0 le_rfl (by simp)) =
              v.nv (htTreeLabel l2 (wotsLeafOfPos l2 pos).tree (htHeight l2.val) 0 le_rfl (by simp)) := by
            rintro l1 _ rfl; rfl
          exact hfn l ⟨4 - rem, by omega⟩ hlEq
        rw [htreeNext, hrootNext] at heq
        obtain ⟨ctrs', cws', hihS, hihN, hihC⟩ :=
          ih (by omega) (accN ++ chainsL ++ authL) (BitVec.ofNat 24 ctrL :: accC) resN resC heq
        refine ⟨fun i => if hi : i.val = 0 then ctrL else ctrs' ⟨i.val - 1, by omega⟩,
                fun i => if hi : i.val = 0 then vHt else cws' ⟨i.val - 1, by omega⟩,
                ?_, ?_, ?_⟩
        · intro i
          by_cases hi : i.val = 0
          · simp only [hi, ↓reduceDIte]
            have hle : (⟨5 - (rem + 1) + 0, by omega⟩ : Fin 5) = l :=
              Fin.ext (by dsimp only [l, D_LAYERS]; omega)
            rw [hle]; exact hs
          · simp only [hi, ↓reduceDIte]
            have hle : (⟨5 - (rem + 1) + i.val, by omega⟩ : Fin 5) =
                ⟨5 - rem + (i.val - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hle]; exact hihS ⟨i.val - 1, by omega⟩
        · rw [hihN, List.append_assoc accN chainsL authL, List.append_assoc accN (chainsL ++ authL),
              flatMap_finRange_succ_cons]
          apply congrArg (accN ++ ·)
          simp only [↓reduceDIte]
          have hl0 : (⟨5 - (rem + 1) + 0, by omega⟩ : Fin 5) = l :=
            Fin.ext (by dsimp only [l, D_LAYERS]; omega)
          rw [hl0, hchEq, hauthL]
          apply congrArg₂ List.append
          · rfl
          · apply List.flatMap_congr; intro i _
            have hne0 : ¬ (i.val + 1 = 0) := by omega
            have hle : (⟨5 - (rem + 1) + (i.val + 1), by omega⟩ : Fin 5) =
                ⟨5 - rem + i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
            have hfn : ∀ l1 l2 : Fin 5, l1 = l2 →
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
  have h5 := hloop 5 le_rfl accNodes [] allNodes ctrsHt (by
    simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one, curMsg, ↓reduceDIte]
    exact hsg)
  rcases h5 with ⟨ctrs, cws, hS, hN, hC⟩
  refine ⟨ctrs, cws, ?_, ?_, ?_⟩
  · intro l
    have hl0 : (⟨5 - 5 + l.val, by omega⟩ : Fin 5) = l := Fin.ext (by dsimp only; omega)
    have hSl := hS l
    rw [hl0] at hSl
    exact hSl
  · rw [hN]
    apply congrArg (accNodes ++ ·)
    apply List.flatMap_congr; intro l _
    have hl0 : (⟨5 - 5 + l.val, by omega⟩ : Fin 5) = l := Fin.ext (by dsimp only; omega)
    rw [hl0]
  · simp only [List.reverse_nil, List.nil_append] at hC
    exact hC

theorem eval_signIdeal_honest {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {sig : Bytes S_BYTES}
    (hag : AgreesOnCircuit h (skSeedOf sk) v)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    let r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
    ∃ (ctrFts : Nat) (gd : GoodDigest) (ctrs : Fin 5 → Nat) (cws : Fin 5 → WotsDigits),
      evalWithAnswerFn h (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) = some (ctrFts, gd) ∧
      (∀ l : Fin 5,
        let w := wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩
        evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
          (decodeWots l.val) M_WOTS 0) = some (ctrs l, cws l)) ∧
      sig = encodeSig {
        r := r
        nodes := canonicalSigNodes v gd cws
        ctrFts := BitVec.ofNat 28 ctrFts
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
    rcases pFts with ⟨ctrFts, posBv, coords⟩
    dsimp only at hsg
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
    let pos : Fin (2 ^ 43) := ⟨posBv.toNat, posBv.isLt⟩
    have hwct := eval_signWctLoop_honest hag pos coords
    rw [hwct] at hsg
    dsimp only at hsg
    have hfr : ansNode (h (wireForestRoot pos.val (canonicalWctRoots v pos))) = v.nv (.forestRoot pos) := by
      have hq : wireForestRoot pos.val (canonicalWctRoots v pos) = canonicalQuery v (.forestRoot pos) := by
        unfold canonicalQuery siteQuery parents canonicalWctRoots
        apply congrArg (wireForestRoot pos.val)
        simp only [List.map_map]; rfl
      rw [hq, hag.site]
    rw [hfr] at hsg
    cases hht : evalWithAnswerFn h (signHtLoop (skSeedOf sk) D_LAYERS pos.val (v.nv (.forestRoot pos))
        (canonicalWctNodes v pos coords) []) with
    | none => rw [hht] at hsg; simp at hsg
    | some htRes =>
      rw [hht] at hsg
      rcases htRes with ⟨allNodes, ctrsHt⟩
      simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsg
      obtain ⟨ctrs, cws, hS, hN, hC⟩ := eval_signHtLoop_honest hag pos _ allNodes ctrsHt hht
      refine ⟨ctrFts, (posBv, coords), ctrs, cws, hf, hS, ?_⟩
      rw [← hsg]
      apply congrArg encodeSig
      have hnodes : (fun k : Fin TOTAL_NODES => allNodes.getD k.val 0) =
          canonicalSigNodes v (posBv, coords) cws := by
        funext k; simp only [canonicalSigNodes, canonicalSigNodesList, hN, pos]
      have hctrs : (fun l : Fin D_LAYERS => ctrsHt.getD l.val 0) =
          fun l => BitVec.ofNat 24 (ctrs l) := by
        funext l
        rw [hC, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp only [List.length_map, List.length_finRange]; exact l.isLt),
            Option.getD_some, List.getElem_map, List.getElem_finRange]
        rfl
      change ({ r := r, nodes := fun k => allNodes.getD k.val 0, ctrFts := BitVec.ofNat 28 ctrFts,
                ctrsHt := fun l => ctrsHt.getD l.val 0 } : ParsedSig) =
             { r := r, nodes := canonicalSigNodes v (posBv, coords) cws, ctrFts := BitVec.ofNat 28 ctrFts,
                ctrsHt := fun l => BitVec.ofNat 24 (ctrs l) }
      rw [hnodes, hctrs]
      rfl

/-! ### 4. Deterministic Forgery Localization (`localize_forgery`) -/

/-- WCT single-tree covering: every chain coordinate `i ∈ 0..WCT_LC-1` of `target` is dominated by
    some previously signed `(child, rank)` pair at the same child leaf in tree `j`. -/
def wctCoordCovered (j : Fin 5) (seq : List (Fin (2 ^ wctHeight j.val) × Fin WCT_M))
    (target : Fin (2 ^ wctHeight j.val) × Fin WCT_M) : Prop :=
  ∀ i : Fin WCT_LC, ∃ x ∈ seq, x.1 = target.1 ∧ (wctUnrank target.2 i).val ≤ (wctUnrank x.2 i).val

/-- WCT forest covering: all 5 trees of `gd` are covered by previously signed digests at `gd.1`. -/
def wctDigestCovered (history : List GoodDigest) (gd : GoodDigest) : Prop :=
  ∀ j : Fin 5, wctCoordCovered j ((history.filter (fun h => h.1 = gd.1)).map (fun h => h.2 j)) (gd.2 j)

/-- Agreement between a node `nd` and planted site value `v.nv s` (128-bit at `topRootSite`, 129-bit elsewhere). -/
def matchesSite (v : CircuitVals) (s : Site) (nd : Node) : Prop :=
  if s = topRootSite then nodeLo nd = nodeLo (v.nv topRootSite) else nd = v.nv s

theorem matchesSite_of_eq {v : CircuitVals} {s : Site} {nd : Node} (heq : nd = v.nv s) :
    matchesSite v s nd := by
  unfold matchesSite
  split_ifs with h
  · rw [heq, h]
  · exact heq

/-- Soundness invariants on a fixed oracle `h` and planted circuit `v` sufficient for
    deterministic forgery localization and canonical signature reconstruction. -/
structure GoodVerificationRun (h : Hash) (v : CircuitVals) (disclosed : Label → Prop)
    (signedWots : WotsLeaf → Option (Nat × WotsDigits))
    (signedDigests : List GoodDigest) : Prop where
  circuitBind :
    ∀ q s xs, frame q = some (s, xs) →
      (if s = topRootSite then nodeLo (ansNode (h q)) = nodeLo (v.nv topRootSite)
       else ansNode (h q) = v.nv s) →
      xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, disclosed u
  wotsBind :
    ∀ (w : WotsLeaf) (ctr : Nat) (nd : Node) (ctr0 : Nat) (cw0 : WotsDigits),
      signedWots w = some (ctr0, cw0) →
      decodeWots w.l.val (h (wireHWots w.l.val w.tree.val w.leaf.val ctr nd)) = some cw0 →
      ctr % 2 ^ 24 = ctr0 % 2 ^ 24 ∧ nd = v.nv (honestMsgSite w)
  signedWotsValid :
    ∀ (w : WotsLeaf) (ctr0 : Nat) (cw0 : WotsDigits),
      signedWots w = some (ctr0, cw0) → wotsValid w.l.val cw0
  htDisclosed :
    ∀ (w : WotsLeaf) (ci : Fin (htL w.l.val)) (st : Nat) (hst : st ≤ htW w.l.val - 1),
      disclosed (htChainLabel w.l w.tree w.leaf ci st hst) →
      ∃ ctr0 cw0, signedWots w = some (ctr0, cw0) ∧
        htW w.l.val - 1 - (cw0 ⟨ci.val, lt_of_lt_of_le ci.isLt (htL_le_21 w.l.val)⟩).val ≤ st
  wctDisclosed :
    ∀ (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val)) (ci : Fin WCT_LC)
      (st : Nat) (hst : st ≤ WCT_WC - 1),
      disclosed (wctChainLabel j pos child ci st hst) →
      ∃ gd ∈ signedDigests, gd.1.toNat = pos.val ∧ (gd.2 j).1 = child ∧
        WCT_WC - 1 - (wctUnrank (gd.2 j).2 ci).val ≤ st

private theorem siteQuery_wctF (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val))
    (ci : Fin WCT_LC) (step : Fin (WCT_WC - 1)) (nd : Node) :
    siteQuery (.wctF j pos child ci step) [nd] =
      wireF true j.val pos.val child.val ci.val step.val nd := by
  simp only [siteQuery, List.getD_cons_zero]

private theorem siteQuery_htF (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) (step : Fin (htW l.val - 1)) (nd : Node) :
    siteQuery (.htF l tree leaf ci step) [nd] =
      wireF false l.val tree.val leaf.val ci.val step.val nd := by
  simp only [siteQuery, List.getD_cons_zero]

private theorem siteQuery_wctH (j : Fin 5) (pos : Fin (2 ^ 43))
    (h : Fin (wctHeight j.val)) (idx : Fin (2 ^ (wctHeight j.val - 1 - h.val))) (left right : Node) :
    siteQuery (.wctH j pos h idx) [left, right] =
      wireH true j.val pos.val idx.val (h.val + 1) left right := by
  simp only [siteQuery, List.getD_cons_zero, List.getD_cons_succ]

private theorem siteQuery_htH (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val))
    (h : Fin (htHeight l.val)) (idx : Fin (2 ^ (htHeight l.val - 1 - h.val))) (left right : Node) :
    siteQuery (.htH l tree h idx) [left, right] =
      wireH false l.val tree.val idx.val (h.val + 1) left right := by
  simp only [siteQuery, List.getD_cons_zero, List.getD_cons_succ]

theorem chainM_wct_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val)) (ci : Fin WCT_LC) :
    ∀ steps start (hst : start + steps ≤ WCT_WC - 1) (nd : Node),
      evalWithAnswerFn h (chainM true j.val pos.val child.val ci.val start steps nd) =
        labelNode v (wctChainLabel j pos child ci (start + steps) hst) →
      disclosed (wctChainLabel j pos child ci (start + steps) hst) →
      nd = labelNode v (wctChainLabel j pos child ci start (by omega)) ∧
      disclosed (wctChainLabel j pos child ci start (by omega)) := by
  intro steps
  induction steps with
  | zero =>
    intro start hst nd heq hdisc
    simp only [chainM, evalWithAnswerFn_pure, Nat.add_zero] at heq
    simp only [Nat.add_zero] at hdisc
    exact ⟨heq, hdisc⟩
  | succ steps ih =>
    intro start hst nd heq hdisc
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    have hstepEq : evalWithAnswerFn h (chainM true j.val pos.val child.val ci.val (start + 1) steps
        (ansNode (h (wireF true j.val pos.val child.val ci.val start nd)))) =
        labelNode v (wctChainLabel j pos child ci (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : disclosed (wctChainLabel j pos child ci (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let s : Site := .wctF j pos child ci ⟨start, by omega⟩
    have hfr : frame (wireF true j.val pos.val child.val ci.val start nd) = some (s, [nd]) := by
      rw [← siteQuery_wctF j pos child ci ⟨start, by omega⟩ nd]
      exact frame_siteQuery s [nd] rfl
    have hne : s ≠ topRootSite := by intro hc; dsimp only [s, topRootSite] at hc; cases hc
    have hmatch : (if s = topRootSite then nodeLo (ansNode (h (wireF true j.val pos.val child.val ci.val start nd))) =
        nodeLo (v.nv topRootSite) else ansNode (h (wireF true j.val pos.val child.val ci.val start nd)) = v.nv s) := by
      rw [if_neg hne]
      exact hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ s [nd] hfr hmatch
    simp only [s, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [s, parents])⟩

theorem chainM_ht_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val)) :
    ∀ steps start (hst : start + steps ≤ htW l.val - 1) (nd : Node),
      evalWithAnswerFn h (chainM false l.val tree.val leaf.val ci.val start steps nd) =
        labelNode v (htChainLabel l tree leaf ci (start + steps) hst) →
      disclosed (htChainLabel l tree leaf ci (start + steps) hst) →
      nd = labelNode v (htChainLabel l tree leaf ci start (by omega)) ∧
      disclosed (htChainLabel l tree leaf ci start (by omega)) := by
  intro steps
  induction steps with
  | zero =>
    intro start hst nd heq hdisc
    simp only [chainM, evalWithAnswerFn_pure, Nat.add_zero] at heq
    simp only [Nat.add_zero] at hdisc
    exact ⟨heq, hdisc⟩
  | succ steps ih =>
    intro start hst nd heq hdisc
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    have hstepEq : evalWithAnswerFn h (chainM false l.val tree.val leaf.val ci.val (start + 1) steps
        (ansNode (h (wireF false l.val tree.val leaf.val ci.val start nd)))) =
        labelNode v (htChainLabel l tree leaf ci (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : disclosed (htChainLabel l tree leaf ci (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let s : Site := .htF l tree leaf ci ⟨start, by omega⟩
    have hfr : frame (wireF false l.val tree.val leaf.val ci.val start nd) = some (s, [nd]) := by
      rw [← siteQuery_htF l tree leaf ci ⟨start, by omega⟩ nd]
      exact frame_siteQuery s [nd] rfl
    have hne : s ≠ topRootSite := by intro hc; dsimp only [s, topRootSite] at hc; cases hc
    have hmatch : (if s = topRootSite then nodeLo (ansNode (h (wireF false l.val tree.val leaf.val ci.val start nd))) =
        nodeLo (v.nv topRootSite) else ansNode (h (wireF false l.val tree.val leaf.val ci.val start nd)) = v.nv s) := by
      rw [if_neg hne]
      exact hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ s [nd] hfr hmatch
    simp only [s, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [s, parents])⟩

private theorem div_pow_lt {n h k : Nat} (hn : n < 2 ^ h) (hk : k ≤ h) :
    n / 2 ^ k < 2 ^ (h - k) := by
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, show k + (h - k) = h by omega]
  exact hn

private theorem map_finRange_cons_length {α β : Type} (x : α) (xs : List α)
    (f : Fin (x :: xs).length → β) :
    (List.finRange (x :: xs).length).map f =
      f ⟨0, Nat.zero_lt_succ _⟩ ::
        (List.finRange xs.length).map (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
  map_finRange_succ_cons (f := f)

private theorem eval_goChains_spec (h : Hash) (isWct : Bool) (layer tree leaf maxStep : Nat)
    (vf : Nat → Nat) :
    ∀ (cs : List Node) (ci : Nat) (acc : List Node),
      evalWithAnswerFn h (verifyTreeM.goChains isWct layer tree leaf vf maxStep ci cs acc) =
        acc.reverse ++ (List.finRange cs.length).map fun i =>
          evalWithAnswerFn h (chainM isWct layer tree leaf (ci + i.val)
            (maxStep - vf (ci + i.val)) (vf (ci + i.val)) cs[i.val]) := by
  intro cs
  induction cs with
  | nil => intro ci acc; simp [verifyTreeM.goChains]
  | cons nd rest ih =>
    intro ci acc
    simp only [verifyTreeM.goChains, evalWithAnswerFn_bind]
    rw [ih (ci + 1), List.reverse_cons, List.append_assoc, List.singleton_append,
        map_finRange_cons_length]
    apply congrArg (acc.reverse ++ ·)
    apply congrArg₂ List.cons
    · simp only [Nat.add_zero, List.getElem_cons_zero]
    · apply List.map_congr_left; intro i _
      simp only [show ci + 1 + i.val = ci + (i.val + 1) by omega, List.getElem_cons_succ]

theorem authClimbM_wct_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (j : Fin 5) (pos : Fin (2 ^ 43)) :
    ∀ (auth : List Node) (lvl nidx : Nat) (hl : lvl + auth.length ≤ wctHeight j.val)
      (hn : nidx < 2 ^ (wctHeight j.val - lvl)) (cur : Node),
      evalWithAnswerFn h (authClimbM true j.val pos.val lvl nidx cur auth) =
        v.nv (wctTreeLabel j pos (lvl + auth.length) (nidx / 2 ^ auth.length) hl
          (by have := div_pow_lt hn (by omega : auth.length ≤ wctHeight j.val - lvl)
              rwa [show wctHeight j.val - lvl - auth.length = wctHeight j.val - (lvl + auth.length) by omega] at this)) →
      cur = v.nv (wctTreeLabel j pos lvl nidx (by omega) hn) ∧
      auth = (List.finRange auth.length).map fun i =>
        v.nv (wctTreeLabel j pos (lvl + i.val) (siblingIdx (nidx / 2 ^ i.val)) (by omega)
          (by have := siblingIdx_div_pow_lt hn (by omega : i.val < wctHeight j.val - lvl)
              rwa [show wctHeight j.val - lvl - i.val = wctHeight j.val - (lvl + i.val) by omega] at this)) := by
  intro auth
  induction auth with
  | nil =>
    intro lvl nidx hl hn cur heq
    simp only [authClimbM, evalWithAnswerFn_pure, List.length_nil, Nat.add_zero, pow_zero,
      Nat.div_one] at heq
    exact ⟨heq, rfl⟩
  | cons sib rest ih =>
    intro lvl nidx hl hn cur heq
    have hl' : lvl + rest.length + 1 ≤ wctHeight j.val := by simp only [List.length_cons] at hl; omega
    simp only [authClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hn2 : nidx / 2 < 2 ^ (wctHeight j.val - (lvl + 1)) := by
      have := div_pow_lt hn (by omega : 1 ≤ wctHeight j.val - lvl)
      rw [show wctHeight j.val - (lvl + 1) = wctHeight j.val - lvl - 1 by omega]
      exact this
    set left := if nidx % 2 = 0 then cur else sib
    set right := if nidx % 2 = 0 then sib else cur
    have hpair : (if nidx % 2 = 0 then (cur, sib) else (sib, cur)) = (left, right) := by
      by_cases hmod : nidx % 2 = 0
      · simp [left, right, hmod]
      · simp [left, right, hmod]
    rw [hpair] at heq
    dsimp only at heq
    have hEqNext :
        evalWithAnswerFn h (authClimbM true j.val pos.val (lvl + 1) (nidx / 2)
          (ansNode (h (wireH true j.val pos.val (nidx / 2) (lvl + 1) left right))) rest) =
        v.nv (wctTreeLabel j pos (lvl + 1 + rest.length) ((nidx / 2) / 2 ^ rest.length) (by omega)
          (by have := div_pow_lt hn2 (by omega : rest.length ≤ wctHeight j.val - (lvl + 1))
              rwa [show wctHeight j.val - (lvl + 1) - rest.length = wctHeight j.val - (lvl + 1 + rest.length) by omega] at this)) := by
      have h1 : lvl + (sib :: rest).length = lvl + 1 + rest.length := by simp; omega
      have h2 : nidx / 2 ^ (sib :: rest).length = (nidx / 2) / 2 ^ rest.length := by
        rw [Nat.div_div_eq_div_mul, List.length_cons, pow_succ']
      have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ wctHeight j.val) (ha2 : a2 ≤ wctHeight j.val)
          (hb1 : b1 < 2 ^ (wctHeight j.val - a1)) (hb2 : b2 < 2 ^ (wctHeight j.val - a2)),
          a1 = a2 → b1 = b2 →
          wctTreeLabel j pos a1 b1 ha1 hb1 = wctTreeLabel j pos a2 b2 ha2 hb2 := by
        rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
      exact heq.trans (congrArg v.nv (hfn _ _ _ _ _ _ _ _ h1 h2))
    obtain ⟨hmid, hrest⟩ := ih (lvl + 1) (nidx / 2) (by omega) hn2 _ hEqNext
    let hFin : Fin (wctHeight j.val) := ⟨lvl, by omega⟩
    let idxFin : Fin (2 ^ (wctHeight j.val - 1 - hFin.val)) :=
      ⟨nidx / 2, by rw [show wctHeight j.val - 1 - hFin.val = wctHeight j.val - (lvl + 1) by dsimp only [hFin]; omega]; exact hn2⟩
    let s : Site := .wctH j pos hFin idxFin
    have hfr : frame (wireH true j.val pos.val (nidx / 2) (lvl + 1) left right) = some (s, [left, right]) := by
      have hsq : siteQuery s [left, right] = wireH true j.val pos.val (nidx / 2) (lvl + 1) left right :=
        siteQuery_wctH j pos hFin idxFin left right
      rw [← hsq]
      exact frame_siteQuery s [left, right] rfl
    have hne : s ≠ topRootSite := by intro hc; dsimp only [s, topRootSite] at hc; cases hc
    have hmatch : (if s = topRootSite then nodeLo (ansNode (h (wireH true j.val pos.val (nidx / 2) (lvl + 1) left right))) =
        nodeLo (v.nv topRootSite) else ansNode (h (wireH true j.val pos.val (nidx / 2) (lvl + 1) left right)) = v.nv s) := by
      rw [if_neg hne]; exact hmid
    obtain ⟨hxs, _⟩ := hrun.circuitBind _ s [left, right] hfr hmatch
    simp only [s, hFin, idxFin, parents, List.map_cons, List.map_nil, labelNode, List.cons.injEq, and_true] at hxs
    obtain ⟨hL, hR⟩ := hxs
    have hcur_sib : cur = v.nv (wctTreeLabel j pos lvl nidx (by omega) hn) ∧
        sib = v.nv (wctTreeLabel j pos lvl (siblingIdx nidx) (by omega)
          (siblingIdx_lt_pow (by omega) hn)) := by
      have hfn : ∀ (b1 b2 : Nat) (hb1 : b1 < 2 ^ (wctHeight j.val - lvl)) (hb2 : b2 < 2 ^ (wctHeight j.val - lvl)),
          b1 = b2 → wctTreeLabel j pos lvl b1 (by omega) hb1 = wctTreeLabel j pos lvl b2 (by omega) hb2 := by
        rintro b1 _ _ _ rfl; rfl
      by_cases hmod : nidx % 2 = 0
      · have h2m : 2 * (nidx / 2) = nidx := by omega
        have h2m1 : 2 * (nidx / 2) + 1 = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        exact ⟨hL.trans (congrArg v.nv (hfn _ _ _ _ h2m)), hR.trans (congrArg v.nv (hfn _ _ _ _ h2m1))⟩
      · have h2m : 2 * (nidx / 2) = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        have h2m1 : 2 * (nidx / 2) + 1 = nidx := by omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        exact ⟨hR.trans (congrArg v.nv (hfn _ _ _ _ h2m1)), hL.trans (congrArg v.nv (hfn _ _ _ _ h2m))⟩
    refine ⟨hcur_sib.1, ?_⟩
    rw [map_finRange_cons_length]
    apply congrArg₂ List.cons
    · simpa only [Nat.add_zero, pow_zero, Nat.div_one] using hcur_sib.2
    · refine hrest.trans ?_
      apply List.map_congr_left; intro i _
      have h1 : lvl + 1 + i.val = lvl + (i.val + 1) := by omega
      have h2 : siblingIdx ((nidx / 2) / 2 ^ i.val) = siblingIdx (nidx / 2 ^ (i.val + 1)) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ wctHeight j.val) (ha2 : a2 ≤ wctHeight j.val)
          (hb1 : b1 < 2 ^ (wctHeight j.val - a1)) (hb2 : b2 < 2 ^ (wctHeight j.val - a2)),
          a1 = a2 → b1 = b2 →
          wctTreeLabel j pos a1 b1 ha1 hb1 = wctTreeLabel j pos a2 b2 ha2 hb2 := by
        rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
      exact congrArg v.nv (hfn _ _ _ _ _ _ _ _ h1 h2)

theorem authClimbM_ht_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) :
    ∀ (auth : List Node) (lvl nidx : Nat) (hl : lvl + auth.length ≤ htHeight l.val)
      (hn : nidx < 2 ^ (htHeight l.val - lvl)) (cur : Node),
      matchesSite v (htTreeLabel l tree (lvl + auth.length) (nidx / 2 ^ auth.length) hl
          (by have := div_pow_lt hn (by omega : auth.length ≤ htHeight l.val - lvl)
              rwa [show htHeight l.val - lvl - auth.length = htHeight l.val - (lvl + auth.length) by omega] at this))
        (evalWithAnswerFn h (authClimbM false l.val tree.val lvl nidx cur auth)) →
      matchesSite v (htTreeLabel l tree lvl nidx (by omega) hn) cur ∧
      auth = (List.finRange auth.length).map fun i =>
        v.nv (htTreeLabel l tree (lvl + i.val) (siblingIdx (nidx / 2 ^ i.val)) (by omega)
          (by have := siblingIdx_div_pow_lt hn (by omega : i.val < htHeight l.val - lvl)
              rwa [show htHeight l.val - lvl - i.val = htHeight l.val - (lvl + i.val) by omega] at this)) := by
  intro auth
  induction auth with
  | nil =>
    intro lvl nidx hl hn cur hmatch
    simp only [authClimbM, evalWithAnswerFn_pure, List.length_nil, Nat.add_zero, pow_zero,
      Nat.div_one] at hmatch
    exact ⟨hmatch, rfl⟩
  | cons sib rest ih =>
    intro lvl nidx hl hn cur hmatch
    have hl' : lvl + rest.length + 1 ≤ htHeight l.val := by simp only [List.length_cons] at hl; omega
    simp only [authClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hmatch
    have hn2 : nidx / 2 < 2 ^ (htHeight l.val - (lvl + 1)) := by
      have := div_pow_lt hn (by omega : 1 ≤ htHeight l.val - lvl)
      rw [show htHeight l.val - (lvl + 1) = htHeight l.val - lvl - 1 by omega]
      exact this
    set left := if nidx % 2 = 0 then cur else sib
    set right := if nidx % 2 = 0 then sib else cur
    have hpair : (if nidx % 2 = 0 then (cur, sib) else (sib, cur)) = (left, right) := by
      by_cases hmod : nidx % 2 = 0
      · simp [left, right, hmod]
      · simp [left, right, hmod]
    rw [hpair] at hmatch
    dsimp only at hmatch
    have hMatchNext :
        matchesSite v (htTreeLabel l tree (lvl + 1 + rest.length) ((nidx / 2) / 2 ^ rest.length) (by omega)
          (by have := div_pow_lt hn2 (by omega : rest.length ≤ htHeight l.val - (lvl + 1))
              rwa [show htHeight l.val - (lvl + 1) - rest.length = htHeight l.val - (lvl + 1 + rest.length) by omega] at this))
          (evalWithAnswerFn h (authClimbM false l.val tree.val (lvl + 1) (nidx / 2)
            (ansNode (h (wireH false l.val tree.val (nidx / 2) (lvl + 1) left right))) rest)) := by
      have h1 : lvl + (sib :: rest).length = lvl + 1 + rest.length := by simp; omega
      have h2 : nidx / 2 ^ (sib :: rest).length = (nidx / 2) / 2 ^ rest.length := by
        rw [Nat.div_div_eq_div_mul, List.length_cons, pow_succ']
      have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
          (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
          a1 = a2 → b1 = b2 →
          htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
        rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
      rw [← hfn _ _ _ _ _ _ _ _ h1 h2]
      exact hmatch
    obtain ⟨hmid, hrest⟩ := ih (lvl + 1) (nidx / 2) (by omega) hn2 _ hMatchNext
    let hFin : Fin (htHeight l.val) := ⟨lvl, by omega⟩
    let idxFin : Fin (2 ^ (htHeight l.val - 1 - hFin.val)) :=
      ⟨nidx / 2, by rw [show htHeight l.val - 1 - hFin.val = htHeight l.val - (lvl + 1) by dsimp only [hFin]; omega]; exact hn2⟩
    let s : Site := .htH l tree hFin idxFin
    have hfr : frame (wireH false l.val tree.val (nidx / 2) (lvl + 1) left right) = some (s, [left, right]) := by
      have hsq : siteQuery s [left, right] = wireH false l.val tree.val (nidx / 2) (lvl + 1) left right :=
        siteQuery_htH l tree hFin idxFin left right
      rw [← hsq]
      exact frame_siteQuery s [left, right] rfl
    obtain ⟨hxs, _⟩ := hrun.circuitBind _ s [left, right] hfr hmid
    simp only [s, hFin, idxFin, parents, List.map_cons, List.map_nil, labelNode, List.cons.injEq, and_true] at hxs
    obtain ⟨hL, hR⟩ := hxs
    have hcur_sib : cur = v.nv (htTreeLabel l tree lvl nidx (by omega) hn) ∧
        sib = v.nv (htTreeLabel l tree lvl (siblingIdx nidx) (by omega)
          (siblingIdx_lt_pow (by omega) hn)) := by
      have hfn : ∀ (b1 b2 : Nat) (hb1 : b1 < 2 ^ (htHeight l.val - lvl)) (hb2 : b2 < 2 ^ (htHeight l.val - lvl)),
          b1 = b2 → htTreeLabel l tree lvl b1 (by omega) hb1 = htTreeLabel l tree lvl b2 (by omega) hb2 := by
        rintro b1 _ _ _ rfl; rfl
      by_cases hmod : nidx % 2 = 0
      · have h2m : 2 * (nidx / 2) = nidx := by omega
        have h2m1 : 2 * (nidx / 2) + 1 = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        exact ⟨hL.trans (congrArg v.nv (hfn _ _ _ _ h2m)), hR.trans (congrArg v.nv (hfn _ _ _ _ h2m1))⟩
      · have h2m : 2 * (nidx / 2) = siblingIdx nidx := by simp [siblingIdx, hmod]; omega
        have h2m1 : 2 * (nidx / 2) + 1 = nidx := by omega
        simp only [left, right, hmod, ↓reduceIte] at hL hR
        exact ⟨hR.trans (congrArg v.nv (hfn _ _ _ _ h2m1)), hL.trans (congrArg v.nv (hfn _ _ _ _ h2m))⟩
    refine ⟨matchesSite_of_eq hcur_sib.1, ?_⟩
    rw [map_finRange_cons_length]
    apply congrArg₂ List.cons
    · simpa only [Nat.add_zero, pow_zero, Nat.div_one] using hcur_sib.2
    · refine hrest.trans ?_
      apply List.map_congr_left; intro i _
      have h1 : lvl + 1 + i.val = lvl + (i.val + 1) := by omega
      have h2 : siblingIdx ((nidx / 2) / 2 ^ i.val) = siblingIdx (nidx / 2 ^ (i.val + 1)) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
          (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
          a1 = a2 → b1 = b2 →
          htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
        rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
      exact congrArg v.nv (hfn _ _ _ _ _ _ _ _ h1 h2)

theorem verifyTreeM_wct_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin (2 ^ wctHeight j.val)) (rank : Fin WCT_M)
    (chains auth : List Node) (hchLen : chains.length = WCT_LC) (hauthLen : auth.length = wctHeight j.val)
    (hroot : evalWithAnswerFn h (verifyTreeM true j.val pos.val child.val (wctHeight j.val)
        (fun ci => if hi : ci < WCT_LC then (wctUnrank rank ⟨ci, hi⟩).val else 0) chains auth) =
        v.nv (.wctH j pos ⟨wctHeight j.val - 1, by have := wctHeight_pos j.val; omega⟩ ⟨0, by simp⟩)) :
    auth = wctAuthPath v j pos child (wctHeight j.val) le_rfl ∧
    chains = wctSavedChains v j pos child rank ∧
    ∀ ci : Fin WCT_LC, disclosed (wctChainLabel j pos child ci (WCT_WC - 1 - (wctUnrank rank ci).val) (Nat.sub_le _ _)) := by
  set vf : Nat → Nat := fun ci => if hi : ci < WCT_LC then (wctUnrank rank ⟨ci, hi⟩).val else 0
  unfold verifyTreeM at hroot
  simp only [leafMaxStep, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hroot
  set endpoints := evalWithAnswerFn h (verifyTreeM.goChains true j.val pos.val child.val vf (WCT_WC - 1) 0 chains []) with hend_def
  have hclimb : evalWithAnswerFn h (authClimbM true j.val pos.val 0 child.val
      (ansNode (h (wireWctLeaf j.val pos.val child.val endpoints))) auth) =
      v.nv (wctTreeLabel j pos (0 + auth.length) (child.val / 2 ^ auth.length) (by omega)
        (by rw [hauthLen, Nat.zero_add, Nat.sub_self, pow_zero]; exact Nat.div_lt_of_lt_mul (by rw [mul_one]; exact child.isLt))) := by
    have hdiv : child.val / 2 ^ auth.length = 0 := Nat.div_eq_of_lt (by rw [hauthLen]; exact child.isLt)
    have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ wctHeight j.val) (ha2 : a2 ≤ wctHeight j.val)
        (hb1 : b1 < 2 ^ (wctHeight j.val - a1)) (hb2 : b2 < 2 ^ (wctHeight j.val - a2)),
        a1 = a2 → b1 = b2 →
        wctTreeLabel j pos a1 b1 ha1 hb1 = wctTreeLabel j pos a2 b2 ha2 hb2 := by
      rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
    rw [hfn _ (wctHeight j.val) _ 0 _ le_rfl _ (by simp) (by omega) hdiv, wctTreeLabel_top]
    exact hroot
  obtain ⟨hleafNode, hauthEq⟩ := authClimbM_wct_backward hrun j pos auth 0 child.val (by omega)
    (by simp only [Nat.sub_zero]; exact child.isLt) _ hclimb
  have hendSpec := eval_goChains_spec h true j.val pos.val child.val (WCT_WC - 1) vf chains 0 []
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add] at hendSpec
  rw [← hend_def] at hendSpec
  have hendLen : endpoints.length = WCT_LC := by rw [hendSpec]; simp [hchLen]
  let sLeaf : Site := .wctLeaf j pos child
  have hfrLeaf : frame (wireWctLeaf j.val pos.val child.val endpoints) = some (sLeaf, endpoints) :=
    frame_siteQuery sLeaf endpoints (by simp [sLeaf, hendLen])
  have hneLeaf : sLeaf ≠ topRootSite := by intro hc; dsimp only [sLeaf, topRootSite] at hc; cases hc
  have hmatchLeaf : (if sLeaf = topRootSite then nodeLo (ansNode (h (wireWctLeaf j.val pos.val child.val endpoints))) =
      nodeLo (v.nv topRootSite) else ansNode (h (wireWctLeaf j.val pos.val child.val endpoints)) = v.nv sLeaf) := by
    rw [if_neg hneLeaf]; exact hleafNode
  obtain ⟨hendEq, hendDisc⟩ := hrun.circuitBind _ sLeaf endpoints hfrLeaf hmatchLeaf
  have hchainsStep : ∀ ci : Fin WCT_LC,
      chains[ci.val]'(by omega) = labelNode v (wctChainLabel j pos child ci (WCT_WC - 1 - (wctUnrank rank ci).val) (Nat.sub_le _ _)) ∧
      disclosed (wctChainLabel j pos child ci (WCT_WC - 1 - (wctUnrank rank ci).val) (Nat.sub_le _ _)) := by
    intro ci
    have hciLen : ci.val < endpoints.length := by omega
    have hget : endpoints[ci.val]'hciLen = labelNode v (wctChainLabel j pos child ci (WCT_WC - 1) le_rfl) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendEq
      simp only [List.getElem?_eq_getElem hciLen, sLeaf, parents, List.getElem?_map,
        List.getElem?_eq_getElem (by simp : ci.val < (List.finRange WCT_LC).length),
        List.getElem_finRange, Option.map_some, Option.some.injEq] at hg
      exact hg
    have hget2 : endpoints[ci.val]'hciLen =
        evalWithAnswerFn h (chainM true j.val pos.val child.val ci.val
          (WCT_WC - 1 - (wctUnrank rank ci).val) (wctUnrank rank ci).val (chains[ci.val]'(by omega))) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendSpec
      have hfinLen : ci.val < (List.finRange chains.length).length := by simp [hchLen]
      rw [List.getElem?_eq_getElem hciLen, List.getElem?_map, List.getElem?_eq_getElem hfinLen,
          List.getElem_finRange, Option.map_some] at hg
      injection hg with hg'
      simp only [Fin.val_cast, vf, ci.isLt, ↓reduceDIte] at hg'
      exact hg'
    have hvLe : (wctUnrank rank ci).val ≤ WCT_WC - 1 := by
      have := (wctUnrank rank ci).isLt; simp [WCT_WC] at this ⊢; omega
    have hadd11 : WCT_WC - 1 - (wctUnrank rank ci).val + (wctUnrank rank ci).val = WCT_WC - 1 := by omega
    have hchEq : evalWithAnswerFn h (chainM true j.val pos.val child.val ci.val
        (WCT_WC - 1 - (wctUnrank rank ci).val) (wctUnrank rank ci).val (chains[ci.val]'(by omega))) =
        labelNode v (wctChainLabel j pos child ci (WCT_WC - 1 - (wctUnrank rank ci).val + (wctUnrank rank ci).val) (by omega)) := by
      rw [← hget2, hget]; simp only [hadd11]
    have hdisc11 : disclosed (wctChainLabel j pos child ci (WCT_WC - 1 - (wctUnrank rank ci).val + (wctUnrank rank ci).val) (by omega)) := by
      have hm : wctChainLabel j pos child ci (WCT_WC - 1) le_rfl ∈ parents sLeaf := by
        simp only [sLeaf, parents, List.mem_map]
        exact ⟨ci, List.mem_finRange ci, rfl⟩
      simpa only [hadd11] using hendDisc _ hm
    exact chainM_wct_backward hrun j pos child ci (wctUnrank rank ci).val (WCT_WC - 1 - (wctUnrank rank ci).val) (by omega) _ hchEq hdisc11
  refine ⟨?_, ?_, fun ci => (hchainsStep ci).2⟩
  · rw [hauthEq]; unfold wctAuthPath
    apply map_finRange_congr hauthLen
    intro i hi
    simp only [Nat.zero_add]
  · apply List.ext_getElem
    · simp [hchLen, wctSavedChains]
    · intro i h1 h2
      simp only [wctSavedChains, List.getElem_map, List.getElem_finRange]
      exact (hchainsStep ⟨i, by omega⟩).1

theorem verifyTreeM_ht_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (vHt : WotsDigits)
    (hvValid : wotsValid l.val vHt)
    (chains auth : List Node) (hchLen : chains.length = htL l.val) (hauthLen : auth.length = htHeight l.val)
    (hroot : matchesSite v (htTreeLabel l tree (htHeight l.val) 0 le_rfl (by simp))
        (evalWithAnswerFn h (verifyTreeM false l.val tree.val leaf.val (htHeight l.val)
          (htVf vHt) chains auth))) :
    auth = htAuthPath v l tree leaf (htHeight l.val) le_rfl ∧
    chains = htSavedChains v l tree leaf vHt ∧
    ∀ ci : Fin (htL l.val), disclosed (htChainLabel l tree leaf ci
      (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (htL_le_21 l.val)⟩).val) (Nat.sub_le _ _)) := by
  unfold verifyTreeM at hroot
  simp only [leafMaxStep, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hroot
  set endpoints := evalWithAnswerFn h (verifyTreeM.goChains false l.val tree.val leaf.val (htVf vHt) (htW l.val - 1) 0 chains []) with hend_def
  have hclimb : matchesSite v (htTreeLabel l tree (0 + auth.length) (leaf.val / 2 ^ auth.length) (by omega)
        (by rw [hauthLen, Nat.zero_add, Nat.sub_self, pow_zero]; exact Nat.div_lt_of_lt_mul (by rw [mul_one]; exact leaf.isLt)))
      (evalWithAnswerFn h (authClimbM false l.val tree.val 0 leaf.val
        (ansNode (h (wireWotsLeaf l.val tree.val leaf.val endpoints))) auth)) := by
    have hdiv : leaf.val / 2 ^ auth.length = 0 := Nat.div_eq_of_lt (by rw [hauthLen]; exact leaf.isLt)
    have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
        (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
        a1 = a2 → b1 = b2 →
        htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
      rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
    rw [hfn _ (htHeight l.val) _ 0 _ le_rfl _ (by simp) (by omega) hdiv]
    exact hroot
  obtain ⟨hleafMatch, hauthEq⟩ := authClimbM_ht_backward hrun l tree auth 0 leaf.val (by omega)
    (by simp only [Nat.sub_zero]; exact leaf.isLt) _ hclimb
  have hendSpec := eval_goChains_spec h false l.val tree.val leaf.val (htW l.val - 1) (htVf vHt) chains 0 []
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add] at hendSpec
  rw [← hend_def] at hendSpec
  have hendLen : endpoints.length = htL l.val := by rw [hendSpec]; simp [hchLen]
  let sLeaf : Site := .htLeaf l tree leaf
  have hfrLeaf : frame (wireWotsLeaf l.val tree.val leaf.val endpoints) = some (sLeaf, endpoints) :=
    frame_siteQuery sLeaf endpoints (by simp [sLeaf, hendLen])
  obtain ⟨hendEq, hendDisc⟩ := hrun.circuitBind _ sLeaf endpoints hfrLeaf hleafMatch
  have hchainsStep : ∀ ci : Fin (htL l.val),
      chains[ci.val]'(by omega) = labelNode v (htChainLabel l tree leaf ci
        (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (htL_le_21 l.val)⟩).val) (Nat.sub_le _ _)) ∧
      disclosed (htChainLabel l tree leaf ci
        (htW l.val - 1 - (vHt ⟨ci.val, lt_of_lt_of_le ci.isLt (htL_le_21 l.val)⟩).val) (Nat.sub_le _ _)) := by
    intro ci
    have h21 : ci.val < 21 := lt_of_lt_of_le ci.isLt (htL_le_21 l.val)
    have hciLen : ci.val < endpoints.length := by omega
    have hget : endpoints[ci.val]'hciLen = labelNode v (htChainLabel l tree leaf ci (htW l.val - 1) le_rfl) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendEq
      simp only [List.getElem?_eq_getElem hciLen, sLeaf, parents, List.getElem?_map,
        List.getElem?_eq_getElem (by simp : ci.val < (List.finRange (htL l.val)).length),
        List.getElem_finRange, Option.map_some, Option.some.injEq] at hg
      exact hg
    have hget2 : endpoints[ci.val]'hciLen =
        evalWithAnswerFn h (chainM false l.val tree.val leaf.val ci.val
          (htW l.val - 1 - (vHt ⟨ci.val, h21⟩).val) (vHt ⟨ci.val, h21⟩).val (chains[ci.val]'(by omega))) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendSpec
      have hfinLen : ci.val < (List.finRange chains.length).length := by simp [hchLen]
      rw [List.getElem?_eq_getElem hciLen, List.getElem?_map, List.getElem?_eq_getElem hfinLen,
          List.getElem_finRange, Option.map_some] at hg
      injection hg with hg'
      simp only [Fin.val_cast, htVf, h21, ↓reduceDIte] at hg'
      exact hg'
    have hvLe : (vHt ⟨ci.val, h21⟩).val ≤ htW l.val - 1 := by
      have := hvValid.1 ⟨ci.val, h21⟩; omega
    have hadd63 : htW l.val - 1 - (vHt ⟨ci.val, h21⟩).val + (vHt ⟨ci.val, h21⟩).val = htW l.val - 1 := by omega
    have hchEq : evalWithAnswerFn h (chainM false l.val tree.val leaf.val ci.val
        (htW l.val - 1 - (vHt ⟨ci.val, h21⟩).val) (vHt ⟨ci.val, h21⟩).val (chains[ci.val]'(by omega))) =
        labelNode v (htChainLabel l tree leaf ci
          (htW l.val - 1 - (vHt ⟨ci.val, h21⟩).val + (vHt ⟨ci.val, h21⟩).val) (by omega)) := by
      rw [← hget2, hget]; simp only [hadd63]
    have hdisc63 : disclosed (htChainLabel l tree leaf ci
        (htW l.val - 1 - (vHt ⟨ci.val, h21⟩).val + (vHt ⟨ci.val, h21⟩).val) (by omega)) := by
      have hm : htChainLabel l tree leaf ci (htW l.val - 1) le_rfl ∈ parents sLeaf := by
        simp only [sLeaf, parents, List.mem_map]
        exact ⟨ci, List.mem_finRange ci, rfl⟩
      simpa only [hadd63] using hendDisc _ hm
    exact chainM_ht_backward hrun l tree leaf ci (vHt ⟨ci.val, h21⟩).val
      (htW l.val - 1 - (vHt ⟨ci.val, h21⟩).val) (by omega) _ hchEq hdisc63
  refine ⟨?_, ?_, fun ci => (hchainsStep ci).2⟩
  · rw [hauthEq]; unfold htAuthPath
    apply map_finRange_congr hauthLen
    intro i hi
    simp only [Nat.zero_add]
  · apply List.ext_getElem
    · simp [hchLen, htSavedChains]
    · intro i h1 h2
      simp only [htSavedChains, List.getElem_map, List.getElem_finRange]
      exact (hchainsStep ⟨i, by omega⟩).1

theorem eval_verifyWctLoop_spec (h : Hash) (pos : Nat) (coords : WctCoords)
    (nodes : Fin TOTAL_NODES → Node) :
    ∀ (rem : Nat) (hrem : rem ≤ WCT_K) (roots : List Node),
      evalWithAnswerFn h (verifyWctLoop pos coords nodes rem roots) =
        roots.reverse ++ (List.finRange rem).map fun i =>
          let j : Fin 5 := ⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩
          let (child, rank) := coords j
          let vc := wctUnrank rank
          let vf : Nat → Nat := fun ci => if hi : ci < WCT_LC then (vc ⟨ci, hi⟩).val else 0
          evalWithAnswerFn h (verifyTreeM true j.val pos child.val (wctHeight j.val) vf
            (sliceNodes nodes (wctSigBase j.val) WCT_LC)
            (sliceNodes nodes (wctSigBase j.val + WCT_LC) (wctHeight j.val))) := by
  intro rem
  induction rem with
  | zero => intro _ roots; simp [verifyWctLoop]
  | succ rem ih =>
    intro hrem roots
    unfold verifyWctLoop
    rw [evalWithAnswerFn_bind, ih (by omega), List.reverse_cons, List.append_assoc,
        List.singleton_append, map_finRange_succ_cons]
    apply congrArg (roots.reverse ++ ·)
    apply congrArg₂ List.cons
    · have hj : (⟨WCT_K - (rem + 1), by unfold WCT_K at *; omega⟩ : Fin 5) =
          ⟨WCT_K - (rem + 1) + 0, by unfold WCT_K at *; omega⟩ := Fin.ext (by dsimp only; omega)
      have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
          evalWithAnswerFn h (verifyTreeM true j1.val pos (coords j1).1.val (wctHeight j1.val)
            (fun ci => if hi : ci < WCT_LC then (wctUnrank (coords j1).2 ⟨ci, hi⟩).val else 0)
            (sliceNodes nodes (wctSigBase j1.val) WCT_LC)
            (sliceNodes nodes (wctSigBase j1.val + WCT_LC) (wctHeight j1.val))) =
          evalWithAnswerFn h (verifyTreeM true j2.val pos (coords j2).1.val (wctHeight j2.val)
            (fun ci => if hi : ci < WCT_LC then (wctUnrank (coords j2).2 ⟨ci, hi⟩).val else 0)
            (sliceNodes nodes (wctSigBase j2.val) WCT_LC)
            (sliceNodes nodes (wctSigBase j2.val + WCT_LC) (wctHeight j2.val))) := by
        rintro j1 _ rfl; rfl
      exact hfn _ _ hj
    · apply List.map_congr_left; intro i _
      have hj : (⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩ : Fin 5) =
          ⟨WCT_K - (rem + 1) + (i.val + 1), by unfold WCT_K at *; omega⟩ :=
        Fin.ext (by dsimp only; unfold WCT_K at *; omega)
      have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
          evalWithAnswerFn h (verifyTreeM true j1.val pos (coords j1).1.val (wctHeight j1.val)
            (fun ci => if hi : ci < WCT_LC then (wctUnrank (coords j1).2 ⟨ci, hi⟩).val else 0)
            (sliceNodes nodes (wctSigBase j1.val) WCT_LC)
            (sliceNodes nodes (wctSigBase j1.val + WCT_LC) (wctHeight j1.val))) =
          evalWithAnswerFn h (verifyTreeM true j2.val pos (coords j2).1.val (wctHeight j2.val)
            (fun ci => if hi : ci < WCT_LC then (wctUnrank (coords j2).2 ⟨ci, hi⟩).val else 0)
            (sliceNodes nodes (wctSigBase j2.val) WCT_LC)
            (sliceNodes nodes (wctSigBase j2.val + WCT_LC) (wctHeight j2.val))) := by
        rintro j1 _ rfl; rfl
      exact hfn _ _ hj

theorem verifyHtLoop_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (nodes : Fin TOTAL_NODES → Node) (ctrsHt : Fin D_LAYERS → BitVec 24)
    (pos : Fin (2 ^ 43)) (frRoot topRoot : Node)
    (hver : evalWithAnswerFn h (verifyHtLoop nodes ctrsHt D_LAYERS pos.val frRoot) = some topRoot)
    (htop : nodeLo topRoot = nodeLo (v.nv topRootSite)) :
    frRoot = v.nv (.forestRoot pos) ∧
    ∀ l : Fin 5,
      let w := wotsLeafOfPos l pos
      ∃ ctr0 cw0,
        signedWots w = some (ctr0, cw0) ∧
        ctrsHt l = BitVec.ofNat 24 ctr0 ∧
        sliceNodes nodes (htSigBase l.val) (htL l.val) = htSavedChains v l w.tree w.leaf cw0 ∧
        sliceNodes nodes (htSigBase l.val + htL l.val) (htHeight l.val) =
          htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl := by
  let reqMsg : (rem : Nat) → rem ≤ 5 → Node → Prop := fun rem hrem nd =>
    if h5 : rem = 5 then nd = v.nv (.forestRoot pos)
    else if h0 : rem = 0 then matchesSite v topRootSite nd
    else
      let prevL : Fin 5 := ⟨4 - rem, by omega⟩
      nd = v.nv (htTreeLabel prevL (wotsLeafOfPos prevL pos).tree (htHeight prevL.val) 0 le_rfl (by simp))
  let layerOK : Fin 5 → Prop := fun l =>
    let w := wotsLeafOfPos l pos
    ∃ ctr0 cw0,
      signedWots w = some (ctr0, cw0) ∧
      ctrsHt l = BitVec.ofNat 24 ctr0 ∧
      sliceNodes nodes (htSigBase l.val) (htL l.val) = htSavedChains v l w.tree w.leaf cw0 ∧
      sliceNodes nodes (htSigBase l.val + htL l.val) (htHeight l.val) =
        htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ 5) (curRoot : Node),
      evalWithAnswerFn h (verifyHtLoop nodes ctrsHt rem (pos.val / 2 ^ htBitOffset (5 - rem)) curRoot) =
        some topRoot →
      reqMsg rem hrem curRoot ∧
      ∀ i : Fin rem, layerOK ⟨5 - rem + i.val, by omega⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro _ curRoot heq
      simp only [verifyHtLoop, evalWithAnswerFn_pure, Option.some.injEq] at heq
      subst heq
      refine ⟨?_, fun i => Fin.elim0 i⟩
      simp only [reqMsg, show ¬ (0 = 5) by decide, ↓reduceDIte, matchesSite, ↓reduceIte]
      exact htop
    | succ rem ih =>
      intro hrem curRoot heq
      unfold verifyHtLoop at heq
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
      set l : Fin 5 := ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS at *; omega⟩
      have hl_eq : l.val = 5 - (rem + 1) := rfl
      set w := wotsLeafOfPos l pos
      have htree_eq : (pos.val / 2 ^ htBitOffset (5 - (rem + 1))) / 2 ^ htHeight l.val = w.tree.val := by
        rw [← hl_eq, ht_remPos_div]; rfl
      have hleaf_eq : (pos.val / 2 ^ htBitOffset (5 - (rem + 1))) % 2 ^ htHeight l.val = w.leaf.val := by
        rw [← hl_eq, ht_remPos_mod]; rfl
      rw [htree_eq, hleaf_eq] at heq
      split at heq
      · simp at heq
      · rename_i vHt hdec0
        have hdec : decodeWots l.val (h (wireHWots l.val w.tree.val w.leaf.val (ctrsHt l).toNat curRoot)) = some vHt := hdec0
        have hvValid : wotsValid l.val vHt := ((decodeWots_some_iff l.val _ vHt).mp hdec).2
        rw [evalWithAnswerFn_bind] at heq
        have htreeNext : w.tree.val = pos.val / 2 ^ htBitOffset (5 - rem) := by
          by_cases hrem0 : rem = 0
          · subst hrem0
            have hl4 : l.val = 4 := by dsimp only [l, D_LAYERS]
            change htTree l.val pos.val = pos.val / 2 ^ htBitOffset 5
            rw [hl4, htTree_four_eq_zero pos.isLt]
            symm; exact Nat.div_eq_of_lt (by simp [htBitOffset])
          · have hlt4 : l.val < 4 := by omega
            have hsucc : l.val + 1 = 5 - rem := by omega
            change htTree l.val pos.val = pos.val / 2 ^ htBitOffset (5 - rem)
            rw [← hsucc]; exact ht_remPos_next l.val hlt4 pos.val
        set nextRoot := evalWithAnswerFn h (verifyTreeM false l.val w.tree.val w.leaf.val
          (htHeight l.val) (htVf vHt)
          (sliceNodes nodes (htSigBase l.val) (htL l.val))
          (sliceNodes nodes (htSigBase l.val + htL l.val) (htHeight l.val)))
        rw [htreeNext] at heq
        obtain ⟨hreqNext, hlayersNext⟩ := ih (by omega) nextRoot heq
        have hnextMatch : matchesSite v (htTreeLabel l w.tree (htHeight l.val) 0 le_rfl (by simp)) nextRoot := by
          by_cases hrem0 : rem = 0
          · subst hrem0
            simp only [reqMsg, show ¬ (0 = 5) by decide, ↓reduceDIte] at hreqNext
            have hl4 : l = ⟨4, by decide⟩ := Fin.ext (by dsimp only [l, D_LAYERS])
            have htopL : htTreeLabel l w.tree (htHeight l.val) 0 le_rfl (by simp) = topRootSite := by
              have htree0 : w.tree.val = 0 := by
                change htTree l.val pos.val = 0
                rw [hl4]; exact htTree_four_eq_zero pos.isLt
              have hfn : ∀ (l1 : Fin 5) (t1 : Fin (2 ^ htTreeBits l1.val)),
                  l1 = ⟨4, by decide⟩ → t1.val = 0 →
                  htTreeLabel l1 t1 (htHeight l1.val) 0 le_rfl (by simp) = topRootSite := by
                intro l1 t1 hl1 ht1
                subst hl1
                have ht1' : t1 = ⟨0, by decide⟩ := Fin.ext ht1
                subst ht1'; rfl
              exact hfn l w.tree hl4 htree0
            rw [htopL]; exact hreqNext
          · have hne5 : rem ≠ 5 := by omega
            simp only [reqMsg, hne5, hrem0, ↓reduceDIte] at hreqNext
            have hlEq : l = ⟨4 - rem, by omega⟩ := Fin.ext (by dsimp only [l, D_LAYERS]; omega)
            have hfn : ∀ l1 l2 : Fin 5, l1 = l2 →
                htTreeLabel l1 (wotsLeafOfPos l1 pos).tree (htHeight l1.val) 0 le_rfl (by simp) =
                htTreeLabel l2 (wotsLeafOfPos l2 pos).tree (htHeight l2.val) 0 le_rfl (by simp) := by
              rintro l1 _ rfl; rfl
            rw [hfn l ⟨4 - rem, by omega⟩ hlEq]
            exact matchesSite_of_eq hreqNext
        have hchLen : (sliceNodes nodes (htSigBase l.val) (htL l.val)).length = htL l.val := by
          simp [sliceNodes]
        have hauthLen : (sliceNodes nodes (htSigBase l.val + htL l.val) (htHeight l.val)).length = htHeight l.val := by
          simp [sliceNodes]
        obtain ⟨hauthEq, hchEq, hdiscAll⟩ :=
          verifyTreeM_ht_backward hrun l w.tree w.leaf vHt hvValid _ _ hchLen hauthLen hnextMatch
        have h0Lt : 0 < htL w.l.val := htL_pos w.l.val
        obtain ⟨ctr0, cw0, hsw0, _⟩ := hrun.htDisclosed w ⟨0, h0Lt⟩ _ (Nat.sub_le _ _) (hdiscAll ⟨0, h0Lt⟩)
        have hcwValid : wotsValid l.val cw0 := hrun.signedWotsValid w ctr0 cw0 hsw0
        have hle : ∀ ci : Fin 21, (vHt ci).val ≤ (cw0 ci).val := by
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
          rw [← Nat.mod_eq_of_lt hlt]
          exact hctrMod
        have hlayerL : layerOK l := ⟨ctr0, cw0, hsw0, hctrBv, hchEq, hauthEq⟩
        refine ⟨?_, ?_⟩
        · by_cases hrem4 : rem = 4
          · subst hrem4
            simp only [reqMsg, ↓reduceDIte]
            have hl0 : l = ⟨0, by decide⟩ := Fin.ext (by dsimp only [l, D_LAYERS])
            rw [hcurEq]; simp only [w, hl0, honestMsgSite_wotsLeafOfPos_zero]
          · have hne5 : rem + 1 ≠ 5 := by omega
            simp only [reqMsg, hne5, Nat.add_one_ne_zero, ↓reduceDIte]
            rw [hcurEq]
            have hl_mk : l = ⟨(4 - (rem + 1)) + 1, by omega⟩ := Fin.ext (by dsimp only [l, D_LAYERS]; omega)
            simp only [w, hl_mk]
            rw [honestMsgSite_wotsLeafOfPos_succ (4 - (rem + 1)) (by omega) pos, ← htTreeLabel_top]
            rfl
        · intro i
          by_cases hi : i.val = 0
          · have hle : (⟨5 - (rem + 1) + i.val, by omega⟩ : Fin 5) = l :=
              Fin.ext (by dsimp only [l, D_LAYERS]; omega)
            rw [hle]; exact hlayerL
          · have hle : (⟨5 - (rem + 1) + i.val, by omega⟩ : Fin 5) =
                ⟨5 - rem + (i.val - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hle]; exact hlayersNext ⟨i.val - 1, by omega⟩
  have h5 := hloop 5 le_rfl frRoot (by
    simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one]
    exact hver)
  refine ⟨?_, ?_⟩
  · simpa only [reqMsg, ↓reduceDIte] using h5.1
  · intro l
    have hl0 : (⟨5 - 5 + l.val, by omega⟩ : Fin 5) = l := Fin.ext (by dsimp only; omega)
    have hl := h5.2 l
    rw [hl0] at hl
    exact hl

/-- Deterministic forgery localization and canonical signature reconstruction:
    any accepting signature under `GoodVerificationRun` has its FTS digest covered by `signedDigests`,
    and its 211 nodes and 5 HT counters are uniquely determined by `(gd, v, signedWots)`. -/
theorem localize_forgery {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    {msg : Message} {sig : Bytes S_BYTES}
    (hver : evalWithAnswerFn h (verifyIdeal (msg, nodeLo (v.nv topRootSite), sig)) = some ()) :
    ∃ (p : ParsedSig) (gd : GoodDigest) (ctrs : Fin 5 → Nat) (cws : Fin 5 → WotsDigits),
      decodeSig sig = some p ∧
      decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg)) = some gd ∧
      wctDigestCovered signedDigests gd ∧
      (∀ l : Fin 5, signedWots (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩) = some (ctrs l, cws l)) ∧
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
  obtain ⟨p, hsig⟩ : ∃ p, decodeSig sig = some p := by
    cases h : decodeSig sig with
    | none => rw [h] at hver; simp at hver
    | some p => exact ⟨p, rfl⟩
  rw [hsig] at hver
  dsimp only at hver
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
  obtain ⟨gd, hmsg⟩ : ∃ gd, decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg)) = some gd := by
    cases h : decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg)) with
    | none => rw [h] at hver; simp at hver
    | some gd => exact ⟨gd, rfl⟩
  rw [hmsg] at hver
  rcases gd with ⟨posBv, coords⟩
  dsimp only at hver
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind] at hver
  let pos : Fin (2 ^ 43) := ⟨posBv.toNat, posBv.isLt⟩
  set treeRoots := evalWithAnswerFn h (verifyWctLoop pos.val coords p.nodes WCT_K []) with htr_def
  set frRoot := ansNode (h (wireForestRoot pos.val treeRoots))
  cases hht : evalWithAnswerFn h (verifyHtLoop p.nodes p.ctrsHt D_LAYERS pos.val frRoot) with
  | none => rw [hht] at hver; simp at hver
  | some topRoot =>
    rw [hht] at hver
    dsimp only at hver
    by_cases htop : nodeLo topRoot = nodeLo (v.nv topRootSite)
    · obtain ⟨hfrEq, hhtAll⟩ := verifyHtLoop_backward hrun p.nodes p.ctrsHt pos frRoot topRoot hht htop
      have hwctSpec := eval_verifyWctLoop_spec h pos.val coords p.nodes WCT_K le_rfl []
      simp only [List.reverse_nil, List.nil_append] at hwctSpec
      rw [← htr_def] at hwctSpec
      have hrootsLen : treeRoots.length = 5 := by rw [hwctSpec]; simp [WCT_K]
      let sFr : Site := .forestRoot pos
      have hfrFrame : frame (wireForestRoot pos.val treeRoots) = some (sFr, treeRoots) :=
        frame_siteQuery sFr treeRoots (by simp [sFr, hrootsLen])
      have hneFr : sFr ≠ topRootSite := by intro hc; dsimp only [sFr, topRootSite] at hc; cases hc
      have hfrMatch : (if sFr = topRootSite then nodeLo frRoot = nodeLo (v.nv topRootSite) else frRoot = v.nv sFr) := by
        rw [if_neg hneFr]; exact hfrEq
      obtain ⟨hrootsEq, _⟩ := hrun.circuitBind _ sFr treeRoots hfrFrame hfrMatch
      have hwctPerTree : ∀ j : Fin 5,
          sliceNodes p.nodes (wctSigBase j.val + WCT_LC) (wctHeight j.val) =
            wctAuthPath v j pos (coords j).1 (wctHeight j.val) le_rfl ∧
          sliceNodes p.nodes (wctSigBase j.val) WCT_LC =
            wctSavedChains v j pos (coords j).1 (coords j).2 ∧
          wctCoordCovered j ((signedDigests.filter (fun d => d.1 = posBv)).map (fun d => d.2 j)) (coords j) := by
        intro j
        have hjLen : j.val < treeRoots.length := by omega
        have hget1 : treeRoots[j.val]'hjLen =
            v.nv (.wctH j pos ⟨wctHeight j.val - 1, by have := wctHeight_pos j.val; omega⟩ ⟨0, by simp⟩) := by
          have hg := congrArg (fun l : List Node => l[j.val]?) hrootsEq
          simp only [List.getElem?_eq_getElem hjLen, sFr, parents, List.getElem?_map,
            List.getElem?_eq_getElem (by simp : j.val < (List.finRange 5).length),
            List.getElem_finRange, Option.map_some, Option.some.injEq, labelNode] at hg
          exact hg
        have hget2 : treeRoots[j.val]'hjLen =
            evalWithAnswerFn h (verifyTreeM true j.val pos.val (coords j).1.val (wctHeight j.val)
              (fun ci => if hi : ci < WCT_LC then (wctUnrank (coords j).2 ⟨ci, hi⟩).val else 0)
              (sliceNodes p.nodes (wctSigBase j.val) WCT_LC)
              (sliceNodes p.nodes (wctSigBase j.val + WCT_LC) (wctHeight j.val))) := by
          have hg := congrArg (fun l : List Node => l[j.val]?) hwctSpec
          have hfinLen : j.val < (List.finRange WCT_K).length := by simp [WCT_K]
          rw [List.getElem?_eq_getElem hjLen, List.getElem?_map, List.getElem?_eq_getElem hfinLen,
              List.getElem_finRange, Option.map_some] at hg
          injection hg with hg'
          simp only [Fin.val_cast] at hg'
          have hjEq : (⟨WCT_K - WCT_K + j.val, by unfold WCT_K; omega⟩ : Fin 5) = j :=
            Fin.ext (by dsimp only; omega)
          have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
              evalWithAnswerFn h (verifyTreeM true j1.val pos.val (coords j1).1.val (wctHeight j1.val)
                (fun ci => if hi : ci < WCT_LC then (wctUnrank (coords j1).2 ⟨ci, hi⟩).val else 0)
                (sliceNodes p.nodes (wctSigBase j1.val) WCT_LC)
                (sliceNodes p.nodes (wctSigBase j1.val + WCT_LC) (wctHeight j1.val))) =
              evalWithAnswerFn h (verifyTreeM true j2.val pos.val (coords j2).1.val (wctHeight j2.val)
                (fun ci => if hi : ci < WCT_LC then (wctUnrank (coords j2).2 ⟨ci, hi⟩).val else 0)
                (sliceNodes p.nodes (wctSigBase j2.val) WCT_LC)
                (sliceNodes p.nodes (wctSigBase j2.val + WCT_LC) (wctHeight j2.val))) := by
            rintro j1 _ rfl; rfl
          exact hg'.trans (hfn _ _ hjEq)
        have hchLen : (sliceNodes p.nodes (wctSigBase j.val) WCT_LC).length = WCT_LC := by
          simp [sliceNodes, WCT_LC]
        have hauthLen : (sliceNodes p.nodes (wctSigBase j.val + WCT_LC) (wctHeight j.val)).length = wctHeight j.val := by
          simp [sliceNodes]
        obtain ⟨hauthEq, hchEq, hdiscAll⟩ :=
          verifyTreeM_wct_backward hrun j pos (coords j).1 (coords j).2 _ _ hchLen hauthLen (hget2.symm.trans hget1)
        refine ⟨hauthEq, hchEq, fun ci => ?_⟩
        obtain ⟨gd', hmem, hposEq, hchEq', hstepLe⟩ := hrun.wctDisclosed j pos (coords j).1 ci _ (Nat.sub_le _ _) (hdiscAll ci)
        have hbvEq : gd'.1 = posBv := BitVec.eq_of_toNat_eq hposEq
        refine ⟨gd'.2 j, ?_, hchEq', ?_⟩
        · rw [List.mem_map]
          exact ⟨gd', List.mem_filter.mpr ⟨hmem, decide_eq_true hbvEq⟩, rfl⟩
        · have h1 := (wctUnrank (coords j).2 ci).isLt
          have h2 := (wctUnrank (gd'.2 j).2 ci).isLt
          simp only [WCT_WC] at hstepLe h1 h2
          omega
      let ctrs : Fin 5 → Nat := fun l => (hhtAll l).choose
      let cws : Fin 5 → WotsDigits := fun l => (hhtAll l).choose_spec.choose
      have hspec : ∀ l : Fin 5,
          let w := wotsLeafOfPos l pos
          signedWots w = some (ctrs l, cws l) ∧
          p.ctrsHt l = BitVec.ofNat 24 (ctrs l) ∧
          sliceNodes p.nodes (htSigBase l.val) (htL l.val) = htSavedChains v l w.tree w.leaf (cws l) ∧
          sliceNodes p.nodes (htSigBase l.val + htL l.val) (htHeight l.val) =
            htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl :=
        fun l => (hhtAll l).choose_spec.choose_spec
      have hnodesEq : p.nodes = canonicalSigNodes v (posBv, coords) cws :=
        canonicalSigNodes_eq_of_slices v (posBv, coords) cws p.nodes
          (fun j => (hwctPerTree j).2.1) (fun j => (hwctPerTree j).1)
          (fun l => (hspec l).2.2.1) (fun l => (hspec l).2.2.2)
      have hctrsEq : p.ctrsHt = fun l => BitVec.ofNat 24 (ctrs l) := by
        funext l; exact (hspec l).2.1
      have hsigEq : sig = encodeSig {
          r := p.r
          nodes := canonicalSigNodes v (posBv, coords) cws
          ctrFts := p.ctrFts
          ctrsHt := fun l => BitVec.ofNat 24 (ctrs l)
        } := by
        rw [← encodeSig_of_decodeSig hsig]
        apply congrArg encodeSig
        cases p
        dsimp only at hnodesEq hctrsEq ⊢
        rw [hnodesEq, hctrsEq]
        rfl
      exact ⟨p, (posBv, coords), ctrs, cws, hsig, hmsg, fun j => (hwctPerTree j).2.2,
        fun l => (hspec l).1, hnodesEq, hctrsEq, hsigEq⟩
    · rw [if_neg htop] at hver; simp at hver

/-- Exact replay collapse: if an accepting signature under `GoodVerificationRun` shares
    `(msg, r, ctrFts)` with an honest `signIdeal (sk, msg)` run under `AgreesOnCircuit`
    and `signedWots` is consistent with honest WOTS `searchLoop` outputs, then `sig = sig'`. -/
theorem localize_forgery_eq_honest {h : Hash} {sk : SecretKey} {v : CircuitVals}
    {disclosed : Label → Prop} {signedWots : WotsLeaf → Option (Nat × WotsDigits)}
    {signedDigests : List GoodDigest}
    (hag : AgreesOnCircuit h (skSeedOf sk) v)
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (hsw : ∀ (w : WotsLeaf) (ctr0 : Nat) (cw0 : WotsDigits),
      signedWots w = some (ctr0, cw0) →
      evalWithAnswerFn h (searchLoop (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (v.nv (honestMsgSite w)))
        (decodeWots w.l.val) M_WOTS 0) = some (ctr0, cw0))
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
    ctrFts := BitVec.ofNat 28 ctrFts'
    ctrsHt := fun l => BitVec.ofNat 24 (ctrs' l)
  }
  obtain ⟨_, hctrFtsLt, hmsg'⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_FTS 0 ctrFts' gd' hf'
  have hfits : Encodable p' := by
    constructor
    · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hctrFtsLt
    · intro l
      have hs := hS' l
      dsimp only at hs
      obtain ⟨_, hct, _⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_WOTS 0 (ctrs' l) (cws' l) hs
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hct
  have hdec' : decodeSig sig' = some p' := by rw [hsigEq']; exact decodeSig_encodeSig p' hfits
  obtain ⟨hrEq, hctrFtsEq⟩ := hmatch p p' hdec hdec'
  have hctrFtsNat : p.ctrFts.toNat = ctrFts' := by
    rw [hctrFtsEq]
    simp only [p', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_trans hctrFtsLt (by unfold M_FTS; norm_num))
  have hgdEq : gd = gd' := by
    rw [hctrFtsNat, hrEq] at hmsg
    rw [hmsg] at hmsg'
    injection hmsg'
  subst hgdEq
  have hctrsEq : ctrs = ctrs' ∧ cws = cws' := by
    have hpt : ∀ l : Fin 5, ctrs l = ctrs' l ∧ cws l = cws' l := by
      intro l
      have h1 := hsw (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩) (ctrs l) (cws l) (hswAll l)
      have h2 := hS' l
      dsimp only at h2
      have h1' : evalWithAnswerFn h (searchLoop (fun c =>
          wireHWots l.val (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩).tree.val
            (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩).leaf.val c
            (v.nv (honestMsgSite (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩))))
          (decodeWots l.val) M_WOTS 0) = some (ctrs l, cws l) :=
        (congrArg (fun x : Nat => evalWithAnswerFn h (searchLoop (fun c =>
          wireHWots x (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩).tree.val
            (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩).leaf.val c
            (v.nv (honestMsgSite (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩))))
          (decodeWots x) M_WOTS 0)) (show l.val = (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩).l.val from rfl)).trans h1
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

end ShrincsGolfCandidate.Wct5.Security.Circuit
