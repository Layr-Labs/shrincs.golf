import ShrincsGolfCandidate.Wct5.Scheme

/-!
# WCT5-H41 Circuit DAG, Query Framing, Planted Overlay, and Forgery Localization

Defines the circuit address space (`Seed`, `Site`, `Label`, `WotsLeaf`) for `WCT5-H41`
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

attribute [local irreducible] wctUnrankA wctUnrankB wctUnrankFun searchLoop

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

theorem htHeight_ge_eight (l : Nat) : 8 ≤ htHeight l := by
  unfold htHeight; split_ifs <;> omega

theorem wctLc_le_five (j : Nat) : wctLc j ≤ 5 := by
  unfold wctLc WCT_LC_A WCT_LC_B; split_ifs <;> omega

theorem wctLc_pos (j : Nat) : 0 < wctLc j := by
  unfold wctLc WCT_LC_A WCT_LC_B; split_ifs <;> omega

theorem wctWc_le_32 (j : Nat) : wctWc j ≤ 32 := by
  unfold wctWc WCT_WC_A WCT_WC_B; split_ifs <;> omega

theorem wctWc_sub_one_odd (j : Nat) : (wctWc j - 1) % 2 = 1 := by
  unfold wctWc WCT_WC_A WCT_WC_B; split_ifs <;> decide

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
  | wct (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (chain : Fin (wctLc j.val))
  | ht (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (chain : Fin 20)
  deriving DecidableEq

/-- Internal circuit hash sites (`TAG_CIRCUIT`). -/
inductive Site where
  | wctF (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (chain : Fin (wctLc j.val)) (step : Fin (wctWc j.val - 1))
  | wctLeaf (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512)
  | wctH (j : Fin 5) (pos : Fin (2 ^ 43)) (h : Fin 9) (idx : Fin (2 ^ (8 - h.val)))
  | forestRoot (pos : Fin (2 ^ 43))
  | htF (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (chain : Fin 20) (step : Fin 71)
  | htLeaf (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
  | htH (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (h : Fin (htHeight l.val)) (idx : Fin (2 ^ (htHeight l.val - 1 - h.val)))
  deriving DecidableEq

/-- Output bit-width class of each circuit site in the bipartite `128 / 129 / 256` DAG. -/
inductive SiteKind where
  | b128
  | b129
  | b256
  deriving DecidableEq

def siteKind : Site → SiteKind
  | .wctF _ _ _ _ step => if (step.val + 1) % 2 = 1 then .b129 else .b128
  | .wctLeaf _ _ _ => .b128
  | .wctH _ _ h _ => if (h.val + 1) % 2 = 1 then .b129 else .b128
  | .forestRoot _ => .b256
  | .htF _ _ _ _ step => if (step.val + 1) % 2 = 1 then .b129 else .b128
  | .htLeaf _ _ _ => .b128
  | .htH l _ h _ =>
      if h.val + 1 = htHeight l.val then
        if l.val < 4 then .b256 else .b128
      else if (h.val + 1) % 2 = 1 then .b129 else .b128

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

/-- The WOTS+C leaf visited at layer `l` along global 41-bit position `pos`. -/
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

/-- Label at step `st` (`0..11`) along a WCT hash chain. -/
def wctChainLabel (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (chain : Fin (wctLc j.val))
    (st : Nat) (h : st ≤ wctWc j.val - 1) : Label :=
  match st with
  | 0 => .inl (.wct j pos child chain)
  | k + 1 => .inr (.wctF j pos child chain ⟨k, by omega⟩)

/-- Label at step `st` (`0..71`) along an HT WOTS+C hash chain. -/
def htChainLabel (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (chain : Fin 20) (st : Nat) (h : st ≤ 71) : Label :=
  match st with
  | 0 => .inl (.ht l tree leaf chain)
  | k + 1 => .inr (.htF l tree leaf chain ⟨k, by omega⟩)

/-- Site at level `lvl` (`0..9`) and index `idx` inside a WCT Merkle tree. -/
def wctTreeLabel (j : Fin 5) (pos : Fin (2 ^ 43)) (lvl idx : Nat)
    (hl : lvl ≤ 9) (hi : idx < 2 ^ (9 - lvl)) : Site :=
  match lvl with
  | 0 => .wctLeaf j pos ⟨idx, by simpa using hi⟩
  | h + 1 =>
    .wctH j pos ⟨h, by omega⟩
      ⟨idx, by rwa [show 8 - h = 9 - (h + 1) by omega]⟩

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
    (List.finRange (wctLc j.val)).map fun c => wctChainLabel j pos child c (wctWc j.val - 1) le_rfl
  | .wctH j pos h idx =>
    [.inr (wctTreeLabel j pos h.val (2 * idx.val) (by omega)
        (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))),
     .inr (wctTreeLabel j pos h.val (2 * idx.val + 1) (by omega)
        (two_mul_add_one_lt_pow idx.isLt (by omega)))]
  | .forestRoot pos =>
    (List.finRange 5).map fun j => .inr (.wctH j pos ⟨8, by decide⟩ ⟨0, by decide⟩)
  | .htF l tree leaf chain step =>
    [htChainLabel l tree leaf chain step.val (by omega)]
  | .htLeaf l tree leaf =>
    (List.finRange 20).map fun c => htChainLabel l tree leaf c 71 le_rfl
  | .htH l tree h idx =>
    [.inr (htTreeLabel l tree h.val (2 * idx.val) (by omega)
        (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))),
     .inr (htTreeLabel l tree h.val (2 * idx.val + 1) (by omega)
        (two_mul_add_one_lt_pow idx.isLt (by omega)))]

@[simp] theorem parents_length_wctF (j pos child chain step) :
    (parents (.wctF j pos child chain step)).length = 1 := rfl
@[simp] theorem parents_length_wctLeaf (j pos child) :
    (parents (.wctLeaf j pos child)).length = wctLc j.val := by simp [parents]
@[simp] theorem parents_length_wctH (j pos h idx) :
    (parents (.wctH j pos h idx)).length = 2 := rfl
@[simp] theorem parents_length_forestRoot (pos) :
    (parents (.forestRoot pos)).length = 5 := by simp [parents]
@[simp] theorem parents_length_htF (l tree leaf chain step) :
    (parents (.htF l tree leaf chain step)).length = 1 := rfl
@[simp] theorem parents_length_htLeaf (l tree leaf) :
    (parents (.htLeaf l tree leaf)).length = 20 := by simp [parents]
@[simp] theorem parents_length_htH (l tree h idx) :
    (parents (.htH l tree h idx)).length = 2 := rfl

theorem parents_length_le_20 (s : Site) : (parents s).length ≤ 20 := by
  cases s <;> simp
  exact le_trans (wctLc_le_five _) (by decide)

/-- Strict topological depth on the circuit DAG (`u ∈ parents s → labelDepth u < labelDepth (.inr s)`). -/
def labelDepth : Label → Nat
  | .inl _ => 0
  | .inr (.wctF _ _ _ _ step) => step.val + 1
  | .inr (.wctLeaf _ _ _) => 32
  | .inr (.wctH _ _ h _) => 33 + h.val
  | .inr (.forestRoot _) => 42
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
    labelDepth (.inr (wctTreeLabel j pos lvl idx hl hi)) = 32 + lvl := by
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
    rw [labelDepth_wctChainLabel]; simp only [labelDepth]
    have := wctWc_le_32 j.val; omega
  | wctH j pos h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> (rw [labelDepth_wctTreeLabel]; simp [labelDepth])
  | forestRoot pos =>
    simp only [parents, List.mem_map] at hu
    rcases hu with ⟨j, _, rfl⟩
    simp [labelDepth]
  | htF l tree leaf chain step =>
    simp only [parents, List.mem_singleton] at hu
    subst hu
    rw [labelDepth_htChainLabel]; simp [labelDepth]
  | htLeaf l tree leaf =>
    simp only [parents, List.mem_map] at hu
    rcases hu with ⟨c, _, rfl⟩
    rw [labelDepth_htChainLabel]; simp [labelDepth]
  | htH l tree h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> (rw [labelDepth_htTreeLabel]; simp [labelDepth])

@[simp] theorem siteKind_topRootSite : siteKind topRootSite = .b128 := by
  decide

@[simp] theorem siteKind_forestRoot (pos : Fin (2 ^ 43)) : siteKind (.forestRoot pos) = .b256 := rfl

theorem siteKind_honestMsgSite (w : WotsLeaf) : siteKind (honestMsgSite w) = .b256 := by
  unfold honestMsgSite
  split_ifs with h0
  · rfl
  · dsimp only [siteKind]
    have hlt4 : w.l.val - 1 < 4 := by have := w.l.isLt; omega
    have hh : htHeight (w.l.val - 1) - 1 + 1 = htHeight (w.l.val - 1) := by
      have := htHeight_pos (w.l.val - 1); omega
    simp [hh, hlt4]

theorem siteKind_wctTreeLabel (j : Fin 5) (pos : Fin (2 ^ 43)) (lvl idx : Nat)
    (hl : lvl ≤ 9) (hi : idx < 2 ^ (9 - lvl)) :
    siteKind (wctTreeLabel j pos lvl idx hl hi) = if lvl % 2 = 1 then .b129 else .b128 := by
  cases lvl <;> simp [wctTreeLabel, siteKind]

theorem siteKind_htTreeLabel_lt (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (lvl idx : Nat)
    (hl : lvl < htHeight l.val) (hi : idx < 2 ^ (htHeight l.val - lvl)) :
    siteKind (htTreeLabel l tree lvl idx (by omega) hi) = if lvl % 2 = 1 then .b129 else .b128 := by
  cases lvl with
  | zero => simp [htTreeLabel, siteKind]
  | succ k =>
    simp only [htTreeLabel, siteKind]
    rw [if_neg (by omega)]

private theorem siteKind_wctChainLabel_ne_b256 {j pos child ci st hst sPar}
    (heq : wctChainLabel j pos child ci st hst = .inr sPar) : siteKind sPar ≠ .b256 := by
  cases st with
  | zero => simp [wctChainLabel] at heq
  | succ k =>
    simp only [wctChainLabel, Sum.inr.injEq] at heq
    subst heq; simp only [siteKind]; split_ifs <;> decide

private theorem siteKind_htChainLabel_ne_b256 {l tree leaf ci st hst sPar}
    (heq : htChainLabel l tree leaf ci st hst = .inr sPar) : siteKind sPar ≠ .b256 := by
  cases st with
  | zero => simp [htChainLabel] at heq
  | succ k =>
    simp only [htChainLabel, Sum.inr.injEq] at heq
    subst heq; simp only [siteKind]; split_ifs <;> decide

theorem siteKind_parent_ne_b256 (s : Site) {sPar : Site} (hmem : .inr sPar ∈ parents s) :
    siteKind sPar ≠ .b256 := by
  cases s with
  | wctF j pos child ci step =>
    simp only [parents, List.mem_singleton] at hmem
    exact siteKind_wctChainLabel_ne_b256 hmem.symm
  | wctLeaf j pos child =>
    simp only [parents, List.mem_map] at hmem
    rcases hmem with ⟨c, _, heq⟩
    exact siteKind_wctChainLabel_ne_b256 heq
  | wctH j pos h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at hmem
    rcases hmem with rfl | rfl <;> (rw [siteKind_wctTreeLabel]; split_ifs <;> decide)
  | forestRoot pos =>
    simp only [parents, List.mem_map] at hmem
    rcases hmem with ⟨j, _, heq⟩
    injection heq with hEq; subst hEq; simp only [siteKind]; decide
  | htF l tree leaf ci step =>
    simp only [parents, List.mem_singleton] at hmem
    exact siteKind_htChainLabel_ne_b256 hmem.symm
  | htLeaf l tree leaf =>
    simp only [parents, List.mem_map] at hmem
    rcases hmem with ⟨c, _, heq⟩
    exact siteKind_htChainLabel_ne_b256 heq
  | htH l tree h idx =>
    simp only [parents, List.mem_cons, List.not_mem_nil, or_false, Sum.inr.injEq] at hmem
    rcases hmem with rfl | rfl <;> (rw [siteKind_htTreeLabel_lt _ _ _ _ h.isLt]; split_ifs <;> decide)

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
            if hch : idx2 < 20 then
              if hst : step < 71 then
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
            some (.htLeaf ⟨layer, hl⟩ ⟨tree, htr⟩ ⟨idx1, hlf⟩, extractNodes q hiMask 20)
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
          if hch : idx1 < 512 then
            if hci : idx2 < wctLc layer then
              if hst : step < wctWc layer - 1 then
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
          if hch : idx1 < 512 then
            some (.wctLeaf ⟨layer, hj⟩ ⟨tree, hpos⟩ ⟨idx1, hch⟩, extractNodes q hiMask (wctLc layer))
          else none
        else none
      else none
    else if kind = KIND_H_WCT then
      if hj : layer < 5 then
        if hpos : tree < 2 ^ 43 then
          if hh : 1 ≤ idx2 ∧ idx2 ≤ 9 then
            if hidx : idx1 < 2 ^ (8 - (idx2 - 1)) then
              some (.wctH ⟨layer, hj⟩ ⟨tree, hpos⟩ ⟨idx2 - 1, by omega⟩ ⟨idx1, hidx⟩,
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
    ((w0 / 2 ^ 16) % 4096) ((w0 / 2 ^ 28) % 128) ((w0 / 2 ^ 35) % 128) ((w0 / 2 ^ 42) % 2 ^ 20)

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
    (hj : j < 128) (hs : s < 128) (hh : h < 2 ^ 20) :
    let w := (packHdr0 t k l i j s h).toNat
    (w / 2 ^ 8) % 16 = k ∧
    (w / 2 ^ 12) % 16 = l ∧
    (w / 2 ^ 16) % 4096 = i ∧
    (w / 2 ^ 28) % 128 = j ∧
    (w / 2 ^ 35) % 128 = s ∧
    (w / 2 ^ 42) % 2 ^ 20 = h := by
  dsimp only
  have hw : (packHdr0 t k l i j s h).toNat =
      t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 35 + h * 2 ^ 42 := by
    simp only [packHdr0, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hh]
    have hlt : t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 35 + h * 2 ^ 42 < 2 ^ 64 := by
      have hle : t + k * 2 ^ 8 + l * 2 ^ 12 + i * 2 ^ 16 + j * 2 ^ 28 + s * 2 ^ 35 + h * 2 ^ 42 ≤
          255 + 15 * 2 ^ 8 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 127 * 2 ^ 28 + 127 * 2 ^ 35 + (2 ^ 20 - 1) * 2 ^ 42 := by
        gcongr <;> omega
      exact lt_of_le_of_lt hle (by norm_num)
    exact Nat.mod_eq_of_lt hlt
  rw [hw]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem hiMaskOf_lt_20 {ns : List Node} (hlen : ns.length ≤ 20) :
    hiMaskOf ns < 2 ^ 20 := by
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
    have hch128 : chain.val < 128 := lt_of_lt_of_le chain.isLt (le_trans (wctLc_le_five j.val) (by decide))
    have hst128 : step.val < 128 := lt_of_lt_of_le step.isLt (by have := wctWc_le_32 j.val; omega)
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_F_WCT j.val child.val chain.val step.val (hiMaskOf [x])
      (by decide) (by decide) (by omega) (by omega) hch128 hst128 (hiMaskOf_lt_20 (ns := [x]) (by simp))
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
    have hxsLe5 : xs.length ≤ 5 := hlen ▸ wctLc_le_five j.val
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_WCT_LEAF j.val child.val 0 0 (hiMaskOf xs)
      (by decide) (by decide) (by omega) (by omega) (by decide) (by decide) (hiMaskOf_lt_20 (by omega))
    have hns : extractNodes q (hiMaskOf xs) (wctLc j.val) = xs := by
      rw [hsq]
      have h := extractNodes_wireCircuit 2 (by decide) KIND_WCT_LEAF j.val pos.val child.val 0 0 xs (by omega)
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
    have hidx4096 : idx.val < 4096 :=
      lt_of_lt_of_le idx.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 - h.val ≤ 8)) (by decide))
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_H_WCT j.val idx.val (h.val + 1) 0 (hiMaskOf [x0, x1])
      (by decide) (by decide) (by omega) hidx4096 (by omega) (by decide) (hiMaskOf_lt_20 (ns := [x0, x1]) (by simp))
    have hns : extractNodes q (hiMaskOf [x0, x1]) 2 = [x0, x1] := by
      rw [hsq]; exact extractNodes_wireCircuit 1 (by decide) _ _ _ _ _ _ [x0, x1] (by simp)
    unfold frame
    dsimp only at hf ⊢
    rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
    unfold frameFromFields
    have hhRange : 1 ≤ h.val + 1 ∧ h.val + 1 ≤ 9 := by omega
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
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hiMaskOf_lt_20 (by omega))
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
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_F_HT l.val leaf.val chain.val step.val (hiMaskOf [x])
      (by decide) (by decide) (by omega) hlf4096 (by omega) (by omega) (hiMaskOf_lt_20 (ns := [x]) (by simp))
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
    have hf := packHdr0_fields_extract TAG_CIRCUIT KIND_WOTS_LEAF l.val leaf.val 0 0 (hiMaskOf xs)
      (by decide) (by decide) (by omega) hlf4096 (by decide) (by decide) (hiMaskOf_lt_20 (by omega))
    have hns : extractNodes q (hiMaskOf xs) 20 = xs := by
      rw [hsq]
      have h := extractNodes_wireCircuit 6 (by decide) KIND_WOTS_LEAF l.val tree.val leaf.val 0 0 xs (by omega)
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
      (by decide) (by decide) (by omega) hidx4096 hh128 (by decide) (hiMaskOf_lt_20 (ns := [x0, x1]) (by simp))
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
        if hch : leaf < 512 then
          if hp : pair < (wctLc layer + 1) / 2 then
            if q = wirePrf true layer tree leaf pair skSeed then
              let s0 : Seed := .wct ⟨layer, hj⟩ ⟨tree, hpos⟩ ⟨leaf, hch⟩
                ⟨2 * pair, by unfold wctLc WCT_LC_A WCT_LC_B at hp ⊢; split_ifs at hp ⊢ <;> omega⟩
              let s1 : Option Seed :=
                if h1 : 2 * pair + 1 < wctLc layer then
                  some (.wct ⟨layer, hj⟩ ⟨tree, hpos⟩ ⟨leaf, hch⟩ ⟨2 * pair + 1, h1⟩)
                else none
              some (s0, s1)
            else none
          else none
        else none
      else none
    else none
  else if kind = 0 then
    if hl : layer < 5 then
      if htr : tree < 2 ^ htTreeBits layer then
        if hlf : leaf < 2 ^ htHeight layer then
          if hp : pair < 10 then
            if q = wirePrf false layer tree leaf pair skSeed then
              let s0 : Seed := .ht ⟨layer, hl⟩ ⟨tree, htr⟩ ⟨leaf, hlf⟩ ⟨2 * pair, by omega⟩
              let s1 : Seed := .ht ⟨layer, hl⟩ ⟨tree, htr⟩ ⟨leaf, hlf⟩ ⟨2 * pair + 1, by omega⟩
              some (s0, some s1)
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
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (pair : Fin ((wctLc j.val + 1) / 2)) :
    prfFrame skSeed (wirePrf true j.val pos.val child.val pair.val skSeed) =
      some (.wct j pos child ⟨2 * pair.val, by have hp := pair.isLt; unfold wctLc WCT_LC_A WCT_LC_B at hp ⊢; split_ifs at hp ⊢ <;> omega⟩,
            if h1 : 2 * pair.val + 1 < wctLc j.val then some (.wct j pos child ⟨2 * pair.val + 1, h1⟩) else none) := by
  generalize hq_def : wirePrf true j.val pos.val child.val pair.val skSeed = q
  have hw0 : unpackWord q.2 0 =
      packHdr0 TAG_PRF 1 j.val child.val pair.val 0 0 := by
    rw [← hq_def]; exact wirePrf_word0 true _ _ _ _ _
  have hw1 : (unpackWord q.2 1).toNat = pos.val := by
    rw [← hq_def, wirePrf_word1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_trans pos.isLt (by norm_num))
  have hp128 : pair.val < 128 := by have := pair.isLt; have := wctLc_le_five j.val; omega
  have hf := packHdr0_fields_extract TAG_PRF 1 j.val child.val pair.val 0 0
    (by decide) (by decide) (by omega) (by omega) hp128 (by decide) (by decide)
  unfold prfFrame
  dsimp only at hf ⊢
  rw [hw0, hw1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1]
  unfold prfFrameFromFields
  simp only [j.isLt, pos.isLt, child.isLt, pair.isLt, ↓reduceIte, ↓reduceDIte, Fin.eta]
  exact if_pos hq_def.symm

theorem prfFrame_wirePrf_ht (skSeed : BitVec 128)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (pair : Fin 10) :
    prfFrame skSeed (wirePrf false l.val tree.val leaf.val pair.val skSeed) =
      some (.ht l tree leaf ⟨2 * pair.val, by omega⟩,
            some (.ht l tree leaf ⟨2 * pair.val + 1, by omega⟩)) := by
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
  have hf := packHdr0_fields_extract TAG_PRF 0 l.val leaf.val pair.val 0 0
    (by decide) (by decide) (by omega) hlf4096 (by omega) (by decide) (by decide)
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
        by_cases hch : leaf < 512
        · rw [dif_pos hch] at hf
          by_cases hp : pair < (wctLc layer + 1) / 2
          · rw [dif_pos hp] at hf
            by_cases hq : q = wirePrf true layer tree leaf pair skSeed
            · rw [if_pos hq] at hf
              injection hf with hpair
              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              refine ⟨?_, ?_⟩
              · dsimp only [seedPrfQuery]; rw [show 2 * pair / 2 = pair by omega]; exact hq
              · intro s1 hs1
                by_cases h1 : 2 * pair + 1 < wctLc layer
                · rw [dif_pos h1] at hs1
                  injection hs1 with hs1'
                  subst hs1'
                  dsimp only [seedPrfQuery]; rw [show (2 * pair + 1) / 2 = pair by omega]; exact hq
                · rw [dif_neg h1] at hs1; cases hs1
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
            by_cases hp : pair < 10
            · rw [dif_pos hp] at hf
              by_cases hq : q = wirePrf false layer tree leaf pair skSeed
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

/-- Effective 129-bit node value of a non-256b circuit site (`hi = false` for `b128`, full `v.nv s` for `b129`). -/
def siteNode (v : CircuitVals) (s : Site) : Node :=
  if siteKind s = .b128 then seedNode (nodeLo (v.nv s)) else v.nv s

/-- Full 256-bit planted oracle output of circuit site `s`. -/
def siteFull (v : CircuitVals) (s : Site) : BitVec 256 :=
  combineSiteAns (v.nv s) (v.nh s)

/-- 129-bit node value carried on wire label `u`. -/
def labelNode (v : CircuitVals) : Label → Node
  | .inl s => seedNode (v.sv s)
  | .inr s => siteNode v s

/-- Site-width-aware agreement between a 256-bit oracle answer `y` and planted site value `v`. -/
def siteAnsEq (s : Site) (y : BitVec 256) (v : CircuitVals) : Prop :=
  match siteKind s with
  | .b128 => y.extractLsb' 0 128 = nodeLo (v.nv s)
  | .b129 => ansNode y = v.nv s
  | .b256 => y = siteFull v s

theorem seedNode_inj {a b : BitVec 128} (h : seedNode a = seedNode b) : a = b := by
  have := congrArg nodeLo h
  simpa [nodeLo_seedNode] using this

theorem nodeLo_siteNode (v : CircuitVals) (s : Site) : nodeLo (siteNode v s) = nodeLo (v.nv s) := by
  unfold siteNode
  split_ifs
  · exact nodeLo_seedNode _
  · rfl

theorem ansNodeParity_siteFull {s : Site} (hnot256 : siteKind s ≠ .b256) (v : CircuitVals) :
    ansNodeParity (decide (siteKind s = .b129)) (siteFull v s) = siteNode v s := by
  unfold siteFull siteNode
  cases hk : siteKind s with
  | b128 =>
    simp only [reduceCtorEq, decide_false, ↓reduceIte, ansNodeParity, ansNode128]
    rw [← nodeLo_ansNode, ansNode_combineSiteAns]
  | b129 =>
    simp only [decide_true, reduceCtorEq, ↓reduceIte, ansNodeParity, ansNode_combineSiteAns]
  | b256 => exact absurd hk hnot256

theorem ansNodeParity_eq_siteNode_iff {s : Site} {y : BitVec 256} {v : CircuitVals}
    (hnot256 : siteKind s ≠ .b256) :
    ansNodeParity (decide (siteKind s = .b129)) y = siteNode v s ↔ siteAnsEq s y v := by
  unfold siteAnsEq siteNode
  cases hk : siteKind s with
  | b128 =>
    simp only [reduceCtorEq, decide_false, ↓reduceIte, ansNodeParity, ansNode128]
    exact ⟨seedNode_inj, fun h => congrArg seedNode h⟩
  | b129 =>
    simp only [decide_true, reduceCtorEq, ↓reduceIte, ansNodeParity]
  | b256 => exact absurd hk hnot256

theorem siteAnsEq_siteFull (s : Site) (v : CircuitVals) : siteAnsEq s (siteFull v s) v := by
  unfold siteAnsEq siteFull
  cases siteKind s with
  | b128 => rw [← nodeLo_ansNode, ansNode_combineSiteAns]
  | b129 => exact ansNode_combineSiteAns _ _
  | b256 => rfl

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

theorem circuitOverlay_prf_wct_lo (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (pair : Fin ((wctLc j.val + 1) / 2)) :
    (circuitOverlay base skSeed v (wirePrf true j.val pos.val child.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.wct j pos child ⟨2 * pair.val, by have hp := pair.isLt; unfold wctLc WCT_LC_A WCT_LC_B at hp ⊢; split_ifs at hp ⊢ <;> omega⟩) := by
  have hpf := prfFrame_wirePrf_wct skSeed j pos child pair
  by_cases h1 : 2 * pair.val + 1 < wctLc j.val
  · rw [dif_pos h1] at hpf
    rw [circuitOverlay_of_prfFrame_some hpf, extractLo_combinePrfAns]
  · rw [dif_neg h1] at hpf
    rw [circuitOverlay_of_prfFrame_none hpf, extractLo_combinePrfAns]

theorem circuitOverlay_prf_wct_hi (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (pair : Fin ((wctLc j.val + 1) / 2))
    (h1 : 2 * pair.val + 1 < wctLc j.val) :
    (circuitOverlay base skSeed v (wirePrf true j.val pos.val child.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.wct j pos child ⟨2 * pair.val + 1, h1⟩) := by
  have hpf := prfFrame_wirePrf_wct skSeed j pos child pair
  rw [dif_pos h1] at hpf
  rw [circuitOverlay_of_prfFrame_some hpf, extractHi_combinePrfAns]

theorem circuitOverlay_prf_ht (base : Hash) (skSeed : BitVec 128) (v : CircuitVals)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (pair : Fin 10) :
    circuitOverlay base skSeed v (wirePrf false l.val tree.val leaf.val pair.val skSeed) =
      combinePrfAns (v.sv (.ht l tree leaf ⟨2 * pair.val, by omega⟩))
                    (v.sv (.ht l tree leaf ⟨2 * pair.val + 1, by omega⟩)) :=
  circuitOverlay_of_prfFrame_some (prfFrame_wirePrf_ht skSeed l tree leaf pair)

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
  prfWctLo : ∀ (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (pair : Fin ((wctLc j.val + 1) / 2)),
    (h (wirePrf true j.val pos.val child.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.wct j pos child ⟨2 * pair.val, by have hp := pair.isLt; unfold wctLc WCT_LC_A WCT_LC_B at hp ⊢; split_ifs at hp ⊢ <;> omega⟩)
  prfWctHi : ∀ (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (pair : Fin ((wctLc j.val + 1) / 2)) (h1 : 2 * pair.val + 1 < wctLc j.val),
    (h (wirePrf true j.val pos.val child.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.wct j pos child ⟨2 * pair.val + 1, h1⟩)
  prfHtLo : ∀ (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (pair : Fin 10),
    (h (wirePrf false l.val tree.val leaf.val pair.val skSeed)).extractLsb' 0 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val, by omega⟩)
  prfHtHi : ∀ (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (pair : Fin 10),
    (h (wirePrf false l.val tree.val leaf.val pair.val skSeed)).extractLsb' 128 128 =
      v.sv (.ht l tree leaf ⟨2 * pair.val + 1, by omega⟩)
  site : ∀ s : Site, h (canonicalQuery v s) = siteFull v s

theorem circuitOverlay_agrees (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) :
    AgreesOnCircuit (circuitOverlay base skSeed v) skSeed v where
  prfWctLo := circuitOverlay_prf_wct_lo base skSeed v
  prfWctHi := circuitOverlay_prf_wct_hi base skSeed v
  prfHtLo l tree leaf pair := by rw [circuitOverlay_prf_ht, extractLo_combinePrfAns]
  prfHtHi l tree leaf pair := by rw [circuitOverlay_prf_ht, extractHi_combinePrfAns]
  site s := circuitOverlay_canonicalQuery base skSeed v s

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

/-- Canonical saved WCT chain nodes for a step function `vf` on tree `j`. -/
def wctSavedChainsOfFn (v : CircuitVals) (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512)
    (vf : Nat → Nat) : List Node :=
  (List.finRange (wctLc j.val)).map fun ci =>
    labelNode v (wctChainLabel j pos child ci (wctWc j.val - 1 - vf ci.val) (Nat.sub_le _ _))

/-- Canonical saved WCT chain nodes for codeword rank `rank` on tree `j`. -/
def wctSavedChains (v : CircuitVals) (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512)
    (rank : Fin (wctM j.val)) : List Node :=
  wctSavedChainsOfFn v j pos child (wctUnrankFun j.val rank)

/-- Canonical WCT authentication path of length `height` (`≤ 9`) for leaf `child`. -/
def wctAuthPath (v : CircuitVals) (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512)
    (height : Nat) (hh : height ≤ 9) : List Node :=
  (List.finRange height).map fun lvl =>
    siteNode v (wctTreeLabel j pos lvl.val (siblingIdx (child.val / 2 ^ lvl.val))
      (by omega) (siblingIdx_div_pow_lt child.isLt (by omega)))

/-- Canonical 20 saved HT WOTS+C chain nodes for a step function `vf`. -/
def htSavedChainsOfFn (v : CircuitVals) (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (vf : Nat → Nat) : List Node :=
  (List.finRange 20).map fun ci =>
    labelNode v (htChainLabel l tree leaf ci (71 - vf ci.val) (Nat.sub_le _ _))

/-- Canonical 20 saved HT WOTS+C chain nodes for codeword `vHt`. -/
def htSavedChains (v : CircuitVals) (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (vHt : WotsDigits) : List Node :=
  (List.finRange 20).map fun ci =>
    labelNode v (htChainLabel l tree leaf ci (71 - (vHt ci).val) (Nat.sub_le _ _))

/-- Canonical HT authentication path of length `height` (`≤ htHeight l`) for leaf `leaf`. -/
def htAuthPath (v : CircuitVals) (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (height : Nat) (hh : height ≤ htHeight l.val) : List Node :=
  (List.finRange height).map fun lvl =>
    siteNode v (htTreeLabel l tree lvl.val (siblingIdx (leaf.val / 2 ^ lvl.val))
      (by omega) (siblingIdx_div_pow_lt leaf.isLt (by omega)))

/-- Canonical 5 WCT tree roots feeding into `forestRoot pos`. -/
def canonicalWctRoots (v : CircuitVals) (pos : Fin (2 ^ 43)) : List Node :=
  (List.finRange 5).map fun j => siteNode v (.wctH j pos ⟨8, by decide⟩ ⟨0, by decide⟩)

/-- Canonical signature nodes (`wctLc j` chain + 9 auth) for WCT tree `j`. -/
def canonicalWctTreeNodes (v : CircuitVals) (j : Fin 5) (pos : Fin (2 ^ 43))
    (coord : Fin 512 × Fin (wctM j.val)) : List Node :=
  wctSavedChains v j pos coord.1 coord.2 ++ wctAuthPath v j pos coord.1 9 le_rfl

/-- Canonical 68 WCT signature nodes across all 5 trees. -/
def canonicalWctNodes (v : CircuitVals) (pos : Fin (2 ^ 43))
    (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val)) : List Node :=
  (List.finRange 5).flatMap fun j => canonicalWctTreeNodes v j pos (coords j)

/-- Canonical HT signature nodes (20 chain + `htHeight l` auth) for layer `l`. -/
def canonicalHtLayerNodes (v : CircuitVals) (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (vHt : WotsDigits) : List Node :=
  htSavedChains v l tree leaf vHt ++ htAuthPath v l tree leaf (htHeight l.val) le_rfl

/-- Canonical 211-element signature node list for `(v, gd, cws)`. -/
def canonicalSigNodesList (v : CircuitVals) (gd : GoodDigest) (cws : Fin 5 → WotsDigits) : List Node :=
  let pos : Fin (2 ^ 43) := ⟨gd.1.toNat, gd.1.isLt⟩
  canonicalWctNodes v pos gd.2 ++
    (List.finRange 5).flatMap fun l =>
      let w := wotsLeafOfPos l pos
      canonicalHtLayerNodes v l w.tree w.leaf (cws l)

/-- Canonical `Fin TOTAL_NODES → BitVec 128` node-low array for `(v, gd, cws)`. -/
def canonicalSigNodeLo (v : CircuitVals) (gd : GoodDigest) (cws : Fin 5 → WotsDigits) :
    Fin TOTAL_NODES → BitVec 128 :=
  fun k => nodeLo ((canonicalSigNodesList v gd cws).getD k.val 0)

/-- Canonical WCT auth hi-bit list (20 bits). -/
def canonicalWctAuthHi (v : CircuitVals) (pos : Fin (2 ^ 43))
    (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val)) : List Bool :=
  (List.finRange 5).flatMap fun j => packAuthHi (wctAuthPath v j pos (coords j).1 9 le_rfl)

/-- Canonical WCT chain hi-bit list (18 bits). -/
def canonicalWctChainHi (v : CircuitVals) (pos : Fin (2 ^ 43))
    (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val)) : List Bool :=
  (List.finRange 5).flatMap fun j =>
    packChainHi (wctUnrankFun j.val (coords j).2)
      (wctSavedChains v j pos (coords j).1 (coords j).2) (wctHiCap j.val)

/-- Canonical HT auth hi-bit list (20 bits). -/
def canonicalHtAuthHi (v : CircuitVals) (pos : Fin (2 ^ 43)) : List Bool :=
  (List.finRange 5).flatMap fun l =>
    let w := wotsLeafOfPos l pos
    packAuthHi (htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl)

/-- Canonical HT chain hi-bit list (58 bits). -/
def canonicalHtChainHi (v : CircuitVals) (pos : Fin (2 ^ 43)) (cws : Fin 5 → WotsDigits) : List Bool :=
  (List.finRange 5).flatMap fun l =>
    let w := wotsLeafOfPos l pos
    let vf : Nat → Nat := fun ci => if h : ci < HT_L then (cws l ⟨ci, h⟩).val else 0
    packChainHi vf (htSavedChains v l w.tree w.leaf (cws l)) (htHiCap l.val)

/-- Canonical 116-bit hi-bit list for `(v, gd, cws)`. -/
def canonicalSigHiList (v : CircuitVals) (gd : GoodDigest) (cws : Fin 5 → WotsDigits) : List Bool :=
  let pos : Fin (2 ^ 43) := ⟨gd.1.toNat, gd.1.isLt⟩
  canonicalWctAuthHi v pos gd.2 ++ canonicalHtAuthHi v pos ++
    canonicalWctChainHi v pos gd.2 ++ canonicalHtChainHi v pos cws

/-- Canonical `BitVec HI_BITS` high-bit vector for `(v, gd, cws)`. -/
def canonicalSigHiBits (v : CircuitVals) (gd : GoodDigest) (cws : Fin 5 → WotsDigits) : BitVec HI_BITS :=
  bitVecOfFn HI_BITS (fun i => (canonicalSigHiList v gd cws).getD i false)

/-! ### Slice Reconstruction for `nodeLo` and `hiBits` -/

def sliceNodeLo (nodeLoArr : Fin TOTAL_NODES → BitVec 128) (start len : Nat) : List (BitVec 128) :=
  (List.finRange len).map fun i =>
    if h : start + i.val < TOTAL_NODES then nodeLoArr ⟨start + i.val, h⟩ else 0

theorem sliceNodeLo_add (nodeLoArr : Fin TOTAL_NODES → BitVec 128) (start a b : Nat) :
    sliceNodeLo nodeLoArr start (a + b) =
      sliceNodeLo nodeLoArr start a ++ sliceNodeLo nodeLoArr (start + a) b := by
  apply List.ext_getElem
  · simp [sliceNodeLo]
  · intro i h1 h2
    simp only [sliceNodeLo, List.length_map, List.length_finRange] at h1
    by_cases hi : i < a
    · simp [sliceNodeLo, List.getElem_append_left, hi]
    · rw [List.getElem_append_right (by simp [sliceNodeLo]; omega)]
      simp only [sliceNodeLo, List.getElem_map, List.getElem_finRange, List.length_map,
        List.length_finRange, Fin.val_cast]
      have hadd : start + i = start + a + (i - a) := by omega
      simp only [hadd]

theorem map_nodeLo_unpackChains (nodeLoArr : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (sigBase hiBase len : Nat) (vf : Nat → Nat) :
    (unpackChains nodeLoArr hiBits sigBase hiBase len vf).map nodeLo = sliceNodeLo nodeLoArr sigBase len := by
  apply List.ext_getElem
  · simp [unpackChains, sliceNodeLo]
  · intro i h1 h2
    simp only [List.length_map, unpackChains_length] at h1
    simp only [List.getElem_map, unpackChains, sliceNodeLo, List.getElem_range, List.getElem_finRange, Fin.val_cast]
    split_ifs <;> simp [nodeLo_mkNode]

theorem map_nodeLo_unpackAuth (nodeLoArr : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (sigBase authHiBase height : Nat) :
    (unpackAuth nodeLoArr hiBits sigBase authHiBase height).map nodeLo = sliceNodeLo nodeLoArr sigBase height := by
  apply List.ext_getElem
  · simp [unpackAuth, sliceNodeLo]
  · intro i h1 h2
    simp only [List.length_map, unpackAuth_length] at h1
    simp only [List.getElem_map, unpackAuth, sliceNodeLo, List.getElem_range, List.getElem_finRange, Fin.val_cast]
    split_ifs <;> simp [nodeLo_mkNode]

def sliceHiBits (hiBits : BitVec HI_BITS) (start len : Nat) : List Bool :=
  (List.finRange len).map fun i => hiBits.getLsbD (start + i.val)

theorem sliceHiBits_add (hiBits : BitVec HI_BITS) (start a b : Nat) :
    sliceHiBits hiBits start (a + b) = sliceHiBits hiBits start a ++ sliceHiBits hiBits (start + a) b := by
  apply List.ext_getElem
  · simp [sliceHiBits]
  · intro i h1 h2
    simp only [sliceHiBits, List.length_map, List.length_finRange] at h1
    by_cases hi : i < a
    · simp [sliceHiBits, List.getElem_append_left, hi]
    · rw [List.getElem_append_right (by simp [sliceHiBits]; omega)]
      simp only [sliceHiBits, List.getElem_map, List.getElem_finRange, List.length_map,
        List.length_finRange, Fin.val_cast]
      have hadd : start + i = start + a + (i - a) := by omega
      simp only [hadd]

theorem sliceHiBits_eq_packAuthHi (nodeLoArr : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (sigBase authHiBase height : Nat) (auth : List Node)
    (h8 : 8 ≤ height) (hb : sigBase + height ≤ TOTAL_NODES)
    (heq : unpackAuth nodeLoArr hiBits sigBase authHiBase height = auth) :
    sliceHiBits hiBits authHiBase 4 = packAuthHi auth := by
  apply List.ext_getElem
  · simp [sliceHiBits, packAuthHi_length]
  · intro t h1 h2
    simp only [sliceHiBits, List.length_map, List.length_finRange] at h1
    simp only [sliceHiBits, List.getElem_map, List.getElem_finRange]
    have hget : (packAuthHi auth)[t]'h2 = (packAuthHi auth).getD t false := by
      simp [List.getD_eq_getElem?_getD, h2]
    rw [hget, packAuthHi_getD auth h1]
    have hidx : 2 * t + 1 < height := by omega
    have hlen : auth.length = height := by rw [← heq, unpackAuth_length]
    have hg := congrArg (fun l : List Node => nodeHi (l.getD (2 * t + 1) 0)) heq
    have hgetA : (unpackAuth nodeLoArr hiBits sigBase authHiBase height).getD (2 * t + 1) 0 =
        (unpackAuth nodeLoArr hiBits sigBase authHiBase height)[2 * t + 1]'(by rw [unpackAuth_length]; exact hidx) := by
      simp [List.getD_eq_getElem?_getD, unpackAuth_length, hidx]
    rw [hgetA, unpackAuth_getElem nodeLoArr hiBits sigBase authHiBase height hidx (by omega)] at hg
    simp only [nodeHi_mkNode, show (2 * t + 1) % 2 = 1 by omega, ↓reduceIte,
      show (2 * t + 1) / 2 = t by omega] at hg
    exact hg

theorem sliceHiBits_eq_packChainHi (nodeLoArr : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (sigBase hiBase len hiCap : Nat) (vf : Nat → Nat) (chains : List Node)
    (hb : sigBase + len ≤ TOTAL_NODES) (hle : oddPrefix vf len ≤ hiCap)
    (hzero : checkHiZero hiBits hiBase (oddPrefix vf len) hiCap = true)
    (heq : unpackChains nodeLoArr hiBits sigBase hiBase len vf = chains) :
    sliceHiBits hiBits hiBase hiCap = packChainHi vf chains hiCap := by
  have hlen : chains.length = len := by rw [← heq, unpackChains_length]
  apply List.ext_getElem
  · rw [packChainHi_length vf chains hiCap (hlen ▸ hle)]; simp [sliceHiBits]
  · intro k h1 h2
    simp only [sliceHiBits, List.length_map, List.length_finRange] at h1
    simp only [sliceHiBits, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    have hget : (packChainHi vf chains hiCap)[k]'h2 = (packChainHi vf chains hiCap).getD k false := by
      simp [List.getD_eq_getElem?_getD, h2]
    rw [hget]
    by_cases hk : k < oddPrefix vf len
    · obtain ⟨ci, hci, hev, hpref⟩ := exists_oddPrefix_eq vf len k hk
      rw [← hpref, packChainHi_getD_even vf chains hiCap (hlen.symm ▸ hci) hev]
      have hg := congrArg (fun l : List Node => nodeHi (l.getD ci 0)) heq
      have hgetC : (unpackChains nodeLoArr hiBits sigBase hiBase len vf).getD ci 0 =
          (unpackChains nodeLoArr hiBits sigBase hiBase len vf)[ci]'(by rw [unpackChains_length]; exact hci) := by
        simp [List.getD_eq_getElem?_getD, unpackChains_length, hci]
      rw [hgetC, unpackChains_getElem nodeLoArr hiBits sigBase hiBase len vf hci (by omega)] at hg
      simp only [nodeHi_mkNode, hev, ↓reduceIte] at hg
      exact hg
    · rw [packChainHi_getD_unused vf chains hiCap (by rw [hlen]; omega) h1]
      exact (checkHiZero_iff hiBits hiBase (oddPrefix vf len) hiCap).mp hzero k (by omega) h1

theorem canonicalSig_eq_of_unpacked (v : CircuitVals) (gd : GoodDigest) (cws : Fin 5 → WotsDigits)
    (nodeLoArr : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (hwctZero : ∀ j : Fin 5,
      checkHiZero hiBits (wctChainHiBase j.val)
        (oddPrefix (wctUnrankFun j.val (gd.2 j).2) (wctLc j.val)) (wctHiCap j.val) = true)
    (hwctCh : ∀ j : Fin 5,
      unpackChains nodeLoArr hiBits (wctSigBase j.val) (wctChainHiBase j.val) (wctLc j.val)
        (wctUnrankFun j.val (gd.2 j).2) =
        wctSavedChains v j ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 j).1 (gd.2 j).2)
    (hwctAuth : ∀ j : Fin 5,
      unpackAuth nodeLoArr hiBits (wctSigBase j.val + wctLc j.val) (wctAuthHiBase j.val) WCT_HC =
        wctAuthPath v j ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 j).1 9 le_rfl)
    (hhtZero : ∀ l : Fin 5,
      checkHiZero hiBits (htChainHiBase l.val)
        (oddPrefix (fun ci => if h : ci < HT_L then (cws l ⟨ci, h⟩).val else 0) HT_L) (htHiCap l.val) = true)
    (hhtCh : ∀ l : Fin 5,
      let w := wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩
      unpackChains nodeLoArr hiBits (htSigBase l.val) (htChainHiBase l.val) HT_L
        (fun ci => if h : ci < HT_L then (cws l ⟨ci, h⟩).val else 0) =
        htSavedChains v l w.tree w.leaf (cws l))
    (hhtAuth : ∀ l : Fin 5,
      let w := wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩
      unpackAuth nodeLoArr hiBits (htSigBase l.val + HT_L) (htAuthHiBase l.val) (htHeight l.val) =
        htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl)
    (hhtOdd : ∀ l : Fin 5,
      oddPrefix (fun ci => if h : ci < HT_L then (cws l ⟨ci, h⟩).val else 0) HT_L ≤ htHiCap l.val) :
    nodeLoArr = canonicalSigNodeLo v gd cws ∧ hiBits = canonicalSigHiBits v gd cws := by
  have hfin5 : List.finRange 5 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
  constructor
  · have hlist : sliceNodeLo nodeLoArr 0 TOTAL_NODES = (canonicalSigNodesList v gd cws).map nodeLo := by
      have hsplit : sliceNodeLo nodeLoArr 0 TOTAL_NODES =
          (sliceNodeLo nodeLoArr (wctSigBase 0) (wctLc 0) ++ sliceNodeLo nodeLoArr (wctSigBase 0 + wctLc 0) WCT_HC) ++
          (sliceNodeLo nodeLoArr (wctSigBase 1) (wctLc 1) ++ sliceNodeLo nodeLoArr (wctSigBase 1 + wctLc 1) WCT_HC) ++
          (sliceNodeLo nodeLoArr (wctSigBase 2) (wctLc 2) ++ sliceNodeLo nodeLoArr (wctSigBase 2 + wctLc 2) WCT_HC) ++
          (sliceNodeLo nodeLoArr (wctSigBase 3) (wctLc 3) ++ sliceNodeLo nodeLoArr (wctSigBase 3 + wctLc 3) WCT_HC) ++
          (sliceNodeLo nodeLoArr (wctSigBase 4) (wctLc 4) ++ sliceNodeLo nodeLoArr (wctSigBase 4 + wctLc 4) WCT_HC) ++
          (sliceNodeLo nodeLoArr (htSigBase 0) HT_L ++ sliceNodeLo nodeLoArr (htSigBase 0 + HT_L) (htHeight 0)) ++
          (sliceNodeLo nodeLoArr (htSigBase 1) HT_L ++ sliceNodeLo nodeLoArr (htSigBase 1 + HT_L) (htHeight 1)) ++
          (sliceNodeLo nodeLoArr (htSigBase 2) HT_L ++ sliceNodeLo nodeLoArr (htSigBase 2 + HT_L) (htHeight 2)) ++
          (sliceNodeLo nodeLoArr (htSigBase 3) HT_L ++ sliceNodeLo nodeLoArr (htSigBase 3 + HT_L) (htHeight 3)) ++
          (sliceNodeLo nodeLoArr (htSigBase 4) HT_L ++ sliceNodeLo nodeLoArr (htSigBase 4 + HT_L) (htHeight 4)) := by
        have s0 := sliceNodeLo_add nodeLoArr 0 4 207
        have s1 := sliceNodeLo_add nodeLoArr 4 9 198
        have s2 := sliceNodeLo_add nodeLoArr 13 4 194
        have s3 := sliceNodeLo_add nodeLoArr 17 9 185
        have s4 := sliceNodeLo_add nodeLoArr 26 5 180
        have s5 := sliceNodeLo_add nodeLoArr 31 9 171
        have s6 := sliceNodeLo_add nodeLoArr 40 5 166
        have s7 := sliceNodeLo_add nodeLoArr 45 9 157
        have s8 := sliceNodeLo_add nodeLoArr 54 5 152
        have s9 := sliceNodeLo_add nodeLoArr 59 9 143
        have s10 := sliceNodeLo_add nodeLoArr 68 20 123
        have s11 := sliceNodeLo_add nodeLoArr 88 9 114
        have s12 := sliceNodeLo_add nodeLoArr 97 20 94
        have s13 := sliceNodeLo_add nodeLoArr 117 9 85
        have s14 := sliceNodeLo_add nodeLoArr 126 20 65
        have s15 := sliceNodeLo_add nodeLoArr 146 9 56
        have s16 := sliceNodeLo_add nodeLoArr 155 20 36
        have s17 := sliceNodeLo_add nodeLoArr 175 8 28
        have s18 := sliceNodeLo_add nodeLoArr 183 20 8
        change sliceNodeLo nodeLoArr 0 (4 + 207) =
          (sliceNodeLo nodeLoArr 0 4 ++ sliceNodeLo nodeLoArr 4 9) ++
          (sliceNodeLo nodeLoArr 13 4 ++ sliceNodeLo nodeLoArr 17 9) ++
          (sliceNodeLo nodeLoArr 26 5 ++ sliceNodeLo nodeLoArr 31 9) ++
          (sliceNodeLo nodeLoArr 40 5 ++ sliceNodeLo nodeLoArr 45 9) ++
          (sliceNodeLo nodeLoArr 54 5 ++ sliceNodeLo nodeLoArr 59 9) ++
          (sliceNodeLo nodeLoArr 68 20 ++ sliceNodeLo nodeLoArr 88 9) ++
          (sliceNodeLo nodeLoArr 97 20 ++ sliceNodeLo nodeLoArr 117 9) ++
          (sliceNodeLo nodeLoArr 126 20 ++ sliceNodeLo nodeLoArr 146 9) ++
          (sliceNodeLo nodeLoArr 155 20 ++ sliceNodeLo nodeLoArr 175 8) ++
          (sliceNodeLo nodeLoArr 183 20 ++ sliceNodeLo nodeLoArr 203 8)
        rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
        simp only [List.append_assoc]
      rw [hsplit]
      unfold canonicalSigNodesList canonicalWctNodes canonicalWctTreeNodes canonicalHtLayerNodes
      dsimp only
      rw [hfin5]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
      have wc : ∀ j : Fin 5, sliceNodeLo nodeLoArr (wctSigBase j.val) (wctLc j.val) =
          (wctSavedChains v j ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 j).1 (gd.2 j).2).map nodeLo := fun j => by
        rw [← map_nodeLo_unpackChains nodeLoArr hiBits _ (wctChainHiBase j.val) _ (wctUnrankFun j.val (gd.2 j).2),
            hwctCh j]
      have wa : ∀ j : Fin 5, sliceNodeLo nodeLoArr (wctSigBase j.val + wctLc j.val) WCT_HC =
          (wctAuthPath v j ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 j).1 9 le_rfl).map nodeLo := fun j => by
        rw [← map_nodeLo_unpackAuth nodeLoArr hiBits _ (wctAuthHiBase j.val), hwctAuth j]
      have hc : ∀ l : Fin 5, sliceNodeLo nodeLoArr (htSigBase l.val) HT_L =
          (htSavedChains v l (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩).tree
            (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩).leaf (cws l)).map nodeLo := fun l => by
        rw [← map_nodeLo_unpackChains nodeLoArr hiBits _ (htChainHiBase l.val) _ _, hhtCh l]
      have ha : ∀ l : Fin 5, sliceNodeLo nodeLoArr (htSigBase l.val + HT_L) (htHeight l.val) =
          (htAuthPath v l (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩).tree
            (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩).leaf (htHeight l.val) le_rfl).map nodeLo := fun l => by
        rw [← map_nodeLo_unpackAuth nodeLoArr hiBits _ (htAuthHiBase l.val), hhtAuth l]
      rw [wc ⟨0, by decide⟩, wa ⟨0, by decide⟩, wc ⟨1, by decide⟩, wa ⟨1, by decide⟩,
          wc ⟨2, by decide⟩, wa ⟨2, by decide⟩, wc ⟨3, by decide⟩, wa ⟨3, by decide⟩,
          wc ⟨4, by decide⟩, wa ⟨4, by decide⟩,
          hc ⟨0, by decide⟩, ha ⟨0, by decide⟩, hc ⟨1, by decide⟩, ha ⟨1, by decide⟩,
          hc ⟨2, by decide⟩, ha ⟨2, by decide⟩, hc ⟨3, by decide⟩, ha ⟨3, by decide⟩,
          hc ⟨4, by decide⟩, ha ⟨4, by decide⟩]
      simp only [List.append_assoc]
    funext k
    have hlen : (canonicalSigNodesList v gd cws).length = TOTAL_NODES := by
      have h := congrArg List.length hlist
      simp only [sliceNodeLo, List.length_map, List.length_finRange] at h
      exact h.symm
    have hg := congrArg (fun l : List (BitVec 128) => l[k.val]?) hlist
    simp only [sliceNodeLo, List.getElem?_map,
      List.getElem?_eq_getElem (by simp : k.val < (List.finRange TOTAL_NODES).length),
      List.getElem_finRange, Fin.val_cast, Nat.zero_add, k.isLt, ↓reduceDIte, Fin.eta, Option.map_some] at hg
    rw [List.getElem?_eq_getElem (by omega : k.val < (canonicalSigNodesList v gd cws).length),
        Option.map_some, Option.some.injEq] at hg
    simpa [canonicalSigNodeLo, List.getD_eq_getElem?_getD, hlen, k.isLt] using hg
  · have hlist : sliceHiBits hiBits 0 HI_BITS = canonicalSigHiList v gd cws := by
      have hsplit : sliceHiBits hiBits 0 HI_BITS =
          (sliceHiBits hiBits (wctAuthHiBase 0) 4 ++ sliceHiBits hiBits (wctAuthHiBase 1) 4 ++
            sliceHiBits hiBits (wctAuthHiBase 2) 4 ++ sliceHiBits hiBits (wctAuthHiBase 3) 4 ++
            sliceHiBits hiBits (wctAuthHiBase 4) 4) ++
          (sliceHiBits hiBits (htAuthHiBase 0) 4 ++ sliceHiBits hiBits (htAuthHiBase 1) 4 ++
            sliceHiBits hiBits (htAuthHiBase 2) 4 ++ sliceHiBits hiBits (htAuthHiBase 3) 4 ++
            sliceHiBits hiBits (htAuthHiBase 4) 4) ++
          (sliceHiBits hiBits (wctChainHiBase 0) (wctHiCap 0) ++ sliceHiBits hiBits (wctChainHiBase 1) (wctHiCap 1) ++
            sliceHiBits hiBits (wctChainHiBase 2) (wctHiCap 2) ++ sliceHiBits hiBits (wctChainHiBase 3) (wctHiCap 3) ++
            sliceHiBits hiBits (wctChainHiBase 4) (wctHiCap 4)) ++
          (sliceHiBits hiBits (htChainHiBase 0) (htHiCap 0) ++ sliceHiBits hiBits (htChainHiBase 1) (htHiCap 1) ++
            sliceHiBits hiBits (htChainHiBase 2) (htHiCap 2) ++ sliceHiBits hiBits (htChainHiBase 3) (htHiCap 3) ++
            sliceHiBits hiBits (htChainHiBase 4) (htHiCap 4)) := by
        have s0 := sliceHiBits_add hiBits 0 4 112
        have s1 := sliceHiBits_add hiBits 4 4 108
        have s2 := sliceHiBits_add hiBits 8 4 104
        have s3 := sliceHiBits_add hiBits 12 4 100
        have s4 := sliceHiBits_add hiBits 16 4 96
        have s5 := sliceHiBits_add hiBits 20 4 92
        have s6 := sliceHiBits_add hiBits 24 4 88
        have s7 := sliceHiBits_add hiBits 28 4 84
        have s8 := sliceHiBits_add hiBits 32 4 80
        have s9 := sliceHiBits_add hiBits 36 4 76
        have s10 := sliceHiBits_add hiBits 40 3 73
        have s11 := sliceHiBits_add hiBits 43 3 70
        have s12 := sliceHiBits_add hiBits 46 4 66
        have s13 := sliceHiBits_add hiBits 50 4 62
        have s14 := sliceHiBits_add hiBits 54 4 58
        have s15 := sliceHiBits_add hiBits 58 12 46
        have s16 := sliceHiBits_add hiBits 70 12 34
        have s17 := sliceHiBits_add hiBits 82 12 22
        have s18 := sliceHiBits_add hiBits 94 11 11
        change sliceHiBits hiBits 0 (4 + 112) =
          (sliceHiBits hiBits 0 4 ++ sliceHiBits hiBits 4 4 ++ sliceHiBits hiBits 8 4 ++
            sliceHiBits hiBits 12 4 ++ sliceHiBits hiBits 16 4) ++
          (sliceHiBits hiBits 20 4 ++ sliceHiBits hiBits 24 4 ++ sliceHiBits hiBits 28 4 ++
            sliceHiBits hiBits 32 4 ++ sliceHiBits hiBits 36 4) ++
          (sliceHiBits hiBits 40 3 ++ sliceHiBits hiBits 43 3 ++ sliceHiBits hiBits 46 4 ++
            sliceHiBits hiBits 50 4 ++ sliceHiBits hiBits 54 4) ++
          (sliceHiBits hiBits 58 12 ++ sliceHiBits hiBits 70 12 ++ sliceHiBits hiBits 82 12 ++
            sliceHiBits hiBits 94 11 ++ sliceHiBits hiBits 105 11)
        rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18]
        simp only [List.append_assoc]
      rw [hsplit]
      unfold canonicalSigHiList canonicalWctAuthHi canonicalHtAuthHi canonicalWctChainHi canonicalHtChainHi
      dsimp only
      rw [hfin5]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have wa : ∀ j : Fin 5, sliceHiBits hiBits (wctAuthHiBase j.val) 4 =
          packAuthHi (wctAuthPath v j ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 j).1 9 le_rfl) := fun j =>
        sliceHiBits_eq_packAuthHi nodeLoArr hiBits (wctSigBase j.val + wctLc j.val) (wctAuthHiBase j.val) WCT_HC _
          (by decide)
          (by fin_cases j <;> decide)
          (hwctAuth j)
      have ha : ∀ l : Fin 5, sliceHiBits hiBits (htAuthHiBase l.val) 4 =
          packAuthHi (htAuthPath v l (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩).tree
            (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩).leaf (htHeight l.val) le_rfl) := fun l =>
        sliceHiBits_eq_packAuthHi nodeLoArr hiBits (htSigBase l.val + HT_L) (htAuthHiBase l.val) (htHeight l.val) _
          (htHeight_ge_eight l.val)
          (by fin_cases l <;> decide)
          (hhtAuth l)
      have wc : ∀ j : Fin 5, sliceHiBits hiBits (wctChainHiBase j.val) (wctHiCap j.val) =
          packChainHi (wctUnrankFun j.val (gd.2 j).2)
            (wctSavedChains v j ⟨gd.1.toNat, gd.1.isLt⟩ (gd.2 j).1 (gd.2 j).2) (wctHiCap j.val) := fun j =>
        sliceHiBits_eq_packChainHi nodeLoArr hiBits (wctSigBase j.val) (wctChainHiBase j.val) (wctLc j.val)
          (wctHiCap j.val) (wctUnrankFun j.val (gd.2 j).2) _
          (by fin_cases j <;> decide)
          (wctUnrankFun_odd_le j.val (gd.2 j).2)
          (hwctZero j) (hwctCh j)
      have hc : ∀ l : Fin 5, sliceHiBits hiBits (htChainHiBase l.val) (htHiCap l.val) =
          packChainHi (fun ci => if h : ci < HT_L then (cws l ⟨ci, h⟩).val else 0)
            (htSavedChains v l (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩).tree
              (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩).leaf (cws l)) (htHiCap l.val) := fun l =>
        sliceHiBits_eq_packChainHi nodeLoArr hiBits (htSigBase l.val) (htChainHiBase l.val) HT_L
          (htHiCap l.val) _ _
          (by fin_cases l <;> decide)
          (hhtOdd l) (hhtZero l) (hhtCh l)
      rw [wa ⟨0, by decide⟩, wa ⟨1, by decide⟩, wa ⟨2, by decide⟩, wa ⟨3, by decide⟩, wa ⟨4, by decide⟩,
          ha ⟨0, by decide⟩, ha ⟨1, by decide⟩, ha ⟨2, by decide⟩, ha ⟨3, by decide⟩, ha ⟨4, by decide⟩,
          wc ⟨0, by decide⟩, wc ⟨1, by decide⟩, wc ⟨2, by decide⟩, wc ⟨3, by decide⟩, wc ⟨4, by decide⟩,
          hc ⟨0, by decide⟩, hc ⟨1, by decide⟩, hc ⟨2, by decide⟩, hc ⟨3, by decide⟩, hc ⟨4, by decide⟩]
      simp only [List.append_assoc]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [canonicalSigHiBits, getLsbD_bitVecOfFn HI_BITS _ i hi]
    have hg := congrArg (fun l : List Bool => l.getD i false) hlist
    simpa [sliceHiBits, List.getD_eq_getElem?_getD, hi] using hg

/-! ### Canonical Query Equalities -/

private theorem canonicalQuery_wctF (v : CircuitVals)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (ci : Fin (wctLc j.val)) (step : Fin (wctWc j.val - 1)) :
    canonicalQuery v (.wctF j pos child ci step) =
      wireF true j.val pos.val child.val ci.val step.val
        (labelNode v (wctChainLabel j pos child ci step.val (by omega))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil, List.getD_cons_zero]

private theorem canonicalQuery_htF (v : CircuitVals)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (ci : Fin 20) (step : Fin 71) :
    canonicalQuery v (.htF l tree leaf ci step) =
      wireF false l.val tree.val leaf.val ci.val step.val
        (labelNode v (htChainLabel l tree leaf ci step.val (by omega))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil, List.getD_cons_zero]

private theorem canonicalQuery_wctH (v : CircuitVals)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (h : Fin 9) (idx : Fin (2 ^ (8 - h.val))) :
    canonicalQuery v (.wctH j pos h idx) =
      wireH true j.val pos.val idx.val (h.val + 1)
        (siteNode v (wctTreeLabel j pos h.val (2 * idx.val) (by omega)
          (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))))
        (siteNode v (wctTreeLabel j pos h.val (2 * idx.val + 1) (by omega)
          (two_mul_add_one_lt_pow idx.isLt (by omega)))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil, labelNode,
    List.getD_cons_zero, List.getD_cons_succ]

private theorem canonicalQuery_htH (v : CircuitVals)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (h : Fin (htHeight l.val))
    (idx : Fin (2 ^ (htHeight l.val - 1 - h.val))) :
    canonicalQuery v (.htH l tree h idx) =
      wireH false l.val tree.val idx.val (h.val + 1)
        (siteNode v (htTreeLabel l tree h.val (2 * idx.val) (by omega)
          (Nat.lt_of_succ_lt (two_mul_add_one_lt_pow idx.isLt (by omega)))))
        (siteNode v (htTreeLabel l tree h.val (2 * idx.val + 1) (by omega)
          (two_mul_add_one_lt_pow idx.isLt (by omega)))) := by
  simp only [canonicalQuery, siteQuery, parents, List.map_cons, List.map_nil, labelNode,
    List.getD_cons_zero, List.getD_cons_succ]

/-! ### Honest Evaluation Theorems under `AgreesOnCircuit` -/

theorem eval_chainM_wct_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (ci : Fin (wctLc j.val)) :
    ∀ steps start (hle : start + steps ≤ wctWc j.val - 1),
      evalWithAnswerFn h (chainM true j.val pos.val child.val ci.val start steps
        (labelNode v (wctChainLabel j pos child ci start (by omega)))) =
      labelNode v (wctChainLabel j pos child ci (start + steps) hle) := by
  intro steps
  induction steps with
  | zero => intro start _; simp only [chainM, evalWithAnswerFn_pure, Nat.add_zero]
  | succ steps ih =>
    intro start hle
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hstep : ansNodeParity ((start + 1) % 2 == 1)
        (h (wireF true j.val pos.val child.val ci.val start
          (labelNode v (wctChainLabel j pos child ci start (by omega))))) =
        labelNode v (wctChainLabel j pos child ci (start + 1) (by omega)) := by
      let s : Site := .wctF j pos child ci ⟨start, by omega⟩
      rw [← canonicalQuery_wctF v j pos child ci ⟨start, by omega⟩, hag.site s]
      have hnot : siteKind s ≠ .b256 := by simp only [s, siteKind]; split_ifs <;> decide
      have hpar : ((start + 1) % 2 == 1) = decide (siteKind s = .b129) := by
        simp only [s, siteKind]; by_cases hp : (start + 1) % 2 = 1 <;> simp [hp]
      rw [hpar, ansNodeParity_siteFull hnot v]
      rfl
    rw [hstep]
    have hih := ih (start + 1) (by omega)
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    rw [hih]; simp only [hadd]

theorem eval_chainM_ht_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin 20) :
    ∀ steps start (hle : start + steps ≤ 71),
      evalWithAnswerFn h (chainM false l.val tree.val leaf.val ci.val start steps
        (labelNode v (htChainLabel l tree leaf ci start (by omega)))) =
      labelNode v (htChainLabel l tree leaf ci (start + steps) hle) := by
  intro steps
  induction steps with
  | zero => intro start _; simp only [chainM, evalWithAnswerFn_pure, Nat.add_zero]
  | succ steps ih =>
    intro start hle
    simp only [chainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hstep : ansNodeParity ((start + 1) % 2 == 1)
        (h (wireF false l.val tree.val leaf.val ci.val start
          (labelNode v (htChainLabel l tree leaf ci start (by omega))))) =
        labelNode v (htChainLabel l tree leaf ci (start + 1) (by omega)) := by
      let s : Site := .htF l tree leaf ci ⟨start, by omega⟩
      rw [← canonicalQuery_htF v l tree leaf ci ⟨start, by omega⟩, hag.site s]
      have hnot : siteKind s ≠ .b256 := by simp only [s, siteKind]; split_ifs <;> decide
      have hpar : ((start + 1) % 2 == 1) = decide (siteKind s = .b129) := by
        simp only [s, siteKind]; by_cases hp : (start + 1) % 2 = 1 <;> simp [hp]
      rw [hpar, ansNodeParity_siteFull hnot v]
      rfl
    rw [hstep]
    have hih := ih (start + 1) (by omega)
    have hadd : start + 1 + steps = start + (steps + 1) := by omega
    rw [hih]; simp only [hadd]

/-- Validity of optional save-step function `saveV` for WCT (`isWct = true`) or HT (`isWct = false`). -/
def validSaveV (isWct : Bool) (layer : Nat) (saveV : Option (Nat → Nat)) : Prop :=
  match saveV with
  | none => True
  | some vf => ∀ ci < treeL isWct layer, vf ci ≤ treeMaxStep isWct layer

private theorem eval_chainWithSave_wct_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (ci : Fin (wctLc j.val))
    (saveV : Option (Nat → Nat)) (hsv : validSaveV true j.val saveV) :
    evalWithAnswerFn h (chainWithSave true j.val pos.val child.val ci.val (wctWc j.val - 1) saveV
      (seedNode (v.sv (.wct j pos child ci)))) =
    (labelNode v (wctChainLabel j pos child ci (wctWc j.val - 1) le_rfl),
     match saveV with
     | none => none
     | some vf => some (labelNode v (wctChainLabel j pos child ci (wctWc j.val - 1 - vf ci.val) (Nat.sub_le _ _)))) := by
  cases saveV with
  | none =>
    simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hc := eval_chainM_wct_honest hag j pos child ci (wctWc j.val - 1) 0 (by omega)
    simp only [Nat.zero_add] at hc
    simpa [wctChainLabel, labelNode] using hc
  | some vf =>
    have hle : vf ci.val ≤ wctWc j.val - 1 := by
      simpa [treeL, treeMaxStep] using hsv ci.val (by simp [treeL])
    simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have h1 : evalWithAnswerFn h (chainM true j.val pos.val child.val ci.val 0 (wctWc j.val - 1 - vf ci.val)
        (seedNode (v.sv (.wct j pos child ci)))) =
        labelNode v (wctChainLabel j pos child ci (wctWc j.val - 1 - vf ci.val) (Nat.sub_le _ _)) := by
      have hc := eval_chainM_wct_honest hag j pos child ci (wctWc j.val - 1 - vf ci.val) 0 (by omega)
      simp only [Nat.zero_add] at hc
      exact hc
    have h2 : evalWithAnswerFn h (chainM true j.val pos.val child.val ci.val (wctWc j.val - 1 - vf ci.val) (vf ci.val)
        (labelNode v (wctChainLabel j pos child ci (wctWc j.val - 1 - vf ci.val) (Nat.sub_le _ _)))) =
        labelNode v (wctChainLabel j pos child ci (wctWc j.val - 1) le_rfl) := by
      have hc := eval_chainM_wct_honest hag j pos child ci (vf ci.val) (wctWc j.val - 1 - vf ci.val) (by omega)
      have hadd : wctWc j.val - 1 - vf ci.val + vf ci.val = wctWc j.val - 1 := by omega
      simpa only [hadd] using hc
    rw [h1, h2]

private theorem eval_chainWithSave_ht_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin 20)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV false l.val saveV) :
    evalWithAnswerFn h (chainWithSave false l.val tree.val leaf.val ci.val 71 saveV
      (seedNode (v.sv (.ht l tree leaf ci)))) =
    (labelNode v (htChainLabel l tree leaf ci 71 le_rfl),
     match saveV with
     | none => none
     | some vf => some (labelNode v (htChainLabel l tree leaf ci (71 - vf ci.val) (Nat.sub_le _ _)))) := by
  cases saveV with
  | none =>
    simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hc := eval_chainM_ht_honest hag l tree leaf ci 71 0 (by decide)
    simpa [htChainLabel, labelNode] using hc
  | some vf =>
    have hle : vf ci.val ≤ 71 := by
      simpa [treeL, treeMaxStep, HT_W] using hsv ci.val (by simp [treeL, HT_L])
    simp only [chainWithSave, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have h1 : evalWithAnswerFn h (chainM false l.val tree.val leaf.val ci.val 0 (71 - vf ci.val)
        (seedNode (v.sv (.ht l tree leaf ci)))) =
        labelNode v (htChainLabel l tree leaf ci (71 - vf ci.val) (Nat.sub_le _ _)) := by
      have hc := eval_chainM_ht_honest hag l tree leaf ci (71 - vf ci.val) 0 (by omega)
      simp only [Nat.zero_add] at hc
      exact hc
    have h2 : evalWithAnswerFn h (chainM false l.val tree.val leaf.val ci.val (71 - vf ci.val) (vf ci.val)
        (labelNode v (htChainLabel l tree leaf ci (71 - vf ci.val) (Nat.sub_le _ _)))) =
        labelNode v (htChainLabel l tree leaf ci 71 le_rfl) := by
      have hc := eval_chainM_ht_honest hag l tree leaf ci (vf ci.val) (71 - vf ci.val) (by omega)
      have hadd : 71 - vf ci.val + vf ci.val = 71 := by omega
      simpa only [hadd] using hc
    rw [h1, h2]

theorem eval_leafM_wct_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV true j.val saveV) :
    evalWithAnswerFn h (leafM true skSeed j.val pos.val child.val saveV) =
      (siteFull v (.wctLeaf j pos child),
       saveV.elim [] (wctSavedChainsOfFn v j pos child)) := by
  let L := wctLc j.val
  let maxS := wctWc j.val - 1
  let numP := (L + 1) / 2
  have hgo : ∀ (rem pair : Nat) (hpr : pair + rem = numP) (ends saved : List Node),
      ends = ((List.finRange (min L (2 * pair))).map fun ci =>
        labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ maxS le_rfl)).reverse →
      saved = (match saveV with
        | none => []
        | some vf => ((List.finRange (min L (2 * pair))).map fun ci =>
            labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ (maxS - vf ci.val) (Nat.sub_le _ _))).reverse) →
      evalWithAnswerFn h (leafM.goPairs true skSeed j.val pos.val child.val saveV L maxS pair rem ends saved) =
        ((parents (.wctLeaf j pos child)).map (labelNode v),
         saveV.elim [] (wctSavedChainsOfFn v j pos child)) := by
    intro rem
    induction rem with
    | zero =>
      intro pair hpr ends saved hends hsaved
      have hp : pair = numP := by omega
      subst hp
      have hmin : min L (2 * numP) = L := by
        dsimp only [L, numP]; unfold wctLc WCT_LC_A WCT_LC_B; split_ifs <;> decide
      simp only [leafM.goPairs, evalWithAnswerFn_pure, hends, hsaved, List.reverse_reverse]
      refine Prod.ext ?_ ?_
      · simp only [parents, List.map_map]
        exact map_finRange_congr hmin _ _ (fun i hi => rfl)
      · cases saveV with
        | none => rfl
        | some vf =>
          dsimp only [wctSavedChainsOfFn]
          rw [List.reverse_reverse]
          exact map_finRange_congr hmin _ _ (fun i hi => rfl)
    | succ rem ih =>
      intro pair hpr ends saved hends hsaved
      unfold leafM.goPairs
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      have hpLt : pair < (wctLc j.val + 1) / 2 := by dsimp only [numP, L] at hpr; omega
      have h2pLt : 2 * pair < L := by
        dsimp only [L] at *; unfold wctLc WCT_LC_A WCT_LC_B at hpLt ⊢; split_ifs at hpLt ⊢ <;> omega
      have hlo := hag.prfWctLo j pos child ⟨pair, hpLt⟩
      rw [hlo]
      have hc0 := eval_chainWithSave_wct_honest hag j pos child ⟨2 * pair, h2pLt⟩ saveV hsv
      rw [hc0]
      dsimp only
      by_cases hci1 : 2 * pair + 1 < L
      · rw [if_pos hci1]
        simp only [evalWithAnswerFn_bind]
        have hhi := hag.prfWctHi j pos child ⟨pair, hpLt⟩ hci1
        rw [hhi]
        have hc1 := eval_chainWithSave_wct_honest hag j pos child ⟨2 * pair + 1, hci1⟩ saveV hsv
        rw [hc1]
        dsimp only
        apply ih (pair + 1) (by omega)
        · rw [hends]
          have hStep : (List.finRange (min L (2 * (pair + 1)))).map
              (fun ci => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ maxS le_rfl)) =
              (List.finRange (min L (2 * pair))).map
                (fun ci => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ maxS le_rfl)) ++
              [labelNode v (wctChainLabel j pos child ⟨2 * pair, h2pLt⟩ maxS le_rfl),
               labelNode v (wctChainLabel j pos child ⟨2 * pair + 1, hci1⟩ maxS le_rfl)] := by
            have hA := map_finRange_congr (by omega : min L (2 * (pair + 1)) = (2 * pair + 1) + 1)
              (fun ci : Fin (min L (2 * (pair + 1))) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ maxS le_rfl))
              (fun ci : Fin ((2 * pair + 1) + 1) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ maxS le_rfl))
              (fun _ _ => rfl)
            have hB := map_finRange_congr (by omega : min L (2 * pair) = 2 * pair)
              (fun ci : Fin (min L (2 * pair)) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ maxS le_rfl))
              (fun ci : Fin (2 * pair) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ maxS le_rfl))
              (fun _ _ => rfl)
            rw [hA, hB, map_finRange_succ, map_finRange_succ, List.append_assoc]; rfl
          rw [hStep, List.reverse_append]; rfl
        · cases saveV with
          | none => simp only [hsaved]
          | some vf =>
            dsimp only at hsaved ⊢
            rw [hsaved]
            have hStep : (List.finRange (min L (2 * (pair + 1)))).map
                (fun ci => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ (maxS - vf ci.val) (Nat.sub_le _ _))) =
                (List.finRange (min L (2 * pair))).map
                  (fun ci => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ (maxS - vf ci.val) (Nat.sub_le _ _))) ++
                [labelNode v (wctChainLabel j pos child ⟨2 * pair, h2pLt⟩ (maxS - vf (2 * pair)) (Nat.sub_le _ _)),
                 labelNode v (wctChainLabel j pos child ⟨2 * pair + 1, hci1⟩ (maxS - vf (2 * pair + 1)) (Nat.sub_le _ _))] := by
              have hA := map_finRange_congr (by omega : min L (2 * (pair + 1)) = (2 * pair + 1) + 1)
                (fun ci : Fin (min L (2 * (pair + 1))) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ (maxS - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin ((2 * pair + 1) + 1) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ (maxS - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ => rfl)
              have hB := map_finRange_congr (by omega : min L (2 * pair) = 2 * pair)
                (fun ci : Fin (min L (2 * pair)) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ (maxS - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin (2 * pair) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ (maxS - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ => rfl)
              rw [hA, hB, map_finRange_succ, map_finRange_succ, List.append_assoc]; rfl
            rw [hStep, List.reverse_append]; rfl
      · rw [if_neg hci1]
        apply ih (pair + 1) (by omega)
        · rw [hends]
          have hStep : (List.finRange (min L (2 * (pair + 1)))).map
              (fun ci => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ maxS le_rfl)) =
              (List.finRange (min L (2 * pair))).map
                (fun ci => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ maxS le_rfl)) ++
              [labelNode v (wctChainLabel j pos child ⟨2 * pair, h2pLt⟩ maxS le_rfl)] := by
            have hA := map_finRange_congr (by omega : min L (2 * (pair + 1)) = 2 * pair + 1)
              (fun ci : Fin (min L (2 * (pair + 1))) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ maxS le_rfl))
              (fun ci : Fin (2 * pair + 1) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ maxS le_rfl))
              (fun _ _ => rfl)
            have hB := map_finRange_congr (by omega : min L (2 * pair) = 2 * pair)
              (fun ci : Fin (min L (2 * pair)) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ maxS le_rfl))
              (fun ci : Fin (2 * pair) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ maxS le_rfl))
              (fun _ _ => rfl)
            rw [hA, hB, map_finRange_succ]
          rw [hStep, List.reverse_append]; rfl
        · cases saveV with
          | none => simp only [hsaved]
          | some vf =>
            dsimp only at hsaved ⊢
            rw [hsaved]
            have hStep : (List.finRange (min L (2 * (pair + 1)))).map
                (fun ci => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ (maxS - vf ci.val) (Nat.sub_le _ _))) =
                (List.finRange (min L (2 * pair))).map
                  (fun ci => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ (maxS - vf ci.val) (Nat.sub_le _ _))) ++
                [labelNode v (wctChainLabel j pos child ⟨2 * pair, h2pLt⟩ (maxS - vf (2 * pair)) (Nat.sub_le _ _))] := by
              have hA := map_finRange_congr (by omega : min L (2 * (pair + 1)) = 2 * pair + 1)
                (fun ci : Fin (min L (2 * (pair + 1))) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ (maxS - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin (2 * pair + 1) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ (maxS - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ => rfl)
              have hB := map_finRange_congr (by omega : min L (2 * pair) = 2 * pair)
                (fun ci : Fin (min L (2 * pair)) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ (maxS - vf ci.val) (Nat.sub_le _ _)))
                (fun ci : Fin (2 * pair) => labelNode v (wctChainLabel j pos child ⟨ci.val, by omega⟩ (maxS - vf ci.val) (Nat.sub_le _ _)))
                (fun _ _ => rfl)
              rw [hA, hB, map_finRange_succ]
            rw [hStep, List.reverse_append]; rfl
  unfold leafM
  dsimp only
  simp only [treeL, treeMaxStep, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
    evalWithAnswerFn_pure]
  have hgo0 := hgo numP 0 (by omega) [] [] (by simp) (by cases saveV <;> simp)
  generalize hgoEq : evalWithAnswerFn h (leafM.goPairs true skSeed j.val pos.val child.val saveV L maxS 0 numP [] []) = goRes
  rw [hgoEq] at hgo0
  rcases goRes with ⟨ends, saved⟩
  injection hgo0 with hends hsaved
  dsimp only
  rw [hends, hsaved]
  have hleaf : h (wireWctLeaf j.val pos.val child.val ((parents (.wctLeaf j pos child)).map (labelNode v))) =
      siteFull v (.wctLeaf j pos child) := hag.site (.wctLeaf j pos child)
  rw [hleaf]

theorem eval_leafM_ht_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
    (saveV : Option (Nat → Nat)) (hsv : validSaveV false l.val saveV) :
    evalWithAnswerFn h (leafM false skSeed l.val tree.val leaf.val saveV) =
      (siteFull v (.htLeaf l tree leaf),
       saveV.elim [] (htSavedChainsOfFn v l tree leaf)) := by
  have hgo : ∀ (rem pair : Nat) (hpr : pair + rem = 10) (ends saved : List Node),
      ends = ((List.finRange (2 * pair)).map fun ci =>
        labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ 71 le_rfl)).reverse →
      saved = (match saveV with
        | none => []
        | some vf => ((List.finRange (2 * pair)).map fun ci =>
            labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (71 - vf ci.val) (Nat.sub_le _ _))).reverse) →
      evalWithAnswerFn h (leafM.goPairs false skSeed l.val tree.val leaf.val saveV 20 71 pair rem ends saved) =
        ((parents (.htLeaf l tree leaf)).map (labelNode v),
         saveV.elim [] (htSavedChainsOfFn v l tree leaf)) := by
    intro rem
    induction rem with
    | zero =>
      intro pair hpr ends saved hends hsaved
      have hp10 : pair = 10 := by omega
      subst hp10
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
      have hpLt : pair < 10 := by omega
      have hci1 : 2 * pair + 1 < 20 := by omega
      have hlo := hag.prfHtLo l tree leaf ⟨pair, hpLt⟩
      have hhi := hag.prfHtHi l tree leaf ⟨pair, hpLt⟩
      rw [hlo, hhi]
      have hc0 := eval_chainWithSave_ht_honest hag l tree leaf ⟨2 * pair, by omega⟩ saveV hsv
      have hc1 := eval_chainWithSave_ht_honest hag l tree leaf ⟨2 * pair + 1, hci1⟩ saveV hsv
      rw [hc0, if_pos hci1]
      simp only [evalWithAnswerFn_bind]
      rw [hc1]
      dsimp only
      apply ih (pair + 1) (by omega)
      · rw [hends]
        have hStep : (List.finRange (2 * (pair + 1))).map
            (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ 71 le_rfl)) =
            (List.finRange (2 * pair)).map
              (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ 71 le_rfl)) ++
            [labelNode v (htChainLabel l tree leaf ⟨2 * pair, by omega⟩ 71 le_rfl),
             labelNode v (htChainLabel l tree leaf ⟨2 * pair + 1, hci1⟩ 71 le_rfl)] := by
          have hA := map_finRange_congr (by omega : 2 * (pair + 1) = (2 * pair + 1) + 1)
            (fun ci : Fin (2 * (pair + 1)) => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ 71 le_rfl))
            (fun ci : Fin ((2 * pair + 1) + 1) => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ 71 le_rfl))
            (fun _ _ => rfl)
          rw [hA, map_finRange_succ, map_finRange_succ, List.append_assoc]; rfl
        rw [hStep, List.reverse_append]; rfl
      · cases saveV with
        | none => simp only [hsaved]
        | some vf =>
          dsimp only at hsaved ⊢
          rw [hsaved]
          have hStep : (List.finRange (2 * (pair + 1))).map
              (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (71 - vf ci.val) (Nat.sub_le _ _))) =
              (List.finRange (2 * pair)).map
                (fun ci => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (71 - vf ci.val) (Nat.sub_le _ _))) ++
              [labelNode v (htChainLabel l tree leaf ⟨2 * pair, by omega⟩ (71 - vf (2 * pair)) (Nat.sub_le _ _)),
               labelNode v (htChainLabel l tree leaf ⟨2 * pair + 1, hci1⟩ (71 - vf (2 * pair + 1)) (Nat.sub_le _ _))] := by
            have hA := map_finRange_congr (by omega : 2 * (pair + 1) = (2 * pair + 1) + 1)
              (fun ci : Fin (2 * (pair + 1)) => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (71 - vf ci.val) (Nat.sub_le _ _)))
              (fun ci : Fin ((2 * pair + 1) + 1) => labelNode v (htChainLabel l tree leaf ⟨ci.val, by omega⟩ (71 - vf ci.val) (Nat.sub_le _ _)))
              (fun _ _ => rfl)
            rw [hA, map_finRange_succ, map_finRange_succ, List.append_assoc]; rfl
          rw [hStep, List.reverse_append]; rfl
  unfold leafM
  dsimp only
  simp only [treeL, treeMaxStep, Bool.false_eq_true, ↓reduceIte, HT_L, HT_W, evalWithAnswerFn_bind,
    evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
  have hgo0 := hgo 10 0 (by decide) [] [] (by simp) (by cases saveV <;> simp)
  generalize hgoEq : evalWithAnswerFn h (leafM.goPairs false skSeed l.val tree.val leaf.val saveV 20 71 0 10 [] []) = goRes
  rw [hgoEq] at hgo0
  rcases goRes with ⟨ends, saved⟩
  injection hgo0 with hends hsaved
  dsimp only
  rw [hends, hsaved]
  have hleaf : h (wireWotsLeaf l.val tree.val leaf.val ((parents (.htLeaf l tree leaf)).map (labelNode v))) =
      siteFull v (.htLeaf l tree leaf) := hag.site (.htLeaf l tree leaf)
  rw [hleaf]

theorem eval_treehashM_wct_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (targetLeaf : Option Nat)
    (saveV : Option (Nat → Nat)) (hsv : validSaveV true j.val saveV) :
    ∀ (height : Nat) (hh : height ≤ 9) (base : Nat) (hb : base < 2 ^ (9 - height)),
      let res := evalWithAnswerFn h (treehashM true skSeed j.val pos.val targetLeaf saveV height base)
      res.1 = siteFull v (wctTreeLabel j pos height base hh hb) ∧
      (∀ (child : Fin 512) (vf : Nat → Nat),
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
    have hbase512 : base < 512 := by simpa using hb
    have hlf := eval_leafM_wct_honest hag j pos ⟨base, hbase512⟩ sv hsv'
    change evalWithAnswerFn h (leafM true skSeed j.val pos.val base sv) = _ at hlf
    generalize hth : evalWithAnswerFn h (leafM true skSeed j.val pos.val base sv) = lr
    rw [hth] at hlf
    rcases lr with ⟨nd, svOut⟩
    injection hlf with hnd hsvd
    refine ⟨hnd, fun child vf htl hvf hdiv => ?_⟩
    subst htl hvf
    simp only [pow_zero, Nat.div_one] at hdiv
    have hce : child = ⟨base, hbase512⟩ := Fin.ext hdiv
    subst hce
    have hEqSv : sv = some vf := by simp [sv]
    rw [hEqSv] at hsvd
    exact ⟨by simp [wctAuthPath], hsvd⟩
  | succ height ih =>
    intro hh base hb
    unfold treehashM
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    have hbL : 2 * base < 2 ^ (9 - height) :=
      Nat.lt_of_succ_lt (two_mul_add_one_lt_pow hb (by omega))
    have hbR : 2 * base + 1 < 2 ^ (9 - height) :=
      two_mul_add_one_lt_pow hb (by omega)
    have ihL := ih (by omega) (2 * base) hbL
    have ihR := ih (by omega) (2 * base + 1) hbR
    generalize hthL : evalWithAnswerFn h (treehashM true skSeed j.val pos.val targetLeaf saveV height (2 * base)) = resL
    generalize hthR : evalWithAnswerFn h (treehashM true skSeed j.val pos.val targetLeaf saveV height (2 * base + 1)) = resR
    rw [hthL] at ihL
    rw [hthR] at ihR
    rcases resL with ⟨leftRaw, authL, svL⟩
    rcases resR with ⟨rightRaw, authR, svR⟩
    dsimp only at ihL ihR ⊢
    have hleft : ansNodeParity (height % 2 == 1) leftRaw =
        siteNode v (wctTreeLabel j pos height (2 * base) (by omega) hbL) := by
      rw [ihL.1]
      have hk := siteKind_wctTreeLabel j pos height (2 * base) (by omega) hbL
      have hnot : siteKind (wctTreeLabel j pos height (2 * base) (by omega) hbL) ≠ .b256 := by
        rw [hk]; split_ifs <;> decide
      have hpar : (height % 2 == 1) = decide (siteKind (wctTreeLabel j pos height (2 * base) (by omega) hbL) = .b129) := by
        rw [hk]; by_cases hp : height % 2 = 1 <;> simp [hp]
      rw [hpar, ansNodeParity_siteFull hnot v]
    have hright : ansNodeParity (height % 2 == 1) rightRaw =
        siteNode v (wctTreeLabel j pos height (2 * base + 1) (by omega) hbR) := by
      rw [ihR.1]
      have hk := siteKind_wctTreeLabel j pos height (2 * base + 1) (by omega) hbR
      have hnot : siteKind (wctTreeLabel j pos height (2 * base + 1) (by omega) hbR) ≠ .b256 := by
        rw [hk]; split_ifs <;> decide
      have hpar : (height % 2 == 1) = decide (siteKind (wctTreeLabel j pos height (2 * base + 1) (by omega) hbR) = .b129) := by
        rw [hk]; by_cases hp : height % 2 = 1 <;> simp [hp]
      rw [hpar, ansNodeParity_siteFull hnot v]
    have hroot : h (wireH true j.val pos.val base (height + 1)
          (ansNodeParity (height % 2 == 1) leftRaw) (ansNodeParity (height % 2 == 1) rightRaw)) =
        siteFull v (wctTreeLabel j pos (height + 1) base hh hb) := by
      rw [hleft, hright]
      have hq := canonicalQuery_wctH v j pos ⟨height, by omega⟩
        ⟨base, by rwa [show 8 - height = 9 - (height + 1) by omega]⟩
      dsimp only [wctTreeLabel] at hq ⊢
      rw [← hq, hag.site]
    have hfst : (evalWithAnswerFn h (match targetLeaf with
        | none => pure (h (wireH true j.val pos.val base (height + 1)
            (ansNodeParity (height % 2 == 1) leftRaw) (ansNodeParity (height % 2 == 1) rightRaw)), [], [])
        | some tl =>
          if tl / 2 ^ height = 2 * base then
            pure (h (wireH true j.val pos.val base (height + 1)
              (ansNodeParity (height % 2 == 1) leftRaw) (ansNodeParity (height % 2 == 1) rightRaw)),
              authL ++ [ansNodeParity (height % 2 == 1) rightRaw], svL)
          else if tl / 2 ^ height = 2 * base + 1 then
            pure (h (wireH true j.val pos.val base (height + 1)
              (ansNodeParity (height % 2 == 1) leftRaw) (ansNodeParity (height % 2 == 1) rightRaw)),
              authR ++ [ansNodeParity (height % 2 == 1) leftRaw], svR)
          else pure (h (wireH true j.val pos.val base (height + 1)
            (ansNodeParity (height % 2 == 1) leftRaw) (ansNodeParity (height % 2 == 1) rightRaw)), [], []))).1 =
        h (wireH true j.val pos.val base (height + 1)
          (ansNodeParity (height % 2 == 1) leftRaw) (ansNodeParity (height % 2 == 1) rightRaw)) := by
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
      rw [hauthL, hright]
      unfold wctAuthPath
      rw [map_finRange_succ]
      congr 1
      simp only [hL, siblingIdx_two_mul]
    · have hne : ¬ (2 * base + 1 = 2 * base) := by omega
      simp only [hR, hne, ↓reduceIte, evalWithAnswerFn_pure]
      obtain ⟨hauthR, hsvR⟩ := ihR.2 child vf rfl rfl hR
      refine ⟨?_, hsvR⟩
      rw [hauthR, hleft]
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
      res.1 = siteFull v (htTreeLabel l tree height base hh hb) ∧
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
    rcases resL with ⟨leftRaw, authL, svL⟩
    rcases resR with ⟨rightRaw, authR, svR⟩
    dsimp only at ihL ihR ⊢
    have hleft : ansNodeParity (height % 2 == 1) leftRaw =
        siteNode v (htTreeLabel l tree height (2 * base) (by omega) hbL) := by
      rw [ihL.1]
      have hk := siteKind_htTreeLabel_lt l tree height (2 * base) (by omega) hbL
      have hnot : siteKind (htTreeLabel l tree height (2 * base) (by omega) hbL) ≠ .b256 := by
        rw [hk]; split_ifs <;> decide
      have hpar : (height % 2 == 1) = decide (siteKind (htTreeLabel l tree height (2 * base) (by omega) hbL) = .b129) := by
        rw [hk]; by_cases hp : height % 2 = 1 <;> simp [hp]
      rw [hpar, ansNodeParity_siteFull hnot v]
    have hright : ansNodeParity (height % 2 == 1) rightRaw =
        siteNode v (htTreeLabel l tree height (2 * base + 1) (by omega) hbR) := by
      rw [ihR.1]
      have hk := siteKind_htTreeLabel_lt l tree height (2 * base + 1) (by omega) hbR
      have hnot : siteKind (htTreeLabel l tree height (2 * base + 1) (by omega) hbR) ≠ .b256 := by
        rw [hk]; split_ifs <;> decide
      have hpar : (height % 2 == 1) = decide (siteKind (htTreeLabel l tree height (2 * base + 1) (by omega) hbR) = .b129) := by
        rw [hk]; by_cases hp : height % 2 = 1 <;> simp [hp]
      rw [hpar, ansNodeParity_siteFull hnot v]
    have hroot : h (wireH false l.val tree.val base (height + 1)
          (ansNodeParity (height % 2 == 1) leftRaw) (ansNodeParity (height % 2 == 1) rightRaw)) =
        siteFull v (htTreeLabel l tree (height + 1) base hh hb) := by
      rw [hleft, hright]
      have hq := canonicalQuery_htH v l tree ⟨height, by omega⟩
        ⟨base, by rwa [show htHeight l.val - 1 - height = htHeight l.val - (height + 1) by omega]⟩
      dsimp only [htTreeLabel] at hq ⊢
      rw [← hq, hag.site]
    have hfst : (evalWithAnswerFn h (match targetLeaf with
        | none => pure (h (wireH false l.val tree.val base (height + 1)
            (ansNodeParity (height % 2 == 1) leftRaw) (ansNodeParity (height % 2 == 1) rightRaw)), [], [])
        | some tl =>
          if tl / 2 ^ height = 2 * base then
            pure (h (wireH false l.val tree.val base (height + 1)
              (ansNodeParity (height % 2 == 1) leftRaw) (ansNodeParity (height % 2 == 1) rightRaw)),
              authL ++ [ansNodeParity (height % 2 == 1) rightRaw], svL)
          else if tl / 2 ^ height = 2 * base + 1 then
            pure (h (wireH false l.val tree.val base (height + 1)
              (ansNodeParity (height % 2 == 1) leftRaw) (ansNodeParity (height % 2 == 1) rightRaw)),
              authR ++ [ansNodeParity (height % 2 == 1) leftRaw], svR)
          else pure (h (wireH false l.val tree.val base (height + 1)
            (ansNodeParity (height % 2 == 1) leftRaw) (ansNodeParity (height % 2 == 1) rightRaw)), [], []))).1 =
        h (wireH false l.val tree.val base (height + 1)
          (ansNodeParity (height % 2 == 1) leftRaw) (ansNodeParity (height % 2 == 1) rightRaw)) := by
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
      rw [hauthL, hright]
      unfold htAuthPath
      rw [map_finRange_succ]
      congr 1
      simp only [hL, siblingIdx_two_mul]
    · have hne : ¬ (2 * base + 1 = 2 * base) := by omega
      simp only [hR, hne, ↓reduceIte, evalWithAnswerFn_pure]
      obtain ⟨hauthR, hsvR⟩ := ihR.2 leaf vf rfl rfl hR
      refine ⟨?_, hsvR⟩
      rw [hauthR, hleft]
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
  rcases res with ⟨rootRaw, a, s⟩
  dsimp only at hth ⊢
  simp only [evalWithAnswerFn_pure, hth, htTreeLabel_topRootSite, siteFull, ← nodeLo_ansNode, ansNode_combineSiteAns]

theorem eval_signWctLoop_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v)
    (pos : Fin (2 ^ 43)) (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val)) :
    evalWithAnswerFn h (signWctLoop skSeed pos.val coords WCT_K [] [] [] []) =
      (canonicalWctRoots v pos, canonicalWctNodes v pos coords,
       canonicalWctAuthHi v pos coords, canonicalWctChainHi v pos coords) := by
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ WCT_K) (roots accNodes : List Node)
      (accAuthHi accChainHi : List Bool),
      evalWithAnswerFn h (signWctLoop skSeed pos.val coords rem roots accNodes accAuthHi accChainHi) =
        (roots.reverse ++ (List.finRange rem).map (fun i =>
            siteNode v (.wctH ⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩ pos ⟨8, by decide⟩ ⟨0, by decide⟩)),
         accNodes ++ (List.finRange rem).flatMap (fun i =>
            let j : Fin 5 := ⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩
            canonicalWctTreeNodes v j pos (coords j)),
         accAuthHi ++ (List.finRange rem).flatMap (fun i =>
            let j : Fin 5 := ⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩
            packAuthHi (wctAuthPath v j pos (coords j).1 9 le_rfl)),
         accChainHi ++ (List.finRange rem).flatMap (fun i =>
            let j : Fin 5 := ⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩
            packChainHi (wctUnrankFun j.val (coords j).2)
              (wctSavedChains v j pos (coords j).1 (coords j).2) (wctHiCap j.val))) := by
    intro rem
    induction rem with
    | zero =>
      intro _ roots accNodes accAuthHi accChainHi
      simp [signWctLoop]
    | succ rem ih =>
      intro hrem roots accNodes accAuthHi accChainHi
      unfold signWctLoop
      rw [evalWithAnswerFn_bind]
      set j : Fin 5 := ⟨WCT_K - (rem + 1), by unfold WCT_K at *; omega⟩
      set child := (coords j).1
      set rank := (coords j).2
      set vf := wctUnrankFun j.val rank
      have hsv : validSaveV true j.val (some vf) := by
        intro ci hci
        simp only [treeL, treeMaxStep, ↓reduceIte] at hci ⊢
        dsimp only [vf]
        have := wctUnrankFun_lt j.val rank hci
        omega
      have hdiv : child.val / 2 ^ WCT_HC = 0 := Nat.div_eq_of_lt (by simp [WCT_HC])
      have hth := eval_treehashM_wct_honest hag j pos (some child.val) (some vf) hsv WCT_HC (by decide) 0 (by decide)
      generalize hthEq : evalWithAnswerFn h (treehashM true skSeed j.val pos.val (some child.val) (some vf) WCT_HC 0) = th
      rw [hthEq] at hth
      rcases th with ⟨rawRootJ, authJ, chainsJ⟩
      dsimp only at hth
      obtain ⟨hauthJ, hchainsJ⟩ := hth.2 child vf rfl rfl hdiv
      have hrootJ : ansNode rawRootJ = siteNode v (.wctH j pos ⟨8, by decide⟩ ⟨0, by decide⟩) := by
        rw [hth.1]
        have hEq : wctTreeLabel j pos WCT_HC 0 (by decide) (by decide) = .wctH j pos ⟨8, by decide⟩ ⟨0, by decide⟩ := rfl
        rw [hEq, siteFull, ansNode_combineSiteAns]
        simp [siteNode, siteKind]
      have hchEq : chainsJ = wctSavedChains v j pos child rank := hchainsJ
      have hih := ih (by omega) (ansNode rawRootJ :: roots) (accNodes ++ chainsJ ++ authJ)
        (accAuthHi ++ packAuthHi authJ) (accChainHi ++ packChainHi vf chainsJ (wctHiCap j.val))
      rw [hih]
      have hj0 : j = ⟨WCT_K - (rem + 1) + 0, by unfold WCT_K at *; omega⟩ := by
        apply Fin.ext; dsimp only [j]; omega
      have hji : ∀ i : Fin rem, (⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩ : Fin 5) =
          ⟨WCT_K - (rem + 1) + (i.val + 1), by unfold WCT_K at *; omega⟩ := fun i => by
        apply Fin.ext; dsimp only; unfold WCT_K at *; omega
      simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.reverse_cons, List.append_assoc, List.singleton_append, map_finRange_succ_cons]
        apply congrArg (roots.reverse ++ ·)
        rw [hrootJ]
        apply congrArg₂ List.cons
        · rw [hj0]
        · apply List.map_congr_left; intro i _; rw [hji i]
      · rw [List.append_assoc accNodes chainsJ authJ, List.append_assoc accNodes (chainsJ ++ authJ),
            flatMap_finRange_succ_cons]
        apply congrArg (accNodes ++ ·)
        rw [hchEq, hauthJ]
        apply congrArg₂ List.append
        · have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
              canonicalWctTreeNodes v j1 pos (coords j1) = canonicalWctTreeNodes v j2 pos (coords j2) := by
            rintro j1 _ rfl; rfl
          exact hfn j _ hj0
        · apply List.flatMap_congr; intro i _
          have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
              canonicalWctTreeNodes v j1 pos (coords j1) = canonicalWctTreeNodes v j2 pos (coords j2) := by
            rintro j1 _ rfl; rfl
          exact hfn _ _ (hji i)
      · rw [List.append_assoc, flatMap_finRange_succ_cons]
        apply congrArg (accAuthHi ++ ·)
        rw [hauthJ]
        apply congrArg₂ List.append
        · have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
              packAuthHi (wctAuthPath v j1 pos (coords j1).1 9 le_rfl) =
              packAuthHi (wctAuthPath v j2 pos (coords j2).1 9 le_rfl) := by
            rintro j1 _ rfl; rfl
          exact hfn j _ hj0
        · apply List.flatMap_congr; intro i _
          have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
              packAuthHi (wctAuthPath v j1 pos (coords j1).1 9 le_rfl) =
              packAuthHi (wctAuthPath v j2 pos (coords j2).1 9 le_rfl) := by
            rintro j1 _ rfl; rfl
          exact hfn _ _ (hji i)
      · rw [List.append_assoc, flatMap_finRange_succ_cons]
        apply congrArg (accChainHi ++ ·)
        rw [hchEq]
        apply congrArg₂ List.append
        · have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
              packChainHi (wctUnrankFun j1.val (coords j1).2) (wctSavedChains v j1 pos (coords j1).1 (coords j1).2) (wctHiCap j1.val) =
              packChainHi (wctUnrankFun j2.val (coords j2).2) (wctSavedChains v j2 pos (coords j2).1 (coords j2).2) (wctHiCap j2.val) := by
            rintro j1 _ rfl; rfl
          exact hfn j _ hj0
        · apply List.flatMap_congr; intro i _
          have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
              packChainHi (wctUnrankFun j1.val (coords j1).2) (wctSavedChains v j1 pos (coords j1).1 (coords j1).2) (wctHiCap j1.val) =
              packChainHi (wctUnrankFun j2.val (coords j2).2) (wctSavedChains v j2 pos (coords j2).1 (coords j2).2) (wctHiCap j2.val) := by
            rintro j1 _ rfl; rfl
          exact hfn _ _ (hji i)
  have h5 := hloop WCT_K le_rfl [] [] [] []
  rw [h5]
  have h0 : ∀ i : Fin 5, (⟨WCT_K - WCT_K + i.val, by unfold WCT_K; omega⟩ : Fin 5) = i := fun i => by
    apply Fin.ext; dsimp only; unfold WCT_K; omega
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.reverse_nil, List.nil_append, canonicalWctRoots]
    apply List.map_congr_left; intro i _; rw [h0 i]
  · simp only [List.nil_append, canonicalWctNodes]
    apply List.flatMap_congr; intro i _
    have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
        canonicalWctTreeNodes v j1 pos (coords j1) = canonicalWctTreeNodes v j2 pos (coords j2) := by
      rintro j1 _ rfl; rfl
    exact hfn _ _ (h0 i)
  · simp only [List.nil_append, canonicalWctAuthHi]
    apply List.flatMap_congr; intro i _
    have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
        packAuthHi (wctAuthPath v j1 pos (coords j1).1 9 le_rfl) =
        packAuthHi (wctAuthPath v j2 pos (coords j2).1 9 le_rfl) := by
      rintro j1 _ rfl; rfl
    exact hfn _ _ (h0 i)
  · simp only [List.nil_append, canonicalWctChainHi]
    apply List.flatMap_congr; intro i _
    have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
        packChainHi (wctUnrankFun j1.val (coords j1).2) (wctSavedChains v j1 pos (coords j1).1 (coords j1).2) (wctHiCap j1.val) =
        packChainHi (wctUnrankFun j2.val (coords j2).2) (wctSavedChains v j2 pos (coords j2).1 (coords j2).2) (wctHiCap j2.val) := by
      rintro j1 _ rfl; rfl
    exact hfn _ _ (h0 i)

attribute [local irreducible] signWctLoop

theorem eval_signHtLoop_honest {h : Hash} {skSeed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h skSeed v) (pos : Fin (2 ^ 43)) (accNodes : List Node)
    (allNodes : List Node) (htAuthHi htChainHi : List Bool) (ctrsHt : List (BitVec 23))
    (hsg : evalWithAnswerFn h (signHtLoop skSeed D_LAYERS pos.val (siteFull v (.forestRoot pos)) accNodes [] [] []) =
      some (allNodes, htAuthHi, htChainHi, ctrsHt)) :
    ∃ (ctrs : Fin 5 → Nat) (cws : Fin 5 → WotsDigits),
      (∀ l : Fin 5,
        let w := wotsLeafOfPos l pos
        evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (siteFull v (honestMsgSite w)))
          (decodeWots l.val) M_WOTS 0) = some (ctrs l, cws l)) ∧
      allNodes = accNodes ++ (List.finRange 5).flatMap (fun l =>
        let w := wotsLeafOfPos l pos
        canonicalHtLayerNodes v l w.tree w.leaf (cws l)) ∧
      htAuthHi = canonicalHtAuthHi v pos ∧
      htChainHi = canonicalHtChainHi v pos cws ∧
      ctrsHt = (List.finRange 5).map (fun l => BitVec.ofNat 23 (ctrs l)) := by
  let curMsg : (rem : Nat) → rem ≤ 5 → BitVec 256 := fun rem hrem =>
    if h5 : rem = 5 then siteFull v (.forestRoot pos)
    else
      let prevL : Fin 5 := ⟨4 - rem, by omega⟩
      siteFull v (htTreeLabel prevL (wotsLeafOfPos prevL pos).tree (htHeight prevL.val) 0 le_rfl (by simp))
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ 5) (accN : List Node) (accAH accCH : List Bool) (accC : List (BitVec 23))
      (resN : List Node) (resAH resCH : List Bool) (resC : List (BitVec 23)),
      evalWithAnswerFn h (signHtLoop skSeed rem (pos.val / 2 ^ htBitOffset (5 - rem)) (curMsg rem hrem) accN accAH accCH accC) =
        some (resN, resAH, resCH, resC) →
      ∃ (ctrs : Fin rem → Nat) (cws : Fin rem → WotsDigits),
        (∀ i : Fin rem,
          let l : Fin 5 := ⟨5 - rem + i.val, by omega⟩
          let w := wotsLeafOfPos l pos
          evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (siteFull v (honestMsgSite w)))
            (decodeWots l.val) M_WOTS 0) = some (ctrs i, cws i)) ∧
        resN = accN ++ (List.finRange rem).flatMap (fun i =>
          let l : Fin 5 := ⟨5 - rem + i.val, by omega⟩
          let w := wotsLeafOfPos l pos
          canonicalHtLayerNodes v l w.tree w.leaf (cws i)) ∧
        resAH = accAH ++ (List.finRange rem).flatMap (fun i =>
          let l : Fin 5 := ⟨5 - rem + i.val, by omega⟩
          let w := wotsLeafOfPos l pos
          packAuthHi (htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl)) ∧
        resCH = accCH ++ (List.finRange rem).flatMap (fun i =>
          let l : Fin 5 := ⟨5 - rem + i.val, by omega⟩
          let w := wotsLeafOfPos l pos
          packChainHi (fun ci => if h : ci < HT_L then (cws i ⟨ci, h⟩).val else 0)
            (htSavedChains v l w.tree w.leaf (cws i)) (htHiCap l.val)) ∧
        resC = accC.reverse ++ (List.finRange rem).map (fun i => BitVec.ofNat 23 (ctrs i)) := by
    intro rem
    induction rem with
    | zero =>
      intro _ accN accAH accCH accC resN resAH resCH resC heq
      simp only [signHtLoop, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp, by simp, by simp, by simp⟩
    | succ rem ih =>
      intro hrem accN accAH accCH accC resN resAH resCH resC heq
      unfold signHtLoop at heq
      rw [evalWithAnswerFn_bind] at heq
      set l : Fin 5 := ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS; omega⟩
      have hl_eq : l.val = 5 - (rem + 1) := rfl
      set w := wotsLeafOfPos l pos
      have htree_eq : (pos.val / 2 ^ htBitOffset (5 - (rem + 1))) / 2 ^ htHeight l.val = w.tree.val := by
        rw [← hl_eq, ht_remPos_div]; rfl
      have hleaf_eq : (pos.val / 2 ^ htBitOffset (5 - (rem + 1))) % 2 ^ htHeight l.val = w.leaf.val := by
        rw [← hl_eq, ht_remPos_mod]; rfl
      have hcur_eq : curMsg (rem + 1) hrem = siteFull v (honestMsgSite w) := by
        by_cases hrem4 : rem = 4
        · subst hrem4
          simp only [curMsg, ↓reduceDIte]
          have hl0 : l = ⟨0, by decide⟩ := Fin.ext (by dsimp only [l, D_LAYERS])
          simp only [w, hl0, honestMsgSite_wotsLeafOfPos_zero]
        · have hne5 : rem + 1 ≠ 5 := by omega
          simp only [curMsg, hne5, ↓reduceDIte]
          have hl_mk : l = ⟨(4 - (rem + 1)) + 1, by omega⟩ := Fin.ext (by dsimp only [l, D_LAYERS]; omega)
          simp only [w, hl_mk]
          rw [honestMsgSite_wotsLeafOfPos_succ (4 - (rem + 1)) (by omega) pos, ← htTreeLabel_top]
          rfl
      have hfnEq : (fun c => wireHWots (D_LAYERS - (rem + 1))
          ((pos.val / 2 ^ htBitOffset (5 - (rem + 1))) / 2 ^ htHeight (D_LAYERS - (rem + 1)))
          ((pos.val / 2 ^ htBitOffset (5 - (rem + 1))) % 2 ^ htHeight (D_LAYERS - (rem + 1)))
          c (curMsg (rem + 1) hrem)) =
          (fun c => wireHWots l.val w.tree.val w.leaf.val c (siteFull v (honestMsgSite w))) := by
        funext c; rw [← htree_eq, ← hleaf_eq, hcur_eq]
      have hsearchEq := congrArg (fun f => searchLoop f (decodeWots l.val) M_WOTS 0) hfnEq
      have hdecEq : decodeWots (D_LAYERS - (rem + 1)) = decodeWots l.val := rfl
      rw [hdecEq, hsearchEq] at heq
      cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (siteFull v (honestMsgSite w)))
          (decodeWots l.val) M_WOTS 0) with
      | none => rw [hs] at heq; simp at heq
      | some pW =>
        rw [hs] at heq
        rcases pW with ⟨ctrL, vHt⟩
        dsimp only at heq
        rw [evalWithAnswerFn_bind] at heq
        set vf : Nat → Nat := fun ci => if hi : ci < HT_L then (vHt ⟨ci, hi⟩).val else 0
        have hsv : validSaveV false l.val (some vf) := by
          intro ci hci
          simp only [treeL, treeMaxStep, Bool.false_eq_true, ↓reduceIte] at hci ⊢
          simp only [vf, hci, ↓reduceDIte]
          have := (vHt ⟨ci, hci⟩).isLt
          simp only [HT_W]; omega
        have hdiv : w.leaf.val / 2 ^ htHeight l.val = 0 := Nat.div_eq_of_lt w.leaf.isLt
        have hth := eval_treehashM_ht_honest hag l w.tree (some w.leaf.val) (some vf) hsv (htHeight l.val) le_rfl 0 (by simp)
        rw [htree_eq, hleaf_eq] at heq
        generalize hthEq : evalWithAnswerFn h (treehashM false skSeed l.val w.tree.val (some w.leaf.val) (some vf) (htHeight l.val) 0) = th at heq
        rw [hthEq] at hth
        rcases th with ⟨nextRoot, authL, chainsL⟩
        dsimp only at hth heq
        obtain ⟨hauthL, hchainsL⟩ := hth.2 w.leaf vf rfl rfl hdiv
        have hchEq : chainsL = htSavedChains v l w.tree w.leaf vHt := by
          rw [hchainsL]
          unfold htSavedChainsOfFn htSavedChains
          apply List.map_congr_left
          intro ci _
          simp only [vf, HT_L, ci.isLt, ↓reduceDIte]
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
        have hrootNext : nextRoot = curMsg rem (by omega) := by
          rw [hth.1]
          have hne5 : rem ≠ 5 := by omega
          simp only [curMsg, hne5, ↓reduceDIte]
          have hlEq : l = ⟨4 - rem, by omega⟩ := Fin.ext (by dsimp only [l, D_LAYERS]; omega)
          have hfn : ∀ l1 l2 : Fin 5, l1 = l2 →
              siteFull v (htTreeLabel l1 (wotsLeafOfPos l1 pos).tree (htHeight l1.val) 0 le_rfl (by simp)) =
              siteFull v (htTreeLabel l2 (wotsLeafOfPos l2 pos).tree (htHeight l2.val) 0 le_rfl (by simp)) := by
            rintro l1 _ rfl; rfl
          exact hfn l ⟨4 - rem, by omega⟩ hlEq
        rw [htreeNext, hrootNext] at heq
        obtain ⟨ctrs', cws', hihS, hihN, hihAH, hihCH, hihC⟩ :=
          ih (by omega) (accN ++ chainsL ++ authL) (accAH ++ packAuthHi authL)
            (accCH ++ packChainHi vf chainsL (htHiCap l.val)) (BitVec.ofNat 23 ctrL :: accC) resN resAH resCH resC heq
        have hl0 : (⟨5 - (rem + 1) + 0, by omega⟩ : Fin 5) = l :=
          Fin.ext (by dsimp only [l, D_LAYERS]; omega)
        refine ⟨fun i => if hi : i.val = 0 then ctrL else ctrs' ⟨i.val - 1, by omega⟩,
                fun i => if hi : i.val = 0 then vHt else cws' ⟨i.val - 1, by omega⟩,
                ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          by_cases hi : i.val = 0
          · simp only [hi, ↓reduceDIte]
            have hle : (⟨5 - (rem + 1) + i.val, by omega⟩ : Fin 5) = l :=
              Fin.ext (by dsimp only [l, D_LAYERS]; omega)
            rw [hle]; exact hs
          · simp only [hi, ↓reduceDIte]
            have hle : (⟨5 - (rem + 1) + i.val, by omega⟩ : Fin 5) =
                ⟨5 - rem + (i.val - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
            have hfn : ∀ l1 l2 : Fin 5, l1 = l2 →
                evalWithAnswerFn h (searchLoop (fun c => wireHWots l1.val (wotsLeafOfPos l1 pos).tree.val
                  (wotsLeafOfPos l1 pos).leaf.val c (siteFull v (honestMsgSite (wotsLeafOfPos l1 pos))))
                  (decodeWots l1.val) M_WOTS 0) =
                evalWithAnswerFn h (searchLoop (fun c => wireHWots l2.val (wotsLeafOfPos l2 pos).tree.val
                  (wotsLeafOfPos l2 pos).leaf.val c (siteFull v (honestMsgSite (wotsLeafOfPos l2 pos))))
                  (decodeWots l2.val) M_WOTS 0) := by
              rintro l1 _ rfl; rfl
            exact (hfn _ _ hle).trans (hihS ⟨i.val - 1, by omega⟩)
        · rw [hihN, List.append_assoc accN chainsL authL, List.append_assoc accN (chainsL ++ authL),
              flatMap_finRange_succ_cons]
          apply congrArg (accN ++ ·)
          simp only [↓reduceDIte]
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
        · rw [hihAH, List.append_assoc, flatMap_finRange_succ_cons]
          apply congrArg (accAH ++ ·)
          rw [hl0, hauthL]
          apply congrArg₂ List.append
          · rfl
          · apply List.flatMap_congr; intro i _
            have hle : (⟨5 - (rem + 1) + (i.val + 1), by omega⟩ : Fin 5) =
                ⟨5 - rem + i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hfn : ∀ l1 l2 : Fin 5, l1 = l2 →
                packAuthHi (htAuthPath v l1 (wotsLeafOfPos l1 pos).tree (wotsLeafOfPos l1 pos).leaf (htHeight l1.val) le_rfl) =
                packAuthHi (htAuthPath v l2 (wotsLeafOfPos l2 pos).tree (wotsLeafOfPos l2 pos).leaf (htHeight l2.val) le_rfl) := by
              rintro l1 _ rfl; rfl
            exact hfn _ _ hle.symm
        · rw [hihCH, List.append_assoc, flatMap_finRange_succ_cons]
          apply congrArg (accCH ++ ·)
          simp only [↓reduceDIte]
          rw [hl0, hchEq]
          apply congrArg₂ List.append
          · rfl
          · apply List.flatMap_congr; intro i _
            have hne0 : ¬ (i.val + 1 = 0) := by omega
            have hle : (⟨5 - (rem + 1) + (i.val + 1), by omega⟩ : Fin 5) =
                ⟨5 - rem + i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
            simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
            have hfn : ∀ l1 l2 : Fin 5, l1 = l2 →
                packChainHi (fun ci => if h : ci < HT_L then (cws' i ⟨ci, h⟩).val else 0)
                  (htSavedChains v l1 (wotsLeafOfPos l1 pos).tree (wotsLeafOfPos l1 pos).leaf (cws' i)) (htHiCap l1.val) =
                packChainHi (fun ci => if h : ci < HT_L then (cws' i ⟨ci, h⟩).val else 0)
                  (htSavedChains v l2 (wotsLeafOfPos l2 pos).tree (wotsLeafOfPos l2 pos).leaf (cws' i)) (htHiCap l2.val) := by
              rintro l1 _ rfl; rfl
            exact hfn _ _ hle.symm
        · rw [hihC, List.reverse_cons, List.append_assoc, List.singleton_append, map_finRange_succ_cons]
          apply congrArg (accC.reverse ++ ·)
          simp only [↓reduceDIte]
          apply congrArg (BitVec.ofNat 23 ctrL :: ·)
          apply List.map_congr_left; intro i _
          have hne0 : ¬ (i.val + 1 = 0) := by omega
          simp only [hne0, ↓reduceDIte, Nat.add_sub_cancel]
  have h5 := hloop 5 le_rfl accNodes [] [] [] allNodes htAuthHi htChainHi ctrsHt (by
    simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one, curMsg, ↓reduceDIte]
    exact hsg)
  rcases h5 with ⟨ctrs, cws, hS, hN, hAH, hCH, hC⟩
  have h0 : ∀ l : Fin 5, (⟨5 - 5 + l.val, by omega⟩ : Fin 5) = l := fun l => Fin.ext (by dsimp only; omega)
  refine ⟨ctrs, cws, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; have hSl := hS l; rw [h0 l] at hSl; exact hSl
  · rw [hN]
    apply congrArg (accNodes ++ ·)
    apply List.flatMap_congr; intro l _; rw [h0 l]
  · rw [hAH, List.nil_append]; unfold canonicalHtAuthHi
    apply List.flatMap_congr; intro l _; rw [h0 l]
  · rw [hCH, List.nil_append]; unfold canonicalHtChainHi
    apply List.flatMap_congr; intro l _; rw [h0 l]
  · simp only [List.reverse_nil, List.nil_append] at hC; exact hC

attribute [local irreducible] signHtLoop

theorem eval_signIdeal_honest {h : Hash} {sk : SecretKey} {msg : Message} {v : CircuitVals}
    {sig : Bytes S_BYTES}
    (hag : AgreesOnCircuit h (skSeedOf sk) v)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig) :
    let r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
    ∃ (ctrFts : Nat) (gd : GoodDigest) (ctrs : Fin 5 → Nat) (cws : Fin 5 → WotsDigits),
      evalWithAnswerFn h (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) = some (ctrFts, gd) ∧
      (∀ l : Fin 5,
        let w := wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩
        evalWithAnswerFn h (searchLoop (fun c => wireHWots l.val w.tree.val w.leaf.val c (siteFull v (honestMsgSite w)))
          (decodeWots l.val) M_WOTS 0) = some (ctrs l, cws l)) ∧
      sig = encodeSig {
        r := r
        nodeLo := canonicalSigNodeLo v gd cws
        hiBits := canonicalSigHiBits v gd cws
        ctrsHt := fun l => BitVec.ofNat 23 (ctrs l)
        ctrFts := BitVec.ofNat 25 ctrFts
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
    have hfr : h (wireForestRoot pos.val (canonicalWctRoots v pos)) = siteFull v (.forestRoot pos) := by
      have hq : wireForestRoot pos.val (canonicalWctRoots v pos) = canonicalQuery v (.forestRoot pos) := by
        unfold canonicalQuery siteQuery parents canonicalWctRoots
        apply congrArg (wireForestRoot pos.val)
        simp only [List.map_map]; rfl
      rw [hq, hag.site]
    rw [hfr] at hsg
    cases hht : evalWithAnswerFn h (signHtLoop (skSeedOf sk) D_LAYERS pos.val (siteFull v (.forestRoot pos))
        (canonicalWctNodes v pos coords) [] [] []) with
    | none => rw [hht] at hsg; simp at hsg
    | some htRes =>
      rw [hht] at hsg
      rcases htRes with ⟨allNodes, htAuthHi, htChainHi, ctrsHt⟩
      simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsg
      obtain ⟨ctrs, cws, hS, hN, hAH, hCH, hC⟩ :=
        eval_signHtLoop_honest hag pos _ allNodes htAuthHi htChainHi ctrsHt hht
      refine ⟨ctrFts, (posBv, coords), ctrs, cws, hf, hS, ?_⟩
      rw [← hsg]
      apply congrArg encodeSig
      have hnodeLo : (fun k : Fin TOTAL_NODES => nodeLo (allNodes.getD k.val 0)) =
          canonicalSigNodeLo v (posBv, coords) cws := by
        funext k; simp only [canonicalSigNodeLo, canonicalSigNodesList, hN, pos]
      have hhiBits : bitVecOfFn HI_BITS (fun i =>
            (canonicalWctAuthHi v pos coords ++ htAuthHi ++ canonicalWctChainHi v pos coords ++ htChainHi).getD i false) =
          canonicalSigHiBits v (posBv, coords) cws := by
        simp only [canonicalSigHiBits, canonicalSigHiList, hAH, hCH, pos]
      have hctrs : (fun l : Fin D_LAYERS => ctrsHt.getD l.val 0) =
          fun l => BitVec.ofNat 23 (ctrs l) := by
        funext l
        rw [hC, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp only [List.length_map, List.length_finRange]; exact l.isLt),
            Option.getD_some, List.getElem_map, List.getElem_finRange]
        rfl
      change ({ r := r, nodeLo := fun k => nodeLo (allNodes.getD k.val 0),
                hiBits := bitVecOfFn HI_BITS (fun i =>
                  (canonicalWctAuthHi v pos coords ++ htAuthHi ++ canonicalWctChainHi v pos coords ++ htChainHi).getD i false),
                ctrsHt := fun l => ctrsHt.getD l.val 0,
                ctrFts := BitVec.ofNat 25 ctrFts } : ParsedSig) =
             { r := r, nodeLo := canonicalSigNodeLo v (posBv, coords) cws,
                hiBits := canonicalSigHiBits v (posBv, coords) cws,
                ctrsHt := fun l => BitVec.ofNat 23 (ctrs l),
                ctrFts := BitVec.ofNat 25 ctrFts }
      rw [hnodeLo, hhiBits, hctrs]
      rfl

/-! ### 4. Deterministic Forgery Localization (`localize_forgery`) -/

/-- WCT single-tree covering for tree `j`: every chain coordinate `i ∈ Fin (wctLc j)` of `target`
    is dominated by some previously signed `(child, rank)` pair at the same child leaf. -/
def wctCoordCovered (j : Fin 5) (seq : List (Fin 512 × Fin (wctM j.val)))
    (target : Fin 512 × Fin (wctM j.val)) : Prop :=
  ∀ i : Fin (wctLc j.val), ∃ x ∈ seq, x.1 = target.1 ∧
    wctUnrankFun j.val target.2 i.val ≤ wctUnrankFun j.val x.2 i.val

/-- WCT forest covering: all 5 trees of `gd` are covered by previously signed digests at `gd.1`. -/
def wctDigestCovered (history : List GoodDigest) (gd : GoodDigest) : Prop :=
  ∀ j : Fin 5, wctCoordCovered j ((history.filter (fun h => h.1 = gd.1)).map (fun h => h.2 j)) (gd.2 j)

/-- Soundness invariants on a fixed oracle `h` and planted circuit `v` sufficient for
    deterministic forgery localization and canonical signature reconstruction. -/
structure GoodVerificationRun (h : Hash) (v : CircuitVals) (disclosed : Label → Prop)
    (signedWots : WotsLeaf → Option (Nat × WotsDigits))
    (signedDigests : List GoodDigest) : Prop where
  circuitBind :
    ∀ q s xs, frame q = some (s, xs) →
      siteAnsEq s (h q) v →
      xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, disclosed u
  wotsBind :
    ∀ (w : WotsLeaf) (ctr : Nat) (nd : BitVec 256) (ctr0 : Nat) (cw0 : WotsDigits),
      signedWots w = some (ctr0, cw0) →
      decodeWots w.l.val (h (wireHWots w.l.val w.tree.val w.leaf.val ctr nd)) = some cw0 →
      ctr % 2 ^ 24 = ctr0 % 2 ^ 24 ∧ nd = siteFull v (honestMsgSite w)
  signedWotsValid :
    ∀ (w : WotsLeaf) (ctr0 : Nat) (cw0 : WotsDigits),
      signedWots w = some (ctr0, cw0) → wotsSum cw0 = htV w.l.val ∧ wotsOddCount cw0 ≤ WOTS_MAX_OC
  htDisclosed :
    ∀ (w : WotsLeaf) (ci : Fin 20) (st : Nat) (hst : st ≤ 71),
      disclosed (htChainLabel w.l w.tree w.leaf ci st hst) →
      ∃ ctr0 cw0, signedWots w = some (ctr0, cw0) ∧ 71 - (cw0 ci).val ≤ st
  wctDisclosed :
    ∀ (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (ci : Fin (wctLc j.val))
      (st : Nat) (hst : st ≤ wctWc j.val - 1),
      disclosed (wctChainLabel j pos child ci st hst) →
      ∃ gd ∈ signedDigests, gd.1.toNat = pos.val ∧ (gd.2 j).1 = child ∧
        wctWc j.val - 1 - wctUnrankFun j.val (gd.2 j).2 ci.val ≤ st

private theorem siteQuery_wctF (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512)
    (ci : Fin (wctLc j.val)) (step : Fin (wctWc j.val - 1)) (nd : Node) :
    siteQuery (.wctF j pos child ci step) [nd] =
      wireF true j.val pos.val child.val ci.val step.val nd := by
  simp only [siteQuery, List.getD_cons_zero]

private theorem siteQuery_htF (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin 20) (step : Fin 71) (nd : Node) :
    siteQuery (.htF l tree leaf ci step) [nd] =
      wireF false l.val tree.val leaf.val ci.val step.val nd := by
  simp only [siteQuery, List.getD_cons_zero]

private theorem siteQuery_wctH (j : Fin 5) (pos : Fin (2 ^ 43))
    (h : Fin 9) (idx : Fin (2 ^ (8 - h.val))) (left right : Node) :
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
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (ci : Fin (wctLc j.val)) :
    ∀ steps start (hst : start + steps ≤ wctWc j.val - 1) (nd : Node),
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
        (ansNodeParity ((start + 1) % 2 == 1) (h (wireF true j.val pos.val child.val ci.val start nd)))) =
        labelNode v (wctChainLabel j pos child ci (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : disclosed (wctChainLabel j pos child ci (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let s : Site := .wctF j pos child ci ⟨start, by omega⟩
    have hfr : frame (wireF true j.val pos.val child.val ci.val start nd) = some (s, [nd]) := by
      rw [← siteQuery_wctF j pos child ci ⟨start, by omega⟩ nd]
      exact frame_siteQuery s [nd] rfl
    have hmatch : siteAnsEq s (h (wireF true j.val pos.val child.val ci.val start nd)) v := by
      have hnot : siteKind s ≠ .b256 := by simp only [s, siteKind]; split_ifs <;> decide
      have hpar : ((start + 1) % 2 == 1) = decide (siteKind s = .b129) := by
        simp only [s, siteKind]; by_cases hp : (start + 1) % 2 = 1 <;> simp [hp]
      rw [← ansNodeParity_eq_siteNode_iff hnot, ← hpar]
      exact hmid
    obtain ⟨hxs, hpd⟩ := hrun.circuitBind _ s [nd] hfr hmatch
    simp only [s, parents, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxs
    exact ⟨hxs, hpd _ (by simp [s, parents])⟩

theorem chainM_ht_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin 20) :
    ∀ steps start (hst : start + steps ≤ 71) (nd : Node),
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
        (ansNodeParity ((start + 1) % 2 == 1) (h (wireF false l.val tree.val leaf.val ci.val start nd)))) =
        labelNode v (htChainLabel l tree leaf ci (start + 1 + steps) (by omega)) := by
      rw [heq]; simp only [hadd]
    have hstepDisc : disclosed (htChainLabel l tree leaf ci (start + 1 + steps) (by omega)) := by
      simpa only [hadd] using hdisc
    obtain ⟨hmid, _⟩ := ih (start + 1) (by omega) _ hstepEq hstepDisc
    let s : Site := .htF l tree leaf ci ⟨start, by omega⟩
    have hfr : frame (wireF false l.val tree.val leaf.val ci.val start nd) = some (s, [nd]) := by
      rw [← siteQuery_htF l tree leaf ci ⟨start, by omega⟩ nd]
      exact frame_siteQuery s [nd] rfl
    have hmatch : siteAnsEq s (h (wireF false l.val tree.val leaf.val ci.val start nd)) v := by
      have hnot : siteKind s ≠ .b256 := by simp only [s, siteKind]; split_ifs <;> decide
      have hpar : ((start + 1) % 2 == 1) = decide (siteKind s = .b129) := by
        simp only [s, siteKind]; by_cases hp : (start + 1) % 2 = 1 <;> simp [hp]
      rw [← ansNodeParity_eq_siteNode_iff hnot, ← hpar]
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
    ∀ (auth : List Node) (lvl nidx : Nat) (hl : lvl + auth.length ≤ 9)
      (hn : nidx < 2 ^ (9 - lvl)) (curRaw : BitVec 256),
      siteAnsEq (wctTreeLabel j pos (lvl + auth.length) (nidx / 2 ^ auth.length) hl
          (by have := div_pow_lt hn (by omega : auth.length ≤ 9 - lvl)
              rwa [show 9 - lvl - auth.length = 9 - (lvl + auth.length) by omega] at this))
        (evalWithAnswerFn h (authClimbM true j.val pos.val lvl nidx curRaw auth)) v →
      siteAnsEq (wctTreeLabel j pos lvl nidx (by omega) hn) curRaw v ∧
      auth = (List.finRange auth.length).map fun i =>
        siteNode v (wctTreeLabel j pos (lvl + i.val) (siblingIdx (nidx / 2 ^ i.val)) (by omega)
          (by have := siblingIdx_div_pow_lt hn (by omega : i.val < 9 - lvl)
              rwa [show 9 - lvl - i.val = 9 - (lvl + i.val) by omega] at this)) := by
  intro auth
  induction auth with
  | nil =>
    intro lvl nidx hl hn curRaw heq
    simp only [authClimbM, evalWithAnswerFn_pure, List.length_nil, Nat.add_zero, pow_zero,
      Nat.div_one] at heq
    exact ⟨heq, rfl⟩
  | cons sib rest ih =>
    intro lvl nidx hl hn curRaw heq
    have hl' : lvl + rest.length + 1 ≤ 9 := by simp only [List.length_cons] at hl; omega
    simp only [authClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hn2 : nidx / 2 < 2 ^ (9 - (lvl + 1)) := by
      have := div_pow_lt hn (by omega : 1 ≤ 9 - lvl)
      rw [show 9 - (lvl + 1) = 9 - lvl - 1 by omega]
      exact this
    set cur := ansNodeParity (lvl % 2 == 1) curRaw
    set left := if nidx % 2 = 0 then cur else sib
    set right := if nidx % 2 = 0 then sib else cur
    have hpair : (if nidx % 2 = 0 then (cur, sib) else (sib, cur)) = (left, right) := by
      by_cases hmod : nidx % 2 = 0 <;> simp [left, right, hmod]
    rw [hpair] at heq
    dsimp only at heq
    have hEqNext :
        siteAnsEq (wctTreeLabel j pos (lvl + 1 + rest.length) ((nidx / 2) / 2 ^ rest.length) (by omega)
          (by have := div_pow_lt hn2 (by omega : rest.length ≤ 9 - (lvl + 1))
              rwa [show 9 - (lvl + 1) - rest.length = 9 - (lvl + 1 + rest.length) by omega] at this))
          (evalWithAnswerFn h (authClimbM true j.val pos.val (lvl + 1) (nidx / 2)
            (h (wireH true j.val pos.val (nidx / 2) (lvl + 1) left right)) rest)) v := by
      have h1 : lvl + (sib :: rest).length = lvl + 1 + rest.length := by simp; omega
      have h2 : nidx / 2 ^ (sib :: rest).length = (nidx / 2) / 2 ^ rest.length := by
        rw [Nat.div_div_eq_div_mul, List.length_cons, pow_succ']
      have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ 9) (ha2 : a2 ≤ 9)
          (hb1 : b1 < 2 ^ (9 - a1)) (hb2 : b2 < 2 ^ (9 - a2)),
          a1 = a2 → b1 = b2 →
          wctTreeLabel j pos a1 b1 ha1 hb1 = wctTreeLabel j pos a2 b2 ha2 hb2 := by
        rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
      rw [← hfn _ _ _ _ _ _ _ _ h1 h2]
      exact heq
    obtain ⟨hmid, hrest⟩ := ih (lvl + 1) (nidx / 2) (by omega) hn2 _ hEqNext
    let hFin : Fin 9 := ⟨lvl, by omega⟩
    let idxFin : Fin (2 ^ (8 - hFin.val)) :=
      ⟨nidx / 2, by rw [show 8 - hFin.val = 9 - (lvl + 1) by dsimp only [hFin]; omega]; exact hn2⟩
    let s : Site := .wctH j pos hFin idxFin
    have hfr : frame (wireH true j.val pos.val (nidx / 2) (lvl + 1) left right) = some (s, [left, right]) := by
      have hsq : siteQuery s [left, right] = wireH true j.val pos.val (nidx / 2) (lvl + 1) left right :=
        siteQuery_wctH j pos hFin idxFin left right
      rw [← hsq]
      exact frame_siteQuery s [left, right] rfl
    obtain ⟨hxs, _⟩ := hrun.circuitBind _ s [left, right] hfr hmid
    simp only [s, parents, List.map_cons, List.map_nil, labelNode, List.cons.injEq, and_true] at hxs
    rcases hxs with ⟨hleftEq, hrightEq⟩
    have hfn : ∀ (b1 b2 : Nat) (hb1 : b1 < 2 ^ (9 - lvl)) (hb2 : b2 < 2 ^ (9 - lvl)),
        b1 = b2 → wctTreeLabel j pos lvl b1 (by omega) hb1 = wctTreeLabel j pos lvl b2 (by omega) hb2 := by
      rintro b1 _ _ _ rfl; rfl
    have hcurSib : cur = siteNode v (wctTreeLabel j pos lvl nidx (by omega) hn) ∧
        sib = siteNode v (wctTreeLabel j pos lvl (siblingIdx nidx) (by omega) (siblingIdx_lt_pow (by omega) hn)) := by
      by_cases hmod : nidx % 2 = 0
      · have he1 : 2 * (nidx / 2) = nidx := by omega
        have he2 : 2 * (nidx / 2) + 1 = siblingIdx nidx := by unfold siblingIdx; simp [hmod]; omega
        simp only [left, right, hmod, ↓reduceIte] at hleftEq hrightEq
        exact ⟨hleftEq.trans (congrArg (siteNode v) (hfn _ _ _ _ he1)),
               hrightEq.trans (congrArg (siteNode v) (hfn _ _ _ _ he2))⟩
      · have he1 : 2 * (nidx / 2) = siblingIdx nidx := by unfold siblingIdx; simp [hmod]; omega
        have he2 : 2 * (nidx / 2) + 1 = nidx := by omega
        simp only [left, right, hmod, ↓reduceIte] at hleftEq hrightEq
        exact ⟨hrightEq.trans (congrArg (siteNode v) (hfn _ _ _ _ he2)),
               hleftEq.trans (congrArg (siteNode v) (hfn _ _ _ _ he1))⟩
    have hcurAns : siteAnsEq (wctTreeLabel j pos lvl nidx (by omega) hn) curRaw v := by
      have hk := siteKind_wctTreeLabel j pos lvl nidx (by omega) hn
      have hnot : siteKind (wctTreeLabel j pos lvl nidx (by omega) hn) ≠ .b256 := by
        rw [hk]; split_ifs <;> decide
      have hpar : (lvl % 2 == 1) = decide (siteKind (wctTreeLabel j pos lvl nidx (by omega) hn) = .b129) := by
        rw [hk]; by_cases hp : lvl % 2 = 1 <;> simp [hp]
      rw [← ansNodeParity_eq_siteNode_iff hnot, ← hpar]
      exact hcurSib.1
    refine ⟨hcurAns, ?_⟩
    rw [map_finRange_cons_length]
    apply congrArg₂ List.cons
    · simpa only [Nat.add_zero, pow_zero, Nat.div_one] using hcurSib.2
    · refine hrest.trans (List.map_congr_left fun i _ => ?_)
      have h1 : lvl + 1 + i.val = lvl + (i.val + 1) := by omega
      have h2 : siblingIdx ((nidx / 2) / 2 ^ i.val) = siblingIdx (nidx / 2 ^ (i.val + 1)) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      have hfn2 : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ 9) (ha2 : a2 ≤ 9)
          (hb1 : b1 < 2 ^ (9 - a1)) (hb2 : b2 < 2 ^ (9 - a2)),
          a1 = a2 → b1 = b2 →
          wctTreeLabel j pos a1 b1 ha1 hb1 = wctTreeLabel j pos a2 b2 ha2 hb2 := by
        rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
      exact congrArg (siteNode v) (hfn2 _ _ _ _ _ _ _ _ h1 h2)

theorem authClimbM_ht_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) :
    ∀ (auth : List Node) (lvl nidx : Nat) (hl : lvl + auth.length ≤ htHeight l.val)
      (hn : nidx < 2 ^ (htHeight l.val - lvl)) (curRaw : BitVec 256),
      siteAnsEq (htTreeLabel l tree (lvl + auth.length) (nidx / 2 ^ auth.length) hl
          (by have := div_pow_lt hn (by omega : auth.length ≤ htHeight l.val - lvl)
              rwa [show htHeight l.val - lvl - auth.length = htHeight l.val - (lvl + auth.length) by omega] at this))
        (evalWithAnswerFn h (authClimbM false l.val tree.val lvl nidx curRaw auth)) v →
      siteAnsEq (htTreeLabel l tree lvl nidx (by omega) hn) curRaw v ∧
      auth = (List.finRange auth.length).map fun i =>
        siteNode v (htTreeLabel l tree (lvl + i.val) (siblingIdx (nidx / 2 ^ i.val)) (by omega)
          (by have := siblingIdx_div_pow_lt hn (by omega : i.val < htHeight l.val - lvl)
              rwa [show htHeight l.val - lvl - i.val = htHeight l.val - (lvl + i.val) by omega] at this)) := by
  intro auth
  induction auth with
  | nil =>
    intro lvl nidx hl hn curRaw heq
    simp only [authClimbM, evalWithAnswerFn_pure, List.length_nil, Nat.add_zero, pow_zero,
      Nat.div_one] at heq
    exact ⟨heq, rfl⟩
  | cons sib rest ih =>
    intro lvl nidx hl hn curRaw heq
    have hl' : lvl + rest.length + 1 ≤ htHeight l.val := by simp only [List.length_cons] at hl; omega
    simp only [authClimbM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
    have hn2 : nidx / 2 < 2 ^ (htHeight l.val - (lvl + 1)) := by
      have := div_pow_lt hn (by omega : 1 ≤ htHeight l.val - lvl)
      rw [show htHeight l.val - (lvl + 1) = htHeight l.val - lvl - 1 by omega]
      exact this
    set cur := ansNodeParity (lvl % 2 == 1) curRaw
    set left := if nidx % 2 = 0 then cur else sib
    set right := if nidx % 2 = 0 then sib else cur
    have hpair : (if nidx % 2 = 0 then (cur, sib) else (sib, cur)) = (left, right) := by
      by_cases hmod : nidx % 2 = 0 <;> simp [left, right, hmod]
    rw [hpair] at heq
    dsimp only at heq
    have hEqNext :
        siteAnsEq (htTreeLabel l tree (lvl + 1 + rest.length) ((nidx / 2) / 2 ^ rest.length) (by omega)
          (by have := div_pow_lt hn2 (by omega : rest.length ≤ htHeight l.val - (lvl + 1))
              rwa [show htHeight l.val - (lvl + 1) - rest.length = htHeight l.val - (lvl + 1 + rest.length) by omega] at this))
          (evalWithAnswerFn h (authClimbM false l.val tree.val (lvl + 1) (nidx / 2)
            (h (wireH false l.val tree.val (nidx / 2) (lvl + 1) left right)) rest)) v := by
      have h1 : lvl + (sib :: rest).length = lvl + 1 + rest.length := by simp; omega
      have h2 : nidx / 2 ^ (sib :: rest).length = (nidx / 2) / 2 ^ rest.length := by
        rw [Nat.div_div_eq_div_mul, List.length_cons, pow_succ']
      have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
          (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
          a1 = a2 → b1 = b2 →
          htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
        rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
      rw [← hfn _ _ _ _ _ _ _ _ h1 h2]
      exact heq
    obtain ⟨hmid, hrest⟩ := ih (lvl + 1) (nidx / 2) (by omega) hn2 _ hEqNext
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
    simp only [s, parents, List.map_cons, List.map_nil, labelNode, List.cons.injEq, and_true] at hxs
    rcases hxs with ⟨hleftEq, hrightEq⟩
    have hfn : ∀ (b1 b2 : Nat) (hb1 : b1 < 2 ^ (htHeight l.val - lvl)) (hb2 : b2 < 2 ^ (htHeight l.val - lvl)),
        b1 = b2 → htTreeLabel l tree lvl b1 (by omega) hb1 = htTreeLabel l tree lvl b2 (by omega) hb2 := by
      rintro b1 _ _ _ rfl; rfl
    have hcurSib : cur = siteNode v (htTreeLabel l tree lvl nidx (by omega) hn) ∧
        sib = siteNode v (htTreeLabel l tree lvl (siblingIdx nidx) (by omega) (siblingIdx_lt_pow (by omega) hn)) := by
      by_cases hmod : nidx % 2 = 0
      · have he1 : 2 * (nidx / 2) = nidx := by omega
        have he2 : 2 * (nidx / 2) + 1 = siblingIdx nidx := by unfold siblingIdx; simp [hmod]; omega
        simp only [left, right, hmod, ↓reduceIte] at hleftEq hrightEq
        exact ⟨hleftEq.trans (congrArg (siteNode v) (hfn _ _ _ _ he1)),
               hrightEq.trans (congrArg (siteNode v) (hfn _ _ _ _ he2))⟩
      · have he1 : 2 * (nidx / 2) = siblingIdx nidx := by unfold siblingIdx; simp [hmod]; omega
        have he2 : 2 * (nidx / 2) + 1 = nidx := by omega
        simp only [left, right, hmod, ↓reduceIte] at hleftEq hrightEq
        exact ⟨hrightEq.trans (congrArg (siteNode v) (hfn _ _ _ _ he2)),
               hleftEq.trans (congrArg (siteNode v) (hfn _ _ _ _ he1))⟩
    have hcurAns : siteAnsEq (htTreeLabel l tree lvl nidx (by omega) hn) curRaw v := by
      have hk := siteKind_htTreeLabel_lt l tree lvl nidx (by omega) hn
      have hnot : siteKind (htTreeLabel l tree lvl nidx (by omega) hn) ≠ .b256 := by
        rw [hk]; split_ifs <;> decide
      have hpar : (lvl % 2 == 1) = decide (siteKind (htTreeLabel l tree lvl nidx (by omega) hn) = .b129) := by
        rw [hk]; by_cases hp : lvl % 2 = 1 <;> simp [hp]
      rw [← ansNodeParity_eq_siteNode_iff hnot, ← hpar]
      exact hcurSib.1
    refine ⟨hcurAns, ?_⟩
    rw [map_finRange_cons_length]
    apply congrArg₂ List.cons
    · simpa only [Nat.add_zero, pow_zero, Nat.div_one] using hcurSib.2
    · refine hrest.trans (List.map_congr_left fun i _ => ?_)
      have h1 : lvl + 1 + i.val = lvl + (i.val + 1) := by omega
      have h2 : siblingIdx ((nidx / 2) / 2 ^ i.val) = siblingIdx (nidx / 2 ^ (i.val + 1)) := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      have hfn2 : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
          (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
          a1 = a2 → b1 = b2 →
          htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
        rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
      exact congrArg (siteNode v) (hfn2 _ _ _ _ _ _ _ _ h1 h2)

theorem verifyTreeM_wct_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (j : Fin 5) (pos : Fin (2 ^ 43)) (child : Fin 512) (rank : Fin (wctM j.val))
    (chains auth : List Node) (hchLen : chains.length = wctLc j.val) (hauthLen : auth.length = 9)
    (hroot : siteAnsEq (.wctH j pos ⟨8, by decide⟩ ⟨0, by decide⟩)
        (evalWithAnswerFn h (verifyTreeM true j.val pos.val child.val WCT_HC
          (wctUnrankFun j.val rank) chains auth)) v) :
    auth = wctAuthPath v j pos child 9 le_rfl ∧
    chains = wctSavedChains v j pos child rank ∧
    ∀ ci : Fin (wctLc j.val),
      disclosed (wctChainLabel j pos child ci (wctWc j.val - 1 - wctUnrankFun j.val rank ci.val) (Nat.sub_le _ _)) := by
  set vf := wctUnrankFun j.val rank
  unfold verifyTreeM at hroot
  simp only [treeMaxStep, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hroot
  set endpoints := evalWithAnswerFn h (verifyTreeM.goChains true j.val pos.val child.val vf (wctWc j.val - 1) 0 chains []) with hend_def
  have hclimb : siteAnsEq (wctTreeLabel j pos (0 + auth.length) (child.val / 2 ^ auth.length) (by omega)
        (by rw [hauthLen, Nat.zero_add, Nat.sub_self, pow_zero]; exact Nat.div_lt_of_lt_mul (by rw [mul_one]; exact child.isLt)))
      (evalWithAnswerFn h (authClimbM true j.val pos.val 0 child.val
        (h (wireWctLeaf j.val pos.val child.val endpoints)) auth)) v := by
    have hdiv : child.val / 2 ^ auth.length = 0 := Nat.div_eq_of_lt (by rw [hauthLen]; exact child.isLt)
    have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ 9) (ha2 : a2 ≤ 9)
        (hb1 : b1 < 2 ^ (9 - a1)) (hb2 : b2 < 2 ^ (9 - a2)),
        a1 = a2 → b1 = b2 →
        wctTreeLabel j pos a1 b1 ha1 hb1 = wctTreeLabel j pos a2 b2 ha2 hb2 := by
      rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
    rw [hfn _ 9 _ 0 _ le_rfl _ (by decide) (by omega) hdiv]
    exact hroot
  obtain ⟨hleafAns, hauthEq⟩ := authClimbM_wct_backward hrun j pos auth 0 child.val (by omega)
    (by simp only [Nat.sub_zero]; exact child.isLt) _ hclimb
  have hendSpec := eval_goChains_spec h true j.val pos.val child.val (wctWc j.val - 1) vf chains 0 []
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add] at hendSpec
  rw [← hend_def] at hendSpec
  have hendLen : endpoints.length = wctLc j.val := by rw [hendSpec]; simp [hchLen]
  let sLeaf : Site := .wctLeaf j pos child
  have hfrLeaf : frame (wireWctLeaf j.val pos.val child.val endpoints) = some (sLeaf, endpoints) :=
    frame_siteQuery sLeaf endpoints (by simp [sLeaf, hendLen])
  obtain ⟨hendEq, hendDisc⟩ := hrun.circuitBind _ sLeaf endpoints hfrLeaf hleafAns
  have hchainsStep : ∀ ci : Fin (wctLc j.val),
      chains[ci.val]'(by omega) = labelNode v (wctChainLabel j pos child ci (wctWc j.val - 1 - vf ci.val) (Nat.sub_le _ _)) ∧
      disclosed (wctChainLabel j pos child ci (wctWc j.val - 1 - vf ci.val) (Nat.sub_le _ _)) := by
    intro ci
    have hciLen : ci.val < endpoints.length := by omega
    have hget : endpoints[ci.val]'hciLen = labelNode v (wctChainLabel j pos child ci (wctWc j.val - 1) le_rfl) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendEq
      simp only [List.getElem?_eq_getElem hciLen, sLeaf, parents, List.getElem?_map,
        List.getElem?_eq_getElem (by simp : ci.val < (List.finRange (wctLc j.val)).length),
        List.getElem_finRange, Option.map_some, Option.some.injEq] at hg
      exact hg
    have hget2 : endpoints[ci.val]'hciLen =
        evalWithAnswerFn h (chainM true j.val pos.val child.val ci.val
          (wctWc j.val - 1 - vf ci.val) (vf ci.val) (chains[ci.val]'(by omega))) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendSpec
      have hfinLen : ci.val < (List.finRange chains.length).length := by simp [hchLen]
      rw [List.getElem?_eq_getElem hciLen, List.getElem?_map, List.getElem?_eq_getElem hfinLen,
          List.getElem_finRange, Option.map_some] at hg
      simpa only [Fin.val_cast] using Option.some.inj hg
    have hvLe : vf ci.val ≤ wctWc j.val - 1 := by
      dsimp only [vf]
      have := wctUnrankFun_lt j.val rank ci.isLt; omega
    have hadd : wctWc j.val - 1 - vf ci.val + vf ci.val = wctWc j.val - 1 := by omega
    have hchEq : evalWithAnswerFn h (chainM true j.val pos.val child.val ci.val
        (wctWc j.val - 1 - vf ci.val) (vf ci.val) (chains[ci.val]'(by omega))) =
        labelNode v (wctChainLabel j pos child ci (wctWc j.val - 1 - vf ci.val + vf ci.val) (by omega)) := by
      rw [← hget2, hget]; simp only [hadd]
    have hdiscEnd : disclosed (wctChainLabel j pos child ci (wctWc j.val - 1 - vf ci.val + vf ci.val) (by omega)) := by
      have hm : wctChainLabel j pos child ci (wctWc j.val - 1) le_rfl ∈ parents sLeaf := by
        simp only [sLeaf, parents, List.mem_map]
        exact ⟨ci, List.mem_finRange ci, rfl⟩
      simpa only [hadd] using hendDisc _ hm
    exact chainM_wct_backward hrun j pos child ci (vf ci.val) (wctWc j.val - 1 - vf ci.val) (by omega) _ hchEq hdiscEnd
  refine ⟨?_, ?_, fun ci => (hchainsStep ci).2⟩
  · rw [hauthEq]; unfold wctAuthPath
    apply map_finRange_congr hauthLen
    intro i hi
    simp only [Nat.zero_add]
  · apply List.ext_getElem
    · simp [hchLen, wctSavedChains, wctSavedChainsOfFn]
    · intro i h1 h2
      simp only [wctSavedChains, wctSavedChainsOfFn, List.getElem_map, List.getElem_finRange]
      exact (hchainsStep ⟨i, by omega⟩).1

theorem verifyTreeM_ht_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (l : Fin 5) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val)) (vHt : WotsDigits)
    (chains auth : List Node) (hchLen : chains.length = 20) (hauthLen : auth.length = htHeight l.val)
    (hroot : siteAnsEq (htTreeLabel l tree (htHeight l.val) 0 le_rfl (by simp))
        (evalWithAnswerFn h (verifyTreeM false l.val tree.val leaf.val (htHeight l.val)
          (fun ci => if hi : ci < HT_L then (vHt ⟨ci, hi⟩).val else 0) chains auth)) v) :
    auth = htAuthPath v l tree leaf (htHeight l.val) le_rfl ∧
    chains = htSavedChains v l tree leaf vHt ∧
    ∀ ci : Fin 20, disclosed (htChainLabel l tree leaf ci (71 - (vHt ci).val) (Nat.sub_le _ _)) := by
  set vf : Nat → Nat := fun ci => if hi : ci < HT_L then (vHt ⟨ci, hi⟩).val else 0
  unfold verifyTreeM at hroot
  simp only [treeMaxStep, Bool.false_eq_true, ↓reduceIte, HT_W, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hroot
  set endpoints := evalWithAnswerFn h (verifyTreeM.goChains false l.val tree.val leaf.val vf 71 0 chains []) with hend_def
  have hclimb : siteAnsEq (htTreeLabel l tree (0 + auth.length) (leaf.val / 2 ^ auth.length) (by omega)
        (by rw [hauthLen, Nat.zero_add, Nat.sub_self, pow_zero]; exact Nat.div_lt_of_lt_mul (by rw [mul_one]; exact leaf.isLt)))
      (evalWithAnswerFn h (authClimbM false l.val tree.val 0 leaf.val
        (h (wireWotsLeaf l.val tree.val leaf.val endpoints)) auth)) v := by
    have hdiv : leaf.val / 2 ^ auth.length = 0 := Nat.div_eq_of_lt (by rw [hauthLen]; exact leaf.isLt)
    have hfn : ∀ (a1 a2 b1 b2 : Nat) (ha1 : a1 ≤ htHeight l.val) (ha2 : a2 ≤ htHeight l.val)
        (hb1 : b1 < 2 ^ (htHeight l.val - a1)) (hb2 : b2 < 2 ^ (htHeight l.val - a2)),
        a1 = a2 → b1 = b2 →
        htTreeLabel l tree a1 b1 ha1 hb1 = htTreeLabel l tree a2 b2 ha2 hb2 := by
      rintro a1 _ b1 _ _ _ _ _ rfl rfl; rfl
    rw [hfn _ (htHeight l.val) _ 0 _ le_rfl _ (by simp) (by omega) hdiv]
    exact hroot
  obtain ⟨hleafAns, hauthEq⟩ := authClimbM_ht_backward hrun l tree auth 0 leaf.val (by omega)
    (by simp only [Nat.sub_zero]; exact leaf.isLt) _ hclimb
  have hendSpec := eval_goChains_spec h false l.val tree.val leaf.val 71 vf chains 0 []
  simp only [List.reverse_nil, List.nil_append, Nat.zero_add] at hendSpec
  rw [← hend_def] at hendSpec
  have hendLen : endpoints.length = 20 := by rw [hendSpec]; simp [hchLen]
  let sLeaf : Site := .htLeaf l tree leaf
  have hfrLeaf : frame (wireWotsLeaf l.val tree.val leaf.val endpoints) = some (sLeaf, endpoints) :=
    frame_siteQuery sLeaf endpoints (by simp [sLeaf, hendLen])
  obtain ⟨hendEq, hendDisc⟩ := hrun.circuitBind _ sLeaf endpoints hfrLeaf hleafAns
  have hchainsStep : ∀ ci : Fin 20,
      chains[ci.val]'(by omega) = labelNode v (htChainLabel l tree leaf ci (71 - (vHt ci).val) (Nat.sub_le _ _)) ∧
      disclosed (htChainLabel l tree leaf ci (71 - (vHt ci).val) (Nat.sub_le _ _)) := by
    intro ci
    have hciLen : ci.val < endpoints.length := by omega
    have hget : endpoints[ci.val]'hciLen = labelNode v (htChainLabel l tree leaf ci 71 le_rfl) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendEq
      simp only [List.getElem?_eq_getElem hciLen, sLeaf, parents, List.getElem?_map,
        List.getElem?_eq_getElem (by simp : ci.val < (List.finRange 20).length),
        List.getElem_finRange, Option.map_some, Option.some.injEq] at hg
      exact hg
    have hget2 : endpoints[ci.val]'hciLen =
        evalWithAnswerFn h (chainM false l.val tree.val leaf.val ci.val
          (71 - (vHt ci).val) (vHt ci).val (chains[ci.val]'(by omega))) := by
      have hg := congrArg (fun l : List Node => l[ci.val]?) hendSpec
      have hfinLen : ci.val < (List.finRange chains.length).length := by simp [hchLen]
      rw [List.getElem?_eq_getElem hciLen, List.getElem?_map, List.getElem?_eq_getElem hfinLen,
          List.getElem_finRange, Option.map_some] at hg
      injection hg with hg'
      simp only [Fin.val_cast, vf, HT_L, ci.isLt, ↓reduceDIte] at hg'
      exact hg'
    have hvLe : (vHt ci).val ≤ 71 := by have := (vHt ci).isLt; omega
    have hadd71 : 71 - (vHt ci).val + (vHt ci).val = 71 := by omega
    have hchEq : evalWithAnswerFn h (chainM false l.val tree.val leaf.val ci.val
        (71 - (vHt ci).val) (vHt ci).val (chains[ci.val]'(by omega))) =
        labelNode v (htChainLabel l tree leaf ci (71 - (vHt ci).val + (vHt ci).val) (by omega)) := by
      rw [← hget2, hget]; simp only [hadd71]
    have hdisc71 : disclosed (htChainLabel l tree leaf ci (71 - (vHt ci).val + (vHt ci).val) (by omega)) := by
      have hm : htChainLabel l tree leaf ci 71 le_rfl ∈ parents sLeaf := by
        simp only [sLeaf, parents, List.mem_map]
        exact ⟨ci, List.mem_finRange ci, rfl⟩
      simpa only [hadd71] using hendDisc _ hm
    exact chainM_ht_backward hrun l tree leaf ci (vHt ci).val (71 - (vHt ci).val) (by omega) _ hchEq hdisc71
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

attribute [local irreducible] verifyTreeM

theorem verifyWctLoop_backward (h : Hash) (pos : Nat)
    (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val))
    (nodeLoArr : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS) :
    ∀ (rem : Nat) (hrem : rem ≤ WCT_K) (roots resRoots : List Node),
      evalWithAnswerFn h (verifyWctLoop pos coords nodeLoArr hiBits rem roots) = some resRoots →
      (∀ i : Fin rem,
        let j : Fin 5 := ⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩
        checkHiZero hiBits (wctChainHiBase j.val)
          (oddPrefix (wctUnrankFun j.val (coords j).2) (wctLc j.val)) (wctHiCap j.val) = true) ∧
      resRoots = roots.reverse ++ (List.finRange rem).map fun i =>
        let j : Fin 5 := ⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩
        let (child, rank) := coords j
        let vf := wctUnrankFun j.val rank
        let lc := wctLc j.val
        ansNode (evalWithAnswerFn h (verifyTreeM true j.val pos child.val WCT_HC vf
          (unpackChains nodeLoArr hiBits (wctSigBase j.val) (wctChainHiBase j.val) lc vf)
          (unpackAuth nodeLoArr hiBits (wctSigBase j.val + lc) (wctAuthHiBase j.val) WCT_HC))) := by
  intro rem
  induction rem with
  | zero =>
    intro _ roots resRoots heq
    simp only [verifyWctLoop, evalWithAnswerFn_pure, Option.some.injEq] at heq
    exact ⟨fun i => Fin.elim0 i, by simp [heq]⟩
  | succ rem ih =>
    intro hrem roots resRoots heq
    unfold verifyWctLoop at heq
    set j : Fin 5 := ⟨WCT_K - (rem + 1), by unfold WCT_K at *; omega⟩
    dsimp only at heq
    split_ifs at heq with hchk
    · rw [evalWithAnswerFn_bind] at heq
      obtain ⟨hihChk, hihRoots⟩ := ih (by omega) _ resRoots heq
      have hj0 : (⟨WCT_K - (rem + 1) + 0, by unfold WCT_K at *; omega⟩ : Fin 5) = j :=
        Fin.ext (by dsimp only [j]; omega)
      have hji : ∀ i : Fin rem, (⟨WCT_K - rem + i.val, by unfold WCT_K at *; omega⟩ : Fin 5) =
          ⟨WCT_K - (rem + 1) + (i.val + 1), by unfold WCT_K at *; omega⟩ := fun i =>
        Fin.ext (by dsimp only; unfold WCT_K at *; omega)
      refine ⟨?_, ?_⟩
      · intro i
        by_cases hi : i.val = 0
        · have hle : (⟨WCT_K - (rem + 1) + i.val, by unfold WCT_K at *; omega⟩ : Fin 5) = j :=
            Fin.ext (by dsimp only [j]; omega)
          rw [hle]; exact hchk
        · have hle : (⟨WCT_K - (rem + 1) + i.val, by unfold WCT_K at *; omega⟩ : Fin 5) =
              ⟨WCT_K - rem + (i.val - 1), by unfold WCT_K at *; omega⟩ :=
            Fin.ext (by dsimp only; unfold WCT_K at *; omega)
          rw [hle]; exact hihChk ⟨i.val - 1, by omega⟩
      · rw [hihRoots, List.reverse_cons, List.append_assoc, List.singleton_append, map_finRange_succ_cons]
        apply congrArg (roots.reverse ++ ·)
        apply congrArg₂ List.cons
        · have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
              ansNode (evalWithAnswerFn h (verifyTreeM true j1.val pos (coords j1).1.val WCT_HC
                (wctUnrankFun j1.val (coords j1).2)
                (unpackChains nodeLoArr hiBits (wctSigBase j1.val) (wctChainHiBase j1.val) (wctLc j1.val)
                  (wctUnrankFun j1.val (coords j1).2))
                (unpackAuth nodeLoArr hiBits (wctSigBase j1.val + wctLc j1.val) (wctAuthHiBase j1.val) WCT_HC))) =
              ansNode (evalWithAnswerFn h (verifyTreeM true j2.val pos (coords j2).1.val WCT_HC
                (wctUnrankFun j2.val (coords j2).2)
                (unpackChains nodeLoArr hiBits (wctSigBase j2.val) (wctChainHiBase j2.val) (wctLc j2.val)
                  (wctUnrankFun j2.val (coords j2).2))
                (unpackAuth nodeLoArr hiBits (wctSigBase j2.val + wctLc j2.val) (wctAuthHiBase j2.val) WCT_HC))) := by
            rintro j1 _ rfl; rfl
          exact hfn j _ hj0.symm
        · apply List.map_congr_left; intro i _
          have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
              ansNode (evalWithAnswerFn h (verifyTreeM true j1.val pos (coords j1).1.val WCT_HC
                (wctUnrankFun j1.val (coords j1).2)
                (unpackChains nodeLoArr hiBits (wctSigBase j1.val) (wctChainHiBase j1.val) (wctLc j1.val)
                  (wctUnrankFun j1.val (coords j1).2))
                (unpackAuth nodeLoArr hiBits (wctSigBase j1.val + wctLc j1.val) (wctAuthHiBase j1.val) WCT_HC))) =
              ansNode (evalWithAnswerFn h (verifyTreeM true j2.val pos (coords j2).1.val WCT_HC
                (wctUnrankFun j2.val (coords j2).2)
                (unpackChains nodeLoArr hiBits (wctSigBase j2.val) (wctChainHiBase j2.val) (wctLc j2.val)
                  (wctUnrankFun j2.val (coords j2).2))
                (unpackAuth nodeLoArr hiBits (wctSigBase j2.val + wctLc j2.val) (wctAuthHiBase j2.val) WCT_HC))) := by
            rintro j1 _ rfl; rfl
          exact hfn _ _ (hji i)
    · simp at heq

theorem verifyHtLoop_backward {h : Hash} {v : CircuitVals} {disclosed : Label → Prop}
    {signedWots : WotsLeaf → Option (Nat × WotsDigits)} {signedDigests : List GoodDigest}
    (hrun : GoodVerificationRun h v disclosed signedWots signedDigests)
    (nodeLoArr : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (ctrsHt : Fin D_LAYERS → BitVec 23)
    (pos : Fin (2 ^ 43)) (frRaw topRaw : BitVec 256)
    (hver : evalWithAnswerFn h (verifyHtLoop nodeLoArr hiBits ctrsHt D_LAYERS pos.val frRaw) = some topRaw)
    (htop : topRaw.extractLsb' 0 128 = nodeLo (v.nv topRootSite)) :
    frRaw = siteFull v (.forestRoot pos) ∧
    ∀ l : Fin 5,
      let w := wotsLeafOfPos l pos
      ∃ ctr0 cw0,
        signedWots w = some (ctr0, cw0) ∧
        ctrsHt l = BitVec.ofNat 23 ctr0 ∧
        checkHiZero hiBits (htChainHiBase l.val)
          (oddPrefix (fun ci => if h : ci < HT_L then (cw0 ⟨ci, h⟩).val else 0) HT_L) (htHiCap l.val) = true ∧
        unpackChains nodeLoArr hiBits (htSigBase l.val) (htChainHiBase l.val) HT_L
          (fun ci => if h : ci < HT_L then (cw0 ⟨ci, h⟩).val else 0) =
          htSavedChains v l w.tree w.leaf cw0 ∧
        unpackAuth nodeLoArr hiBits (htSigBase l.val + HT_L) (htAuthHiBase l.val) (htHeight l.val) =
          htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl := by
  let reqMsg : (rem : Nat) → rem ≤ 5 → BitVec 256 → Prop := fun rem hrem raw =>
    if h5 : rem = 5 then raw = siteFull v (.forestRoot pos)
    else if h0 : rem = 0 then siteAnsEq topRootSite raw v
    else
      let prevL : Fin 5 := ⟨4 - rem, by omega⟩
      siteAnsEq (htTreeLabel prevL (wotsLeafOfPos prevL pos).tree (htHeight prevL.val) 0 le_rfl (by simp)) raw v
  let layerOK : Fin 5 → Prop := fun l =>
    let w := wotsLeafOfPos l pos
    ∃ ctr0 cw0,
      signedWots w = some (ctr0, cw0) ∧
      ctrsHt l = BitVec.ofNat 23 ctr0 ∧
      checkHiZero hiBits (htChainHiBase l.val)
        (oddPrefix (fun ci => if h : ci < HT_L then (cw0 ⟨ci, h⟩).val else 0) HT_L) (htHiCap l.val) = true ∧
      unpackChains nodeLoArr hiBits (htSigBase l.val) (htChainHiBase l.val) HT_L
        (fun ci => if h : ci < HT_L then (cw0 ⟨ci, h⟩).val else 0) =
        htSavedChains v l w.tree w.leaf cw0 ∧
      unpackAuth nodeLoArr hiBits (htSigBase l.val + HT_L) (htAuthHiBase l.val) (htHeight l.val) =
        htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl
  have hloop : ∀ (rem : Nat) (hrem : rem ≤ 5) (curRaw : BitVec 256),
      evalWithAnswerFn h (verifyHtLoop nodeLoArr hiBits ctrsHt rem (pos.val / 2 ^ htBitOffset (5 - rem)) curRaw) = some topRaw →
      reqMsg rem hrem curRaw ∧
      ∀ i : Fin rem, layerOK ⟨5 - rem + i.val, by omega⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro _ curRaw heq
      simp only [verifyHtLoop, evalWithAnswerFn_pure, Option.some.injEq] at heq
      subst heq
      refine ⟨?_, fun i => Fin.elim0 i⟩
      simp only [reqMsg, show ¬ (0 = 5) by decide, ↓reduceDIte, siteAnsEq, siteKind_topRootSite]
      exact htop
    | succ rem ih =>
      intro hrem curRaw heq
      unfold verifyHtLoop at heq
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at heq
      set l : Fin 5 := ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS; omega⟩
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
        have hdec : decodeWots l.val (h (wireHWots l.val w.tree.val w.leaf.val (ctrsHt l).toNat curRaw)) = some vHt := hdec0
        dsimp only at heq
        split_ifs at heq with hchk
        · rw [evalWithAnswerFn_bind] at heq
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
          set nextRaw := evalWithAnswerFn h (verifyTreeM false (D_LAYERS - (rem + 1)) w.tree.val w.leaf.val
            (htHeight (D_LAYERS - (rem + 1)))
            (fun ci => if hi : ci < HT_L then (vHt ⟨ci, hi⟩).val else 0)
            (unpackChains nodeLoArr hiBits (htSigBase (D_LAYERS - (rem + 1))) (htChainHiBase (D_LAYERS - (rem + 1))) HT_L
              (fun ci => if hi : ci < HT_L then (vHt ⟨ci, hi⟩).val else 0))
            (unpackAuth nodeLoArr hiBits (htSigBase (D_LAYERS - (rem + 1)) + HT_L) (htAuthHiBase (D_LAYERS - (rem + 1)))
              (htHeight (D_LAYERS - (rem + 1)))))
          rw [htreeNext] at heq
          obtain ⟨hreqNext, hlayersNext⟩ := ih (by omega) nextRaw heq
          have hnextAns : siteAnsEq (htTreeLabel l w.tree (htHeight l.val) 0 le_rfl (by simp)) nextRaw v := by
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
              exact hreqNext
          have hchLen : (unpackChains nodeLoArr hiBits (htSigBase l.val) (htChainHiBase l.val) HT_L
              (fun ci => if hi : ci < HT_L then (vHt ⟨ci, hi⟩).val else 0)).length = 20 := by
            simp [unpackChains_length, HT_L]
          have hauthLen : (unpackAuth nodeLoArr hiBits (htSigBase l.val + HT_L) (htAuthHiBase l.val) (htHeight l.val)).length = htHeight l.val := by
            simp [unpackAuth_length]
          obtain ⟨hauthEq, hchEq, hdiscAll⟩ :=
            verifyTreeM_ht_backward hrun l w.tree w.leaf vHt _ _ hchLen hauthLen hnextAns
          obtain ⟨ctr0, cw0, hsw0, _⟩ := hrun.htDisclosed w ⟨0, by decide⟩ _ (Nat.sub_le _ _) (hdiscAll ⟨0, by decide⟩)
          have hle : ∀ ci : Fin 20, (vHt ci).val ≤ (cw0 ci).val := by
            intro ci
            obtain ⟨ctr0', cw0', hsw', hstepLe⟩ := hrun.htDisclosed w ci _ (Nat.sub_le _ _) (hdiscAll ci)
            rw [hsw0] at hsw'
            injection hsw' with hp
            have hcwEq : cw0 = cw0' := (Prod.mk.inj hp).2
            subst hcwEq
            have h1 := (vHt ci).isLt
            have h2 := (cw0 ci).isLt
            omega
          have hvEq : cw0 = vHt :=
            wots_incomparable l.val (hrun.signedWotsValid w ctr0 cw0 hsw0).1
              ((decodeWots_some_iff l.val _ vHt).mp hdec).2.2.2.1 hle
          subst hvEq
          obtain ⟨hctrMod, hcurEq⟩ := hrun.wotsBind w (ctrsHt l).toNat curRaw ctr0 cw0 hsw0 hdec
          have hctrBv : ctrsHt l = BitVec.ofNat 23 ctr0 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat]
            have hlt : (ctrsHt l).toNat < 2 ^ 23 := (ctrsHt l).isLt
            have hlt24 : (ctrsHt l).toNat < 2 ^ 24 := lt_trans hlt (by decide)
            rw [Nat.mod_eq_of_lt hlt24] at hctrMod
            have hmod23 : (ctrsHt l).toNat % 2 ^ 23 = (ctr0 % 2 ^ 24) % 2 ^ 23 := congrArg (· % 2 ^ 23) hctrMod
            rw [Nat.mod_eq_of_lt hlt] at hmod23
            have hdvd : 2 ^ 23 ∣ 2 ^ 24 := ⟨2, by decide⟩
            rw [Nat.mod_mod_of_dvd ctr0 hdvd] at hmod23
            exact hmod23
          have hlayerL : layerOK l := ⟨ctr0, cw0, hsw0, hctrBv, hchk, hchEq, hauthEq⟩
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
              exact siteAnsEq_siteFull _ v
          · intro i
            by_cases hi : i.val = 0
            · have hle : (⟨5 - (rem + 1) + i.val, by omega⟩ : Fin 5) = l :=
                Fin.ext (by dsimp only [l, D_LAYERS]; omega)
              rw [hle]; exact hlayerL
            · have hle : (⟨5 - (rem + 1) + i.val, by omega⟩ : Fin 5) =
                  ⟨5 - rem + (i.val - 1), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hle]; exact hlayersNext ⟨i.val - 1, by omega⟩
        · simp at heq
  have h5 := hloop 5 le_rfl frRaw (by
    simp only [Nat.sub_self, htBitOffset, pow_zero, Nat.div_one]
    exact hver)
  refine ⟨?_, ?_⟩
  · simpa only [reqMsg, ↓reduceDIte] using h5.1
  · intro l
    have hl0 : (⟨5 - 5 + l.val, by omega⟩ : Fin 5) = l := Fin.ext (by dsimp only; omega)
    have hl := h5.2 l
    rw [hl0] at hl
    exact hl

attribute [local irreducible] verifyWctLoop verifyHtLoop

/-- Deterministic forgery localization and canonical signature reconstruction:
    any accepting signature under `GoodVerificationRun` has its FTS digest covered by `signedDigests`,
    and its 211 node lows, 116 hi-bits, and 5 HT counters are uniquely determined by `(gd, v, signedWots)`. -/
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
      p.nodeLo = canonicalSigNodeLo v gd cws ∧
      p.hiBits = canonicalSigHiBits v gd cws ∧
      p.ctrsHt = (fun l => BitVec.ofNat 23 (ctrs l)) ∧
      sig = encodeSig {
        r := p.r
        nodeLo := canonicalSigNodeLo v gd cws
        hiBits := canonicalSigHiBits v gd cws
        ctrsHt := fun l => BitVec.ofNat 23 (ctrs l)
        ctrFts := p.ctrFts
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
  rw [evalWithAnswerFn_bind] at hver
  let pos : Fin (2 ^ 43) := ⟨posBv.toNat, posBv.isLt⟩
  cases hwct : evalWithAnswerFn h (verifyWctLoop pos.val coords p.nodeLo p.hiBits WCT_K []) with
  | none => rw [hwct] at hver; simp at hver
  | some treeRoots =>
    rw [hwct] at hver
    dsimp only at hver
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_bind] at hver
    set frRaw := h (wireForestRoot pos.val treeRoots)
    cases hht : evalWithAnswerFn h (verifyHtLoop p.nodeLo p.hiBits p.ctrsHt D_LAYERS pos.val frRaw) with
    | none => rw [hht] at hver; simp at hver
    | some topRaw =>
      rw [hht] at hver
      dsimp only at hver
      by_cases htop : topRaw.extractLsb' 0 128 = nodeLo (v.nv topRootSite)
      · obtain ⟨hfrEq, hhtAll⟩ := verifyHtLoop_backward hrun p.nodeLo p.hiBits p.ctrsHt pos frRaw topRaw hht htop
        obtain ⟨hwctZeroRaw, hwctSpec⟩ := verifyWctLoop_backward h pos.val coords p.nodeLo p.hiBits WCT_K le_rfl [] treeRoots hwct
        simp only [List.reverse_nil, List.nil_append] at hwctSpec
        have hrootsLen : treeRoots.length = 5 := by rw [hwctSpec]; simp [WCT_K]
        let sFr : Site := .forestRoot pos
        have hfrFrame : frame (wireForestRoot pos.val treeRoots) = some (sFr, treeRoots) :=
          frame_siteQuery sFr treeRoots (by simp [sFr, hrootsLen])
        have hfrMatch : siteAnsEq sFr frRaw v := hfrEq
        obtain ⟨hrootsEq, _⟩ := hrun.circuitBind _ sFr treeRoots hfrFrame hfrMatch
        have hwctZero : ∀ j : Fin 5,
            checkHiZero p.hiBits (wctChainHiBase j.val)
              (oddPrefix (wctUnrankFun j.val (coords j).2) (wctLc j.val)) (wctHiCap j.val) = true := by
          intro j
          have hj0 : (⟨WCT_K - WCT_K + j.val, by unfold WCT_K; omega⟩ : Fin 5) = j :=
            Fin.ext (by dsimp only; unfold WCT_K; omega)
          have h := hwctZeroRaw j
          rwa [hj0] at h
        have hwctPerTree : ∀ j : Fin 5,
            unpackAuth p.nodeLo p.hiBits (wctSigBase j.val + wctLc j.val) (wctAuthHiBase j.val) WCT_HC =
              wctAuthPath v j pos (coords j).1 9 le_rfl ∧
            unpackChains p.nodeLo p.hiBits (wctSigBase j.val) (wctChainHiBase j.val) (wctLc j.val)
              (wctUnrankFun j.val (coords j).2) =
              wctSavedChains v j pos (coords j).1 (coords j).2 ∧
            wctCoordCovered j ((signedDigests.filter (fun d => d.1 = posBv)).map (fun d => d.2 j)) (coords j) := by
          intro j
          have hjLen : j.val < treeRoots.length := by omega
          have hget1 : treeRoots[j.val]'hjLen = v.nv (.wctH j pos ⟨8, by decide⟩ ⟨0, by decide⟩) := by
            have hg := congrArg (fun l : List Node => l[j.val]?) hrootsEq
            simp only [List.getElem?_eq_getElem hjLen, sFr, parents, List.getElem?_map,
              List.getElem?_eq_getElem (by simp : j.val < (List.finRange 5).length),
              List.getElem_finRange, Option.map_some, Option.some.injEq, labelNode, siteNode, siteKind] at hg
            exact hg
          have hget2 : treeRoots[j.val]'hjLen =
              ansNode (evalWithAnswerFn h (verifyTreeM true j.val pos.val (coords j).1.val WCT_HC
                (wctUnrankFun j.val (coords j).2)
                (unpackChains p.nodeLo p.hiBits (wctSigBase j.val) (wctChainHiBase j.val) (wctLc j.val)
                  (wctUnrankFun j.val (coords j).2))
                (unpackAuth p.nodeLo p.hiBits (wctSigBase j.val + wctLc j.val) (wctAuthHiBase j.val) WCT_HC))) := by
            have hg := congrArg (fun l : List Node => l[j.val]?) hwctSpec
            have hfinLen : j.val < (List.finRange WCT_K).length := by simp [WCT_K]
            rw [List.getElem?_eq_getElem hjLen, List.getElem?_map, List.getElem?_eq_getElem hfinLen,
                List.getElem_finRange, Option.map_some] at hg
            injection hg with hg'
            simp only [Fin.val_cast] at hg'
            have hjEq : (⟨WCT_K - WCT_K + j.val, by unfold WCT_K; omega⟩ : Fin 5) = j :=
              Fin.ext (by dsimp only; omega)
            have hfn : ∀ j1 j2 : Fin 5, j1 = j2 →
                ansNode (evalWithAnswerFn h (verifyTreeM true j1.val pos.val (coords j1).1.val WCT_HC
                  (wctUnrankFun j1.val (coords j1).2)
                  (unpackChains p.nodeLo p.hiBits (wctSigBase j1.val) (wctChainHiBase j1.val) (wctLc j1.val)
                    (wctUnrankFun j1.val (coords j1).2))
                  (unpackAuth p.nodeLo p.hiBits (wctSigBase j1.val + wctLc j1.val) (wctAuthHiBase j1.val) WCT_HC))) =
                ansNode (evalWithAnswerFn h (verifyTreeM true j2.val pos.val (coords j2).1.val WCT_HC
                  (wctUnrankFun j2.val (coords j2).2)
                  (unpackChains p.nodeLo p.hiBits (wctSigBase j2.val) (wctChainHiBase j2.val) (wctLc j2.val)
                    (wctUnrankFun j2.val (coords j2).2))
                  (unpackAuth p.nodeLo p.hiBits (wctSigBase j2.val + wctLc j2.val) (wctAuthHiBase j2.val) WCT_HC))) := by
              rintro j1 _ rfl; rfl
            exact hg'.trans (hfn _ _ hjEq)
          have hchLen : (unpackChains p.nodeLo p.hiBits (wctSigBase j.val) (wctChainHiBase j.val) (wctLc j.val)
              (wctUnrankFun j.val (coords j).2)).length = wctLc j.val := by simp [unpackChains_length]
          have hauthLen : (unpackAuth p.nodeLo p.hiBits (wctSigBase j.val + wctLc j.val) (wctAuthHiBase j.val) WCT_HC).length = 9 := by
            simp [unpackAuth_length, WCT_HC]
          have hrootAns : siteAnsEq (.wctH j pos ⟨8, by decide⟩ ⟨0, by decide⟩)
              (evalWithAnswerFn h (verifyTreeM true j.val pos.val (coords j).1.val WCT_HC
                (wctUnrankFun j.val (coords j).2)
                (unpackChains p.nodeLo p.hiBits (wctSigBase j.val) (wctChainHiBase j.val) (wctLc j.val)
                  (wctUnrankFun j.val (coords j).2))
                (unpackAuth p.nodeLo p.hiBits (wctSigBase j.val + wctLc j.val) (wctAuthHiBase j.val) WCT_HC))) v := by
            simp only [siteAnsEq, siteKind]
            exact hget2.symm.trans hget1
          obtain ⟨hauthEq, hchEq, hdiscAll⟩ :=
            verifyTreeM_wct_backward hrun j pos (coords j).1 (coords j).2 _ _ hchLen hauthLen hrootAns
          refine ⟨hauthEq, hchEq, fun ci => ?_⟩
          obtain ⟨gd', hmem, hposEq, hchEq', hstepLe⟩ := hrun.wctDisclosed j pos (coords j).1 ci _ (Nat.sub_le _ _) (hdiscAll ci)
          have hbvEq : gd'.1 = posBv := BitVec.eq_of_toNat_eq hposEq
          refine ⟨gd'.2 j, ?_, hchEq', ?_⟩
          · rw [List.mem_map]
            exact ⟨gd', List.mem_filter.mpr ⟨hmem, decide_eq_true hbvEq⟩, rfl⟩
          · have h1 := wctUnrankFun_lt j.val (coords j).2 ci.isLt
            have h2 := wctUnrankFun_lt j.val (gd'.2 j).2 ci.isLt
            omega
        let ctrs : Fin 5 → Nat := fun l => (hhtAll l).choose
        let cws : Fin 5 → WotsDigits := fun l => (hhtAll l).choose_spec.choose
        have hspec : ∀ l : Fin 5,
            let w := wotsLeafOfPos l pos
            signedWots w = some (ctrs l, cws l) ∧
            p.ctrsHt l = BitVec.ofNat 23 (ctrs l) ∧
            checkHiZero p.hiBits (htChainHiBase l.val)
              (oddPrefix (fun ci => if h : ci < HT_L then (cws l ⟨ci, h⟩).val else 0) HT_L) (htHiCap l.val) = true ∧
            unpackChains p.nodeLo p.hiBits (htSigBase l.val) (htChainHiBase l.val) HT_L
              (fun ci => if h : ci < HT_L then (cws l ⟨ci, h⟩).val else 0) =
              htSavedChains v l w.tree w.leaf (cws l) ∧
            unpackAuth p.nodeLo p.hiBits (htSigBase l.val + HT_L) (htAuthHiBase l.val) (htHeight l.val) =
              htAuthPath v l w.tree w.leaf (htHeight l.val) le_rfl :=
          fun l => (hhtAll l).choose_spec.choose_spec
        have hhtOdd : ∀ l : Fin 5,
            oddPrefix (fun ci => if h : ci < HT_L then (cws l ⟨ci, h⟩).val else 0) HT_L ≤ htHiCap l.val := by
          intro l
          have hv := hrun.signedWotsValid (wotsLeafOfPos l pos) (ctrs l) (cws l) (hspec l).1
          have hcap := wotsOddCount_le_htHiCap l.isLt hv.1 hv.2
          have heqOdd : oddPrefix (fun ci => if h : ci < HT_L then (cws l ⟨ci, h⟩).val else 0) HT_L =
              wotsOddCount (cws l) := by
            unfold oddPrefix wotsOddCount HT_L
            apply Finset.card_bij (fun ci hci => ⟨ci, Finset.mem_range.mp (Finset.mem_filter.mp hci).1⟩)
            · intro ci hci
              have hmem := Finset.mem_filter.mp hci
              have hlt : ci < 20 := Finset.mem_range.mp hmem.1
              simpa [hlt] using hmem.2
            · intro a _ b _ h; exact congrArg Fin.val h
            · intro x hx
              refine ⟨x.val, ?_, Fin.eta x x.isLt⟩
              simp only [Finset.mem_filter, Finset.mem_range, x.isLt, true_and, ↓reduceDIte]
              exact (Finset.mem_filter.mp hx).2
          rw [heqOdd]; exact hcap
        obtain ⟨hnodeLoEq, hhiBitsEq⟩ :=
          canonicalSig_eq_of_unpacked v (posBv, coords) cws p.nodeLo p.hiBits
            hwctZero (fun j => (hwctPerTree j).2.1) (fun j => (hwctPerTree j).1)
            (fun l => (hspec l).2.2.1) (fun l => (hspec l).2.2.2.1) (fun l => (hspec l).2.2.2.2) hhtOdd
        have hctrsEq : p.ctrsHt = fun l => BitVec.ofNat 23 (ctrs l) := by
          funext l; exact (hspec l).2.1
        have hsigEq : sig = encodeSig {
            r := p.r
            nodeLo := canonicalSigNodeLo v (posBv, coords) cws
            hiBits := canonicalSigHiBits v (posBv, coords) cws
            ctrsHt := fun l => BitVec.ofNat 23 (ctrs l)
            ctrFts := p.ctrFts
          } := by
          rw [← encodeSig_of_decodeSig hsig]
          apply congrArg encodeSig
          cases p
          dsimp only at hnodeLoEq hhiBitsEq hctrsEq ⊢
          rw [hnodeLoEq, hhiBitsEq, hctrsEq]
          rfl
        exact ⟨p, (posBv, coords), ctrs, cws, hsig, hmsg, fun j => (hwctPerTree j).2.2,
          fun l => (hspec l).1, hnodeLoEq, hhiBitsEq, hctrsEq, hsigEq⟩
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
      evalWithAnswerFn h (searchLoop (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (siteFull v (honestMsgSite w)))
        (decodeWots w.l.val) M_WOTS 0) = some (ctr0, cw0))
    {msg : Message} {sig sig' : Bytes S_BYTES}
    (hver : evalWithAnswerFn h (verifyIdeal (msg, nodeLo (v.nv topRootSite), sig)) = some ())
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some sig')
    (hmatch : ∀ p p', decodeSig sig = some p → decodeSig sig' = some p' →
      p.r = p'.r ∧ p.ctrFts = p'.ctrFts) :
    sig = sig' := by
  obtain ⟨p, gd, ctrs, cws, hdec, hmsg, _, hswAll, _, _, _, hsigEq⟩ := localize_forgery hrun hver
  obtain ⟨ctrFts', gd', ctrs', cws', hf', hS', hsigEq'⟩ := eval_signIdeal_honest hag hsg
  let p' : ParsedSig := {
    r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
    nodeLo := canonicalSigNodeLo v gd' cws'
    hiBits := canonicalSigHiBits v gd' cws'
    ctrsHt := fun l => BitVec.ofNat 23 (ctrs' l)
    ctrFts := BitVec.ofNat 25 ctrFts'
  }
  have hdec' : decodeSig sig' = some p' := by rw [hsigEq', decodeSig_encodeSig]
  obtain ⟨hrEq, hctrFtsEq⟩ := hmatch p p' hdec hdec'
  obtain ⟨_, hctrFtsLt, hmsg'⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_FTS 0 ctrFts' gd' hf'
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
            (siteFull v (honestMsgSite (wotsLeafOfPos l ⟨gd.1.toNat, gd.1.isLt⟩))))
          (decodeWots l.val) M_WOTS 0) = some (ctrs l, cws l) := h1
      rw [h1'] at h2
      injection h2 with hp
      exact Prod.mk.inj hp
    exact ⟨funext fun l => (hpt l).1, funext fun l => (hpt l).2⟩
  rcases hctrsEq with ⟨rfl, rfl⟩
  rw [hsigEq, hsigEq', hrEq, hctrFtsEq]

end ShrincsGolfCandidate.Wct5.Security.Circuit
