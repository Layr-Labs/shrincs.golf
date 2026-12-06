import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Codebook
import ShrincsGolfCandidate.Cubic3S.Wire
import ShrincsGolfCandidate.Cubic3S.Security.CoverGT
import ShrincsGolfCandidate.Lib.WaveDKernel

/-!
# Cubic3S Track S1: Canonical Circuit DAG, Query Framing, & Planted Overlay (`Circuit.lean`)

Defines the complete `Cubic3S` (`C2+`, `S = 2,851 B`) circuit address space and oracle overlay:
- `Seed`, `Site`, `Label`, `WotsLeaf`, `PrfAddr`, `topRootSite`, `forestChildren`, `honestMsgChild`.
- `siteRed` & `siteTag` (exact `WaveDKernel` mapping: row roots `s = 16..1` use `chainNodeOf` /
  `.bgsTree`, ONLY `(s = 0, j = 0)` and `u = 3` upper Merkle use `merkleNodeOf` / `.merkle`,
  `EXT-PAD` `L3` leaves `480..511` use 1-block `wirePadLeaf` with `merkleNodeOf`).
- `parents`, `siteQuery`, `prfQuery`, and exact injective framing `frame`, `prfFrame`,
  `wotsFrame`, `hMsgFrame`, `prfMsgFrame` with pairwise tag disjointness.
- `CircuitVals`, `circuitOverlay`, `AgreesOnCircuit`, `matchesSite`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Circuit

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Security.CoverGT
open ShrincsGolfCandidate.Lib.Kernel (Tag)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-! ### 1. Hypertree Bit-Position Helpers -/

theorem htBitOffset_add_height_add_treeBits (l : Nat) (hl : l < D_LAYERS) :
    htBitOffset l + htHeight l + htTreeBits l = H_TOTAL := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem htBitOffset_succ (l : Nat) (hl : l < 3) :
    htBitOffset (l + 1) = htBitOffset l + htHeight l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem htTreeBits_eq_add (l : Nat) (hl : l < 3) :
    htTreeBits l = htHeight (l + 1) + htTreeBits (l + 1) := by
  have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem htInst_lt_pow_total : HT_INST < 2 ^ H_TOTAL := by decide

theorem htTree_lt (l : Nat) (hl : l < D_LAYERS) {pos : Nat} (hpos : pos < 2 ^ H_TOTAL) :
    htTree l pos < 2 ^ htTreeBits l := by
  unfold htTree
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, htBitOffset_add_height_add_treeBits l hl]
  exact hpos

theorem htLeaf_lt (l : Nat) (pos : Nat) : htLeaf l pos < 2 ^ htHeight l :=
  Nat.mod_lt _ (by positivity)

theorem htLeaf_lt_htN_of_lt_htInst (l : Nat) (hl : l < D_LAYERS) {pos : Nat} (hpos : pos < HT_INST) :
    htLeaf l pos < htN l := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl
  · exact htLeaf_lt 0 pos
  · exact htLeaf_lt 1 pos
  · exact htLeaf_lt 2 pos
  · simp only [htLeaf, htBitOffset, htHeight, htN, HT_INST] at *
    omega

theorem extPad_layer_eq_three {l : Fin D_LAYERS} {tree : Fin (2 ^ htTreeBits l.val)}
    {leaf : Fin (2 ^ htHeight l.val)} (hpad : ¬ leaf.val < htN l.val) :
    l.val = 3 ∧ tree.val = 0 := by
  rcases l with ⟨lv, hlv⟩
  have hcases : lv = 0 ∨ lv = 1 ∨ lv = 2 ∨ lv = 3 := by unfold D_LAYERS at hlv; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact absurd leaf.isLt hpad
  · exact absurd leaf.isLt hpad
  · exact absurd leaf.isLt hpad
  · refine ⟨rfl, ?_⟩
    have ht := tree.isLt
    simp [htTreeBits] at ht
    exact congrArg Fin.val ht

theorem htL_pos (l : Nat) : 0 < htL l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htL]

theorem one_lt_htL (l : Nat) : 1 < htL l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htL]

theorem htMaxStep_pos (l ci : Nat) : 0 < htMaxStep l ci := by
  unfold htMaxStep htBase
  match l with
  | 0 | 1 | 2 | _ + 3 => simp [htWLo]

theorem termCap_pos (j : Nat) : 0 < termCap j := by
  match j with
  | 0 | 1 => decide
  | _ + 2 => simp [termCap, CAPS_TERM_2]

theorem midPhysCap_pos (j : Nat) : 0 < midPhysCap j := by
  match j with
  | 0 | 1 => decide
  | _ + 2 => simp [midPhysCap, PHYS_MID_2]

/-! ### 2. Circuit Address Space (`Seed`, `Site`, `Label`, `WotsLeaf`, `PrfAddr`) -/

/-- Step-0 PRF seed addresses: terminal `SdT2` leaves (`s = 16`) and HT WOTS chains. -/
inductive Seed where
  | fts (pos : Fin HT_INST) (who : Fin W_FULL) (leaf : Fin 4)
  | ht (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
      (leaf : Fin (2 ^ htHeight l.val)) (chain : Fin (htL l.val))
  deriving DecidableEq

/-- All hashed circuit sites across tags `3, 4, 5, 7, 8, 9`. -/
inductive Site where
  | ftsTermLeafGuard (pos : Fin HT_INST) (who : Fin W_FULL) (leaf : Fin 4)
      (step : Fin CAPS_TERM_2)
  | ftsTermLeaf (pos : Fin HT_INST) (who : Fin W_FULL) (leaf : Fin 4)
  | ftsTermEdgeGuard (pos : Fin HT_INST) (who : Fin W_FULL) (j : Fin L_TERM)
      (idx : Fin (2 ^ (j.val + 1))) (step : Fin (termCap j.val))
  | ftsTermNode (pos : Fin HT_INST) (who : Fin W_FULL) (j : Fin L_TERM)
      (pidx : Fin (2 ^ j.val))
  | ftsMidEdgeGuard (pos : Fin HT_INST) (s : Fin R_MID) (who : Fin (ftsRowWidth s.val))
      (j : Fin L_MID) (idx : Fin (2 ^ (j.val + 1))) (step : Fin (midPhysCap j.val))
  | ftsMidNode (pos : Fin HT_INST) (s : Fin R_MID) (who : Fin (ftsRowWidth s.val))
      (j : Fin L_MID) (pidx : Fin (2 ^ j.val))
  | ftsUpper (pos : Fin HT_INST) (k : Fin U_TOP) (pidx : Fin (2 ^ (U_TOP - 1 - k.val)))
  | htF (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
      (chain : Fin (htL l.val)) (step : Fin (htMaxStep l.val chain.val))
  | htLeaf (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (leaf : Fin (2 ^ htHeight l.val))
  | htH (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val)) (h : Fin (htHeight l.val))
      (idx : Fin (2 ^ (htHeight l.val - 1 - h.val)))
  deriving DecidableEq

abbrev Label := Seed ⊕ Site

/-- WOTS leaf address (one `H_wots` instance). -/
structure WotsLeaf where
  l    : Fin D_LAYERS
  tree : Fin (2 ^ htTreeBits l.val)
  leaf : Fin (2 ^ htHeight l.val)
  deriving DecidableEq

/-- `WotsLeaf` at layer `l` along global position `pos < HT_INST`. -/
def wotsLeafOfPos (l : Fin D_LAYERS) (pos : Fin HT_INST) : WotsLeaf :=
  ⟨l, ⟨htTree l.val pos.val, htTree_lt l.val l.isLt (lt_trans pos.isLt htInst_lt_pow_total)⟩,
      ⟨htLeaf l.val pos.val, htLeaf_lt l.val pos.val⟩⟩

/-- PRF query address (Tags `2` and `6`, halved 2×128-bit seeds). -/
inductive PrfAddr where
  | fts (pos : Fin HT_INST) (who : Fin W_FULL) (pair : Fin 2)
  | ht (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
      (leaf : Fin (2 ^ htHeight l.val)) (pair : Fin ((htL l.val + 1) / 2))
  deriving DecidableEq

/-- Top root of the hypertree (`L3, tree = 0, h = 8, idx = 0`): raw `ans[0..15] = PK`. -/
def topRootSite : Site :=
  .htH ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨0, by decide⟩

/-- Owner root site at row `s ∈ 0..16` (middle row `s < 16` or terminal `SdT2` `s = 16`). -/
def ftsOwnerRootSite (pos : Fin HT_INST) (s : Nat) (who : Nat) (hwho : who < ftsRowWidth s) : Site :=
  if hs : s < R_MID then
    .ftsMidNode pos ⟨s, hs⟩ ⟨who, hwho⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  else
    .ftsTermNode pos ⟨who, by
      have hw : ftsRowWidth s = W_FULL := by
        unfold R_MID at hs
        match s with
        | 0 | 1 => omega
        | _ + 2 => rfl
      rwa [← hw]⟩ ⟨0, by decide⟩ ⟨0, by decide⟩

/-- Child site at height `k` of the `u = 3` upper Merkle tree (`k = 0`: row-`0` owner root). -/
def ftsUpperSite (pos : Fin HT_INST) (k idx : Nat) (hk : k ≤ U_TOP) (hidx : idx < 2 ^ (U_TOP - k)) : Site :=
  match k with
  | 0 => .ftsMidNode pos ⟨0, by decide⟩ ⟨idx, by simpa [U_TOP, ftsRowWidth] using hidx⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  | k' + 1 =>
    .ftsUpper pos ⟨k', by unfold U_TOP at hk ⊢; omega⟩
      ⟨idx, by rwa [show U_TOP - 1 - k' = U_TOP - (k' + 1) by omega]⟩

/-- Tree site at height `h` of HT tree `(l, tree)` (`h = 0`: `htLeaf`). -/
def htTreeSite (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (h idx : Nat) (hh : h ≤ htHeight l.val) (hidx : idx < 2 ^ (htHeight l.val - h)) : Site :=
  match h with
  | 0 => .htLeaf l tree ⟨idx, by simpa using hidx⟩
  | h' + 1 =>
    .htH l tree ⟨h', by omega⟩ ⟨idx, by rwa [show htHeight l.val - 1 - h' = htHeight l.val - (h' + 1) by omega]⟩

/-! ### 3. Label Accessors, Site Reductions, `WaveDKernel.Tag`, & DAG Parents -/

/-- Terminal `SdT2` leaf-guard label at step `st ∈ 0..11`. -/
def ftsTermLeafLabel (pos : Fin HT_INST) (who : Fin W_FULL) (leaf : Fin 4)
    (st : Nat) (hst : st ≤ CAPS_TERM_2) : Label :=
  match st with
  | 0 => .inl (.fts pos who leaf)
  | k + 1 => .inr (.ftsTermLeafGuard pos who leaf ⟨k, by omega⟩)

/-- Terminal `SdT2` edge-guard label at `(j ∈ Fin 2, idx < 2^(j+1), st ∈ 0..7)`. -/
def ftsTermEdgeLabel (pos : Fin HT_INST) (who : Fin W_FULL) (j : Fin L_TERM)
    (idx : Fin (2 ^ (j.val + 1))) (st : Nat) (hst : st ≤ termCap j.val) : Label :=
  match st with
  | 0 =>
    if hj : j.val = 1 then
      .inr (.ftsTermLeaf pos who ⟨idx.val, calc idx.val < 2 ^ (j.val + 1) := idx.isLt
        _ = 4 := by rw [hj]; rfl⟩)
    else
      .inr (.ftsTermNode pos who ⟨1, by decide⟩
        ⟨idx.val, calc idx.val < 2 ^ (j.val + 1) := idx.isLt
          _ = 2 := by
            have hjl := j.isLt; unfold L_TERM at hjl
            have hj0 : j.val = 0 := by omega
            rw [hj0]; rfl⟩)
  | k + 1 => .inr (.ftsTermEdgeGuard pos who j idx ⟨k, by omega⟩)

/-- Seedless middle-row edge-guard label at `(s ∈ Fin 16, who, j ∈ Fin 3, idx < 2^(j+1), st ∈ 0..7)`. -/
def ftsMidEdgeLabel (pos : Fin HT_INST) (s : Fin R_MID) (who : Fin (ftsRowWidth s.val))
    (j : Fin L_MID) (idx : Fin (2 ^ (j.val + 1))) (st : Nat) (hst : st ≤ midPhysCap j.val) : Label :=
  match st with
  | 0 =>
    if hj2 : j.val = 2 then
      .inr (ftsOwnerRootSite pos (s.val + 1) (childOwner s.val who.val idx.val) (childOwner_lt _ _ _))
    else if hj1 : j.val = 1 then
      .inr (.ftsMidNode pos s who ⟨2, by decide⟩
        ⟨idx.val, calc idx.val < 2 ^ (j.val + 1) := idx.isLt
          _ = 4 := by rw [hj1]; rfl⟩)
    else
      .inr (.ftsMidNode pos s who ⟨1, by decide⟩
        ⟨idx.val, calc idx.val < 2 ^ (j.val + 1) := idx.isLt
          _ = 2 := by
            have hjl := j.isLt; unfold L_MID at hjl
            have hj0 : j.val = 0 := by omega
            rw [hj0]; rfl⟩)
  | k + 1 => .inr (.ftsMidEdgeGuard pos s who j idx ⟨k, by omega⟩)

/-- HT WOTS chain label at `(l, tree, leaf, ci, st ≤ htMaxStep l ci)`. -/
def htChainLabel (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val))
    (st : Nat) (hst : st ≤ htMaxStep l.val ci.val) : Label :=
  match st with
  | 0 => .inl (.ht l tree leaf ci)
  | k + 1 => .inr (.htF l tree leaf ci ⟨k, by omega⟩)

/-- Site-exact 256-bit → 129-bit reduction (`CUBIC3S_SPEC.md` §3). -/
def siteRed : Site → BitVec 256 → Node
  | .ftsTermLeafGuard _ _ _ st, a => if st.val = 0 then step1NodeOf a else chainNodeOf a
  | .ftsTermLeaf _ _ _, a => chainNodeOf a
  | .ftsTermEdgeGuard _ _ _ _ _, a => chainNodeOf a
  | .ftsTermNode _ _ _ _, a => chainNodeOf a
  | .ftsMidEdgeGuard _ _ _ _ _ _, a => chainNodeOf a
  | .ftsMidNode _ s _ j _, a => if s.val = 0 ∧ j.val = 0 then merkleNodeOf a else chainNodeOf a
  | .ftsUpper _ _ _, a => merkleNodeOf a
  | .htF _ _ _ _ st, a => if st.val = 0 then step1NodeOf a else chainNodeOf a
  | .htLeaf _ _ _, a => merkleNodeOf a
  | .htH _ _ _ _, a => merkleNodeOf a

/-- Exact `WaveDKernel.Tag` for every circuit site. -/
def siteTag : Site → Tag
  | .ftsTermLeafGuard _ _ _ st => if st.val = 0 then .chainSeed else if st.val = 1 then .chainStep2 else .chainFrac
  | .ftsTermLeaf _ _ _ => .bgsLeaf
  | .ftsTermEdgeGuard _ _ _ _ _ => .chainFrac
  | .ftsTermNode _ _ _ _ => .bgsTree
  | .ftsMidEdgeGuard _ _ _ _ _ _ => .chainFrac
  | .ftsMidNode _ s _ j _ => if s.val = 0 ∧ j.val = 0 then .merkle else .bgsTree
  | .ftsUpper _ _ _ => .merkle
  | .htF _ _ _ _ st => if st.val = 0 then .chainSeed else if st.val = 1 then .chainStep2 else .chainFrac
  | .htLeaf _ _ _ => .merkle
  | s@(.htH _ _ _ _) => if s = topRootSite then .topRoot else .merkle

/-- Ordered parent labels of every circuit site. -/
def parents : Site → List Label
  | .ftsTermLeafGuard pos who leaf st =>
      [ftsTermLeafLabel pos who leaf st.val (le_of_lt st.isLt)]
  | .ftsTermLeaf pos who leaf =>
      [.inr (.ftsTermLeafGuard pos who leaf ⟨CAPS_TERM_2 - 1, by decide⟩)]
  | .ftsTermEdgeGuard pos who j idx st =>
      [ftsTermEdgeLabel pos who j idx st.val (le_of_lt st.isLt)]
  | .ftsTermNode pos who j pidx =>
      let cap := termCap j.val
      have hcap : 0 < cap := termCap_pos j.val
      have h2 : 2 * pidx.val + 1 < 2 ^ (j.val + 1) := by
        have := pidx.isLt; rw [pow_succ]; omega
      [.inr (.ftsTermEdgeGuard pos who j ⟨2 * pidx.val, by omega⟩ ⟨cap - 1, by omega⟩),
       .inr (.ftsTermEdgeGuard pos who j ⟨2 * pidx.val + 1, h2⟩ ⟨cap - 1, by omega⟩)]
  | .ftsMidEdgeGuard pos s who j idx st =>
      [ftsMidEdgeLabel pos s who j idx st.val (le_of_lt st.isLt)]
  | .ftsMidNode pos s who j pidx =>
      let cap := midPhysCap j.val
      have hcap : 0 < cap := midPhysCap_pos j.val
      have h2 : 2 * pidx.val + 1 < 2 ^ (j.val + 1) := by
        have := pidx.isLt; rw [pow_succ]; omega
      [.inr (.ftsMidEdgeGuard pos s who j ⟨2 * pidx.val, by omega⟩ ⟨cap - 1, by omega⟩),
       .inr (.ftsMidEdgeGuard pos s who j ⟨2 * pidx.val + 1, h2⟩ ⟨cap - 1, by omega⟩)]
  | .ftsUpper pos k pidx =>
      have h2 : 2 * pidx.val + 1 < 2 ^ (U_TOP - k.val) := by
        have := pidx.isLt; have hk := k.isLt
        have hp : 2 ^ (U_TOP - k.val) = 2 ^ (U_TOP - 1 - k.val) * 2 := by
          rw [← pow_succ, show U_TOP - 1 - k.val + 1 = U_TOP - k.val by omega]
        omega
      [.inr (ftsUpperSite pos k.val (2 * pidx.val) (le_of_lt k.isLt) (by omega)),
       .inr (ftsUpperSite pos k.val (2 * pidx.val + 1) (le_of_lt k.isLt) h2)]
  | .htF l tree leaf ci st =>
      [htChainLabel l tree leaf ci st.val (le_of_lt st.isLt)]
  | .htLeaf l tree leaf =>
      if leaf.val < htN l.val then
        (List.finRange (htL l.val)).map fun ci =>
          .inr (.htF l tree leaf ci ⟨htMaxStep l.val ci.val - 1, by have := htMaxStep_pos l.val ci.val; omega⟩)
      else
        [.inl (.ht l tree leaf ⟨0, htL_pos l.val⟩),
         .inl (.ht l tree leaf ⟨1, one_lt_htL l.val⟩)]
  | .htH l tree h idx =>
      have h2 : 2 * idx.val + 1 < 2 ^ (htHeight l.val - h.val) := by
        have := idx.isLt; have hh := h.isLt
        have hp : 2 ^ (htHeight l.val - h.val) = 2 ^ (htHeight l.val - 1 - h.val) * 2 := by
          rw [← pow_succ, show htHeight l.val - 1 - h.val + 1 = htHeight l.val - h.val by omega]
        omega
      [.inr (htTreeSite l tree h.val (2 * idx.val) (le_of_lt h.isLt) (by omega)),
       .inr (htTreeSite l tree h.val (2 * idx.val + 1) (le_of_lt h.isLt) h2)]

def arity (s : Site) : Nat := (parents s).length

/-! ### 4. Canonical `siteQuery`, `prfQuery`, & Injective Framing -/

/-- Exact `HASH` query formed by circuit site `s` on parent node values `xs`. -/
def siteQuery : Site → List Node → Query
  | .ftsTermLeafGuard pos who leaf st, xs =>
      wireFtsGuard pos.val S_TERM 2 who.val leaf.val st.val (xs.getD 0 0)
  | .ftsTermLeaf pos who leaf, xs =>
      wireFtsLeaf pos.val who.val leaf.val (xs.getD 0 0)
  | .ftsTermEdgeGuard pos who j idx st, xs =>
      wireFtsGuard pos.val S_TERM j.val who.val idx.val st.val (xs.getD 0 0)
  | .ftsTermNode pos who j pidx, xs =>
      wireFtsNode pos.val S_TERM j.val who.val pidx.val (xs.getD 0 0) (xs.getD 1 0)
  | .ftsMidEdgeGuard pos s who j idx st, xs =>
      wireFtsGuard pos.val s.val j.val who.val idx.val st.val (xs.getD 0 0)
  | .ftsMidNode pos s who j pidx, xs =>
      wireFtsNode pos.val s.val j.val who.val pidx.val (xs.getD 0 0) (xs.getD 1 0)
  | .ftsUpper pos k pidx, xs =>
      wireFtsNode pos.val S_UPPER k.val 0 pidx.val (xs.getD 0 0) (xs.getD 1 0)
  | .htF l tree leaf ci st, xs =>
      wireWotsChain l.val tree.val leaf.val ci.val st.val (xs.getD 0 0)
  | .htLeaf l tree leaf, xs =>
      if leaf.val < htN l.val then
        wireWotsPk l.val tree.val leaf.val xs
      else
        wirePadLeaf leaf.val (nodeLo (xs.getD 0 0)) (nodeLo (xs.getD 1 0))
  | .htH l tree h idx, xs =>
      wireHtNode l.val tree.val h.val idx.val (xs.getD 0 0) (xs.getD 1 0)

def prfQuery : PrfAddr → BitVec 128 → Query
  | .fts pos who pair, skSeed => wireFtsPrf pos.val who.val pair.val skSeed
  | .ht l tree leaf pair, skSeed => wireWotsPrf l.val tree.val leaf.val pair.val skSeed

private def wordsToBv128 (lo hi : BitVec 64) : BitVec 128 := hi ++ lo

private theorem bv128Word_wordsToBv128 (lo hi : BitVec 64) :
    bv128Word (wordsToBv128 lo hi) 0 = lo ∧ bv128Word (wordsToBv128 lo hi) 1 = hi := by
  constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi')
  · simp only [bv128Word, wordsToBv128, BitVec.getLsbD_extractLsb', hi', decide_true,
      Nat.mul_zero, Nat.zero_add, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp [hi']
  · simp only [bv128Word, wordsToBv128, BitVec.getLsbD_extractLsb', hi', decide_true,
      Nat.mul_one, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp [show ¬ (64 + i < 64) by omega]

private theorem wordsToBv128_bv128Word (x : BitVec 128) :
    wordsToBv128 (bv128Word x 0) (bv128Word x 1) = x := by
  apply bv128_eq_of_words
  · exact (bv128Word_wordsToBv128 _ _).1
  · exact (bv128Word_wordsToBv128 _ _).2

private def wordsToNode (lo0 lo1 : BitVec 64) (hb : Bool) : Node :=
  mkNode (wordsToBv128 lo0 lo1) hb

private theorem wordsToNode_parts (nd : Node) :
    wordsToNode (nodeLo0 nd) (nodeLo1 nd) (nodeHi nd) = nd := by
  apply node_eq_of_parts
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [wordsToNode, mkNode, wordsToBv128, nodeLo0, BitVec.getLsbD_extractLsb',
      hi, decide_true, Nat.zero_add, Bool.true_and]
    rw [BitVec.getLsbD_append, if_pos (by omega : i < 128), BitVec.getLsbD_append, if_pos hi,
      BitVec.getLsbD_extractLsb']
    simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [wordsToNode, mkNode, wordsToBv128, nodeLo1, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, if_pos (by omega : 64 + i < 128), BitVec.getLsbD_append,
      if_neg (by omega : ¬ (64 + i < 64)), Nat.add_sub_cancel_left, BitVec.getLsbD_extractLsb']
    simp [hi]
  · simp only [wordsToNode, mkNode, nodeHi]
    rw [BitVec.getLsbD_append, if_neg (by decide : ¬ (128 < 128)), Nat.sub_self]
    simp

private theorem nodeLo_seedNode (x : BitVec 128) : nodeLo (seedNode x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo, seedNode, mkNode, BitVec.getLsbD_extractLsb', hi, decide_true,
    Nat.zero_add, Bool.true_and]
  rw [BitVec.getLsbD_append, if_pos hi]

private theorem nodeHi_seedNode (x : BitVec 128) : nodeHi (seedNode x) = false := by
  simp only [nodeHi, seedNode, mkNode]
  rw [BitVec.getLsbD_append, if_neg (by decide : ¬ (128 < 128)), Nat.sub_self]
  rfl

private theorem seedNode_nodeLo_of_hi_false {x : Node} (hx : nodeHi x = false) :
    seedNode (nodeLo x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h128 : i < 128
  · simp only [seedNode, mkNode, nodeLo]
    rw [BitVec.getLsbD_append, if_pos h128, BitVec.getLsbD_extractLsb']
    simp [h128]
  · have hi128 : i = 128 := by omega
    subst hi128
    simp only [seedNode, mkNode]
    rw [BitVec.getLsbD_append, if_neg (by decide : ¬ (128 < 128)), Nat.sub_self]
    simpa [nodeHi] using hx.symm

private def wordsToMsg (w0 w1 w2 w3 : BitVec 64) : Message :=
  ((w3 ++ w2) ++ (w1 ++ w0)).cast (by decide)

private theorem msgWord_wordsToMsg (w0 w1 w2 w3 : BitVec 64) :
    msgWord (wordsToMsg w0 w1 w2 w3) 0 = w0 ∧
    msgWord (wordsToMsg w0 w1 w2 w3) 1 = w1 ∧
    msgWord (wordsToMsg w0 w1 w2 w3) 2 = w2 ∧
    msgWord (wordsToMsg w0 w1 w2 w3) 3 = w3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi)
  · simp only [msgWord, wordsToMsg, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
    simp [hi, show i < 128 by omega]
  · simp only [msgWord, wordsToMsg, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
    simp [hi, show 64 + i < 128 by omega, show ¬ (64 + i < 64) by omega]
  · simp only [msgWord, wordsToMsg, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
    simp [hi, show ¬ (128 + i < 128) by omega, show 128 + i - 128 = i by omega]
  · simp only [msgWord, wordsToMsg, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
    simp [hi, show ¬ (192 + i < 128) by omega, show ¬ (192 + i - 128 < 64) by omega,
      show 192 + i - 128 - 64 = i by omega]

private theorem wordsToMsg_msgWord (m : Message) :
    wordsToMsg (msgWord m 0) (msgWord m 1) (msgWord m 2) (msgWord m 3) = m := by
  have h := msgWord_wordsToMsg (msgWord m 0) (msgWord m 1) (msgWord m 2) (msgWord m 3)
  exact msg_eq_of_words h.1 h.2.1 h.2.2.1 h.2.2.2

private def frameCandFtsGuardAux (q : Query) (w1 s j who idx st hbNat : Nat) :
    Option (Site × List Node) :=
  let nd := wordsToNode (unpackWord q.2 2) (unpackWord q.2 3) (decide (hbNat = 1))
  if hp : w1 < HT_INST then
    if hs : s < R_MID then
      if hw : who < ftsRowWidth s then
        if hj : j < L_MID then
          if hi : idx < 2 ^ (j + 1) then
            if hst : st < midPhysCap j then
              some (.ftsMidEdgeGuard ⟨w1, hp⟩ ⟨s, hs⟩ ⟨who, hw⟩ ⟨j, hj⟩ ⟨idx, hi⟩ ⟨st, hst⟩, [nd])
            else none
          else none
        else none
      else none
    else if s = S_TERM then
      if hw : who < W_FULL then
        if j = 2 then
          if hi : idx < 4 then
            if hst : st < CAPS_TERM_2 then
              some (.ftsTermLeafGuard ⟨w1, hp⟩ ⟨who, hw⟩ ⟨idx, hi⟩ ⟨st, hst⟩, [nd])
            else none
          else none
        else if hj : j < L_TERM then
          if hi : idx < 2 ^ (j + 1) then
            if hst : st < termCap j then
              some (.ftsTermEdgeGuard ⟨w1, hp⟩ ⟨who, hw⟩ ⟨j, hj⟩ ⟨idx, hi⟩ ⟨st, hst⟩, [nd])
            else none
          else none
        else none
      else none
    else none
  else none

private def frameCandFtsGuard (q : Query) (w0 w1 : Nat) : Option (Site × List Node) :=
  frameCandFtsGuardAux q w1 ((w0 / 2 ^ 8) % 32) ((w0 / 2 ^ 13) % 8) ((w0 / 2 ^ 16) % 1024)
    ((w0 / 2 ^ 26) % 64) ((w0 / 2 ^ 32) % 256) ((w0 / 2 ^ 40) % 2)

private def frameCandFtsNodeAux (q : Query) (w1 s j who pidx lhbNat rhbNat : Nat) :
    Option (Site × List Node) :=
  let lt := wordsToNode (unpackWord q.2 2) (unpackWord q.2 3) (decide (lhbNat = 1))
  let rt := wordsToNode (unpackWord q.2 4) (unpackWord q.2 5) (decide (rhbNat = 1))
  if hp : w1 < HT_INST then
    if hs : s < R_MID then
      if hw : who < ftsRowWidth s then
        if hj : j < L_MID then
          if hi : pidx < 2 ^ j then
            some (.ftsMidNode ⟨w1, hp⟩ ⟨s, hs⟩ ⟨who, hw⟩ ⟨j, hj⟩ ⟨pidx, hi⟩, [lt, rt])
          else none
        else none
      else none
    else if s = S_TERM then
      if hw : who < W_FULL then
        if hj : j < L_TERM then
          if hi : pidx < 2 ^ j then
            some (.ftsTermNode ⟨w1, hp⟩ ⟨who, hw⟩ ⟨j, hj⟩ ⟨pidx, hi⟩, [lt, rt])
          else none
        else none
      else none
    else if s = S_UPPER then
      if hj : j < U_TOP then
        if hi : pidx < 2 ^ (U_TOP - 1 - j) then
          some (.ftsUpper ⟨w1, hp⟩ ⟨j, hj⟩ ⟨pidx, hi⟩, [lt, rt])
        else none
      else none
    else none
  else none

private def frameCandFtsNode (q : Query) (w0 w1 : Nat) : Option (Site × List Node) :=
  frameCandFtsNodeAux q w1 ((w0 / 2 ^ 8) % 32) ((w0 / 2 ^ 13) % 2048) ((w0 / 2 ^ 24) % 4096)
    ((w0 / 2 ^ 36) % 16) ((w0 / 2 ^ 40) % 2) ((w0 / 2 ^ 41) % 2)

private def frameCandFtsLeafAux (q : Query) (w1 who leaf hbNat : Nat) : Option (Site × List Node) :=
  let nd := wordsToNode (unpackWord q.2 2) (unpackWord q.2 3) (decide (hbNat = 1))
  if hp : w1 < HT_INST then
    if hw : who < W_FULL then
      if hl : leaf < 4 then
        some (.ftsTermLeaf ⟨w1, hp⟩ ⟨who, hw⟩ ⟨leaf, hl⟩, [nd])
      else none
    else none
  else none

private def frameCandFtsLeaf (q : Query) (w0 w1 : Nat) : Option (Site × List Node) :=
  frameCandFtsLeafAux q w1 ((w0 / 2 ^ 8) % 4096) ((w0 / 2 ^ 20) % 2 ^ 20) ((w0 / 2 ^ 40) % 2)

private def frameCandWotsChAux (q : Query) (w1 l leaf ci st hbNat : Nat) :
    Option (Site × List Node) :=
  let nd := wordsToNode (unpackWord q.2 2) (unpackWord q.2 3) (decide (hbNat = 1))
  if hl : l < D_LAYERS then
    if ht : w1 < 2 ^ htTreeBits l then
      if hlf : leaf < 2 ^ htHeight l then
        if hci : ci < htL l then
          if hst : st < htMaxStep l ci then
            some (.htF ⟨l, hl⟩ ⟨w1, ht⟩ ⟨leaf, hlf⟩ ⟨ci, hci⟩ ⟨st, hst⟩, [nd])
          else none
        else none
      else none
    else none
  else none

private def frameCandWotsCh (q : Query) (w0 w1 : Nat) : Option (Site × List Node) :=
  frameCandWotsChAux q w1 ((w0 / 2 ^ 8) % 16) ((w0 / 2 ^ 12) % 4096) ((w0 / 2 ^ 24) % 256)
    ((w0 / 2 ^ 32) % 256) ((w0 / 2 ^ 40) % 2)

private def frameCandWotsPkAux (q : Query) (w1 l leaf hiMask : Nat) : Option (Site × List Node) :=
  if hl : l < D_LAYERS then
    if ht : w1 < 2 ^ htTreeBits l then
      if hlf : leaf < 2 ^ htHeight l then
        if leaf < htN l then
          let eps := (List.finRange (htL l)).map fun ci =>
            wordsToNode (unpackWord q.2 (2 + 2 * ci.val)) (unpackWord q.2 (3 + 2 * ci.val))
              (hiMask.testBit ci.val)
          some (.htLeaf ⟨l, hl⟩ ⟨w1, ht⟩ ⟨leaf, hlf⟩, eps)
        else
          let s0 := seedNode (wordsToBv128 (unpackWord q.2 2) (unpackWord q.2 3))
          let s1 := seedNode (wordsToBv128 (unpackWord q.2 4) (unpackWord q.2 5))
          some (.htLeaf ⟨l, hl⟩ ⟨w1, ht⟩ ⟨leaf, hlf⟩, [s0, s1])
      else none
    else none
  else none

private def frameCandWotsPk (q : Query) (w0 w1 : Nat) : Option (Site × List Node) :=
  frameCandWotsPkAux q w1 ((w0 / 2 ^ 8) % 16) ((w0 / 2 ^ 12) % 4096) (w0 / 2 ^ 24)

private def frameCandHtNodeAux (q : Query) (w1 l h idx lhbNat rhbNat : Nat) :
    Option (Site × List Node) :=
  let lt := wordsToNode (unpackWord q.2 2) (unpackWord q.2 3) (decide (lhbNat = 1))
  let rt := wordsToNode (unpackWord q.2 4) (unpackWord q.2 5) (decide (rhbNat = 1))
  if hl : l < D_LAYERS then
    if ht : w1 < 2 ^ htTreeBits l then
      if hh : h < htHeight l then
        if hi : idx < 2 ^ (htHeight l - 1 - h) then
          some (.htH ⟨l, hl⟩ ⟨w1, ht⟩ ⟨h, hh⟩ ⟨idx, hi⟩, [lt, rt])
        else none
      else none
    else none
  else none

private def frameCandHtNode (q : Query) (w0 w1 : Nat) : Option (Site × List Node) :=
  frameCandHtNodeAux q w1 ((w0 / 2 ^ 8) % 16) ((w0 / 2 ^ 12) % 16) ((w0 / 2 ^ 16) % 2 ^ 24)
    ((w0 / 2 ^ 40) % 2) ((w0 / 2 ^ 41) % 2)

private def frameCand (q : Query) : Option (Site × List Node) :=
  let w0 := (unpackWord q.2 0).toNat
  let w1 := (unpackWord q.2 1).toNat
  let tag := w0 % 256
  if tag = TAG_FTS_GUARD then frameCandFtsGuard q w0 w1
  else if tag = TAG_FTS_NODE then frameCandFtsNode q w0 w1
  else if tag = TAG_FTS_LEAF then frameCandFtsLeaf q w0 w1
  else if tag = TAG_WOTS_CH then frameCandWotsCh q w0 w1
  else if tag = TAG_WOTS_PK then frameCandWotsPk q w0 w1
  else if tag = TAG_HT_NODE then frameCandHtNode q w0 w1
  else none

/-- Exact parser for circuit queries (Tags `3, 4, 5, 7, 8, 9`).
    Every `some (s, xs)` is verified to satisfy `q = siteQuery s xs` and `xs.length = arity s`. -/
def frame (q : Query) : Option (Site × List Node) :=
  match frameCand q with
  | some (s, xs) => if q = siteQuery s xs then some (s, xs) else none
  | none => none

private def prfFrameCandFtsAux (w1 who pair : Nat) : Option PrfAddr :=
  if hp : w1 < HT_INST then
    if hw : who < W_FULL then
      if hpr : pair < 2 then some (.fts ⟨w1, hp⟩ ⟨who, hw⟩ ⟨pair, hpr⟩) else none
    else none
  else none

private def prfFrameCandHtAux (w1 l leaf pair : Nat) : Option PrfAddr :=
  if hl : l < D_LAYERS then
    if ht : w1 < 2 ^ htTreeBits l then
      if hlf : leaf < 2 ^ htHeight l then
        if hpr : pair < (htL l + 1) / 2 then
          some (.ht ⟨l, hl⟩ ⟨w1, ht⟩ ⟨leaf, hlf⟩ ⟨pair, hpr⟩)
        else none
      else none
    else none
  else none

private def prfFrameCand (q : Query) : Option PrfAddr :=
  let w0 := (unpackWord q.2 0).toNat
  let w1 := (unpackWord q.2 1).toNat
  let tag := w0 % 256
  if tag = TAG_FTS_PRF then
    prfFrameCandFtsAux w1 ((w0 / 2 ^ 8) % 4096) ((w0 / 2 ^ 20) % 2 ^ 44)
  else if tag = TAG_WOTS_PRF then
    prfFrameCandHtAux w1 ((w0 / 2 ^ 8) % 16) ((w0 / 2 ^ 12) % 4096) (w0 / 2 ^ 24)
  else none

/-- Exact parser for PRF queries (Tags `2` and `6`). -/
def prfFrame (q : Query) : Option (PrfAddr × BitVec 128) :=
  let sk := wordsToBv128 (unpackWord q.2 2) (unpackWord q.2 3)
  match prfFrameCand q with
  | some a => if q = prfQuery a sk then some (a, sk) else none
  | none => none

private def wotsFrameAux (q : Query) (w1 l leaf ctr lhbNat rhbNat : Nat) :
    Option (WotsLeaf × Nat × Node × Node) :=
  let lt := wordsToNode (unpackWord q.2 2) (unpackWord q.2 3) (decide (lhbNat = 1))
  let rt := wordsToNode (unpackWord q.2 4) (unpackWord q.2 5) (decide (rhbNat = 1))
  if hl : l < D_LAYERS then
    if ht : w1 < 2 ^ htTreeBits l then
      if hlf : leaf < 2 ^ htHeight l then
        let w : WotsLeaf := ⟨⟨l, hl⟩, ⟨w1, ht⟩, ⟨leaf, hlf⟩⟩
        if q = wireHWots l w1 leaf ctr lt rt then some (w, ctr, lt, rt) else none
      else none
    else none
  else none

/-- Exact parser for `H_wots` queries (Tag `10`). -/
def wotsFrame (q : Query) : Option (WotsLeaf × Nat × Node × Node) :=
  let w0 := (unpackWord q.2 0).toNat
  let w1 := (unpackWord q.2 1).toNat
  if w0 % 256 = TAG_H_WOTS then
    wotsFrameAux q w1 ((w0 / 2 ^ 8) % 16) ((w0 / 2 ^ 12) % 4096) ((w0 / 2 ^ 24) % 2 ^ 24)
      ((w0 / 2 ^ 48) % 2) ((w0 / 2 ^ 49) % 2)
  else none

/-- Exact parser for `H_msg` queries (Tag `1`). -/
def hMsgFrame (q : Query) : Option (RVal × Message) :=
  let w0 := (unpackWord q.2 0).toNat
  if w0 = TAG_H_MSG then
    let lo := (unpackWord q.2 1).toNat
    let hi := (unpackWord q.2 2).toNat
    if hi < 2 ^ 33 then
      let r : RVal := BitVec.ofNat 97 (lo + hi * 2 ^ 64)
      let msg := wordsToMsg (unpackWord q.2 3) (unpackWord q.2 4) (unpackWord q.2 5) (unpackWord q.2 6)
      if q = wireHMsg r msg then some (r, msg) else none
    else none
  else none

/-- Exact parser for `H_prf_msg` queries (Tag `0`). -/
def prfMsgFrame (q : Query) : Option (BitVec 128 × Message) :=
  let w0 := (unpackWord q.2 0).toNat
  if w0 = TAG_PRF_MSG then
    let sk := wordsToBv128 (unpackWord q.2 1) (unpackWord q.2 2)
    let msg := wordsToMsg (unpackWord q.2 3) (unpackWord q.2 4) (unpackWord q.2 5) (unpackWord q.2 6)
    if q = wirePrfMsg sk msg then some (sk, msg) else none
  else none

/-! ### 5. Framing Correctness & Pairwise Tag Disjointness -/

theorem query_eq_siteQuery_of_frame {q : Query} {s : Site} {xs : List Node}
    (h : frame q = some (s, xs)) : q = siteQuery s xs := by
  unfold frame at h
  cases hc : frameCand q with
  | none => rw [hc] at h; cases h
  | some p =>
    rcases p with ⟨s', xs'⟩
    rw [hc] at h
    dsimp only at h
    split_ifs at h with heq
    cases h; exact heq

private theorem frame_eq_some_of_cand {q : Query} {s : Site} {xs : List Node}
    (hc : frameCand q = some (s, xs)) (hq : q = siteQuery s xs) :
    frame q = some (s, xs) := by
  subst hq
  rw [frame, hc]
  dsimp only
  rw [if_pos rfl]

theorem query_eq_prfQuery_of_prfFrame {q : Query} {a : PrfAddr} {sk : BitVec 128}
    (h : prfFrame q = some (a, sk)) : q = prfQuery a sk := by
  unfold prfFrame at h
  dsimp only at h
  cases hc : prfFrameCand q with
  | none => rw [hc] at h; cases h
  | some a' =>
    rw [hc] at h
    dsimp only at h
    split_ifs at h with heq
    cases h; exact heq

private theorem prfFrame_eq_some_of_cand {q : Query} {a : PrfAddr} {sk : BitVec 128}
    (hc : prfFrameCand q = some a)
    (hsk : wordsToBv128 (unpackWord q.2 2) (unpackWord q.2 3) = sk)
    (hq : q = prfQuery a sk) :
    prfFrame q = some (a, sk) := by
  subst hq
  rw [prfFrame, hc, hsk]
  dsimp only
  rw [if_pos rfl]

theorem query_eq_wireHWots_of_wotsFrame {q : Query} {w : WotsLeaf} {ctr : Nat} {lt rt : Node}
    (h : wotsFrame q = some (w, ctr, lt, rt)) :
    q = wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt ∧ ctr < 2 ^ 24 := by
  unfold wotsFrame wotsFrameAux at h
  dsimp only at h
  split_ifs at h with h1 h2 h3 h4 h5
  cases h
  exact ⟨h5, Nat.mod_lt _ (by decide)⟩

theorem query_eq_wireHMsg_of_hMsgFrame {q : Query} {r : RVal} {msg : Message}
    (h : hMsgFrame q = some (r, msg)) : q = wireHMsg r msg := by
  unfold hMsgFrame at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  cases h; exact h3

theorem query_eq_wirePrfMsg_of_prfMsgFrame {q : Query} {sk : BitVec 128} {msg : Message}
    (h : prfMsgFrame q = some (sk, msg)) : q = wirePrfMsg sk msg := by
  unfold prfMsgFrame at h
  dsimp only at h
  split_ifs at h with h1 h2
  cases h; exact h2

theorem queryTag_of_siteQuery (s : Site) (xs : List Node) :
    queryTag (siteQuery s xs) = TAG_FTS_GUARD ∨
    queryTag (siteQuery s xs) = TAG_FTS_NODE ∨
    queryTag (siteQuery s xs) = TAG_FTS_LEAF ∨
    queryTag (siteQuery s xs) = TAG_WOTS_CH ∨
    queryTag (siteQuery s xs) = TAG_WOTS_PK ∨
    queryTag (siteQuery s xs) = TAG_HT_NODE := by
  cases s with
  | ftsTermLeafGuard => left; simp [siteQuery]
  | ftsTermLeaf => right; right; left; simp [siteQuery]
  | ftsTermEdgeGuard => left; simp [siteQuery]
  | ftsTermNode => right; left; simp [siteQuery]
  | ftsMidEdgeGuard => left; simp [siteQuery]
  | ftsMidNode => right; left; simp [siteQuery]
  | ftsUpper => right; left; simp [siteQuery]
  | htF => right; right; right; left; simp [siteQuery]
  | htLeaf l tree leaf =>
    right; right; right; right; left
    dsimp only [siteQuery]; split_ifs <;> simp
  | htH => right; right; right; right; right; simp [siteQuery]

theorem queryTag_of_prfQuery (a : PrfAddr) (sk : BitVec 128) :
    queryTag (prfQuery a sk) = TAG_FTS_PRF ∨ queryTag (prfQuery a sk) = TAG_WOTS_PRF := by
  cases a <;> simp [prfQuery]

theorem frame_eq_none_of_prfFrame {q : Query} {p : PrfAddr × BitVec 128}
    (h : prfFrame q = some p) : frame q = none := by
  cases hf : frame q with
  | none => rfl
  | some r =>
    exfalso
    have hq1 := query_eq_prfQuery_of_prfFrame h
    have hq2 := query_eq_siteQuery_of_frame hf
    have ht1 := queryTag_of_prfQuery p.1 p.2
    have ht2 := queryTag_of_siteQuery r.1 r.2
    rw [← hq1, hq2] at ht1
    rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
      rw [h1] at h2 <;> simp [TAG_FTS_PRF, TAG_WOTS_PRF, TAG_FTS_GUARD, TAG_FTS_NODE,
        TAG_FTS_LEAF, TAG_WOTS_CH, TAG_WOTS_PK, TAG_HT_NODE] at h2

theorem frame_eq_none_of_wotsFrame {q : Query} {r : WotsLeaf × Nat × Node × Node}
    (h : wotsFrame q = some r) : frame q = none := by
  cases hf : frame q with
  | none => rfl
  | some s =>
    exfalso
    have hq1 := (query_eq_wireHWots_of_wotsFrame h).1
    have hq2 := query_eq_siteQuery_of_frame hf
    have ht2 := queryTag_of_siteQuery s.1 s.2
    rw [← hq2, hq1, queryTag_wireHWots] at ht2
    rcases ht2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
      simp [TAG_H_WOTS, TAG_FTS_GUARD, TAG_FTS_NODE, TAG_FTS_LEAF, TAG_WOTS_CH, TAG_WOTS_PK, TAG_HT_NODE] at h2

theorem frame_eq_none_of_hMsgFrame {q : Query} {r : RVal × Message}
    (h : hMsgFrame q = some r) : frame q = none := by
  cases hf : frame q with
  | none => rfl
  | some s =>
    exfalso
    have hq1 := query_eq_wireHMsg_of_hMsgFrame h
    have hq2 := query_eq_siteQuery_of_frame hf
    have ht2 := queryTag_of_siteQuery s.1 s.2
    rw [← hq2, hq1, queryTag_wireHMsg] at ht2
    rcases ht2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
      simp [TAG_H_MSG, TAG_FTS_GUARD, TAG_FTS_NODE, TAG_FTS_LEAF, TAG_WOTS_CH, TAG_WOTS_PK, TAG_HT_NODE] at h2

theorem prfFrame_eq_none_of_wotsFrame {q : Query} {r : WotsLeaf × Nat × Node × Node}
    (h : wotsFrame q = some r) : prfFrame q = none := by
  cases hf : prfFrame q with
  | none => rfl
  | some p =>
    exfalso
    have hq1 := (query_eq_wireHWots_of_wotsFrame h).1
    have hq2 := query_eq_prfQuery_of_prfFrame hf
    have ht2 := queryTag_of_prfQuery p.1 p.2
    rw [← hq2, hq1, queryTag_wireHWots] at ht2
    rcases ht2 with h2 | h2 <;> simp [TAG_H_WOTS, TAG_FTS_PRF, TAG_WOTS_PRF] at h2

private theorem nodeHiBit_lt_two (x : Node) : nodeHiBit x < 2 := by
  unfold nodeHiBit; split_ifs <;> omega

private theorem decide_nodeHiBit_eq_one (x : Node) : decide (nodeHiBit x = 1) = nodeHi x := by
  unfold nodeHiBit; cases nodeHi x <;> rfl

private theorem nodesHiMask_lt_n (eps : List Node) :
    ∀ n, (List.range n).foldl (fun a i => a + nodeHiBit (eps.getD i 0) * 2 ^ i) 0 < 2 ^ n := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
    have hb := nodeHiBit_lt_two (eps.getD n 0)
    nlinarith

private theorem nodesHiMask_lt (eps : List Node) : nodesHiMask eps < 2 ^ eps.length :=
  nodesHiMask_lt_n eps eps.length

private theorem nodesHiMask_testBit (eps : List Node)
    (ci : Nat) (hci : ci < eps.length) :
    (nodesHiMask eps).testBit ci = nodeHi (eps.getD ci 0) := by
  have hfold : ∀ n j,
      ((List.range n).foldl (fun a i => a + nodeHiBit (eps.getD i 0) * 2 ^ i) 0).testBit j =
        if j < n then decide (nodeHiBit (eps.getD j 0) = 1) else false := by
    intro n
    induction n with
    | zero => intro j; simp
    | succ n ih =>
      intro j
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set pref := (List.range n).foldl (fun a i => a + nodeHiBit (eps.getD i 0) * 2 ^ i) 0
      have hpref_lt : pref < 2 ^ n := nodesHiMask_lt_n eps n
      have hadd_bit : (pref + nodeHiBit (eps.getD n 0) * 2 ^ n).testBit j =
          if j = n then decide (nodeHiBit (eps.getD n 0) = 1) else pref.testBit j := by
        have hb := nodeHiBit_lt_two (eps.getD n 0)
        rcases Nat.lt_or_ge j n with hj | hj
        · rw [if_neg (by omega), Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hj)]
          have h2 : 2 ∣ 2 ^ (n - j) := dvd_pow_self 2 (by omega)
          obtain ⟨q, hq⟩ := h2
          have hdiv : (pref + nodeHiBit (eps.getD n 0) * 2 ^ n) / 2 ^ j =
              pref / 2 ^ j + (nodeHiBit (eps.getD n 0) * (2 * q)) := by
            rw [hpow, hq, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ j), Nat.mul_assoc,
              Nat.add_mul_div_left _ _ (by positivity)]
          rw [hdiv, show nodeHiBit (eps.getD n 0) * (2 * q) = 2 * (nodeHiBit (eps.getD n 0) * q) by ring,
            Nat.add_mul_mod_self_left]
        · by_cases hje : j = n
          · subst hje
            rw [if_pos rfl, Nat.testBit_eq_decide_div_mod_eq,
              Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hpref_lt, Nat.zero_add,
              Nat.mod_eq_of_lt hb]
          · rw [if_neg hje, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have htot : pref + nodeHiBit (eps.getD n 0) * 2 ^ n < 2 ^ j := by
              have hle : 2 ^ (n + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
              rw [pow_succ] at hle; nlinarith
            rw [Nat.div_eq_of_lt htot, Nat.div_eq_of_lt (lt_of_lt_of_le hpref_lt (by
              exact Nat.pow_le_pow_right (by decide) (by omega)))]
      rw [hadd_bit]
      by_cases hje : j = n
      · subst hje; simp
      · rw [if_neg hje, ih j]
        by_cases hjn : j < n
        · rw [if_pos hjn, if_pos (by omega)]
        · rw [if_neg hjn, if_neg (by omega)]
  have h := hfold eps.length ci
  unfold nodesHiMask
  rw [h, if_pos hci, decide_nodeHiBit_eq_one]

/-! ### 5b. Zero-`omega` Bitfield Unpacking Helpers -/

private theorem add_pow_lt {a b k n : Nat} (ha : a < 2 ^ k) (hb : b < n) :
    a + 2 ^ k * b < 2 ^ k * n := by
  calc a + 2 ^ k * b < 2 ^ k + 2 ^ k * b := Nat.add_lt_add_right ha _
    _ = 2 ^ k * (b + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ 2 ^ k * n := Nat.mul_le_mul_left _ hb

private theorem mod_mul_add {a b m : Nat} (ha : a < m) : (a + m * b) % m = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem div_mul_add {a b m : Nat} (ha : a < m) : (a + m * b) / m = b := by
  rw [Nat.add_mul_div_left _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ha),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem div_pow_step {x a b : Nat} : x / 2 ^ (a + b) = (x / 2 ^ a) / 2 ^ b := by
  rw [pow_add, Nat.div_div_eq_div_mul]

private theorem unpack_ftsGuard_w0 {t s j who idx st hb : Nat}
    (ht : t < 2 ^ 8) (hs : s < 2 ^ 5) (hj : j < 2 ^ 3) (hw : who < 2 ^ 10)
    (hi : idx < 2 ^ 6) (hst : st < 2 ^ 8) (hhb : hb < 2) :
    let w := t + s * 2 ^ 8 + j * 2 ^ 13 + who * 2 ^ 16 + idx * 2 ^ 26 + st * 2 ^ 32 + hb * 2 ^ 40
    w < 2 ^ 64 ∧ w % 256 = t ∧ w / 2 ^ 8 % 32 = s ∧ w / 2 ^ 13 % 8 = j ∧
    w / 2 ^ 16 % 1024 = who ∧ w / 2 ^ 26 % 64 = idx ∧ w / 2 ^ 32 % 256 = st ∧
    w / 2 ^ 40 % 2 = hb := by
  intro w
  have hw_eq : w = t + 2 ^ 8 * (s + 2 ^ 5 * (j + 2 ^ 3 * (who + 2 ^ 10 * (idx + 2 ^ 6 * (st + 2 ^ 8 * hb))))) := by
    dsimp [w]; ring
  have hlt6 : st + 2 ^ 8 * hb < 2 ^ 9 := by
    have := add_pow_lt hst (show hb < 2 ^ 1 by exact hhb); rwa [← pow_add] at this
  have hlt5 : idx + 2 ^ 6 * (st + 2 ^ 8 * hb) < 2 ^ 15 := by
    have := add_pow_lt hi hlt6; rwa [← pow_add] at this
  have hlt4 : who + 2 ^ 10 * (idx + 2 ^ 6 * (st + 2 ^ 8 * hb)) < 2 ^ 25 := by
    have := add_pow_lt hw hlt5; rwa [← pow_add] at this
  have hlt3 : j + 2 ^ 3 * (who + 2 ^ 10 * (idx + 2 ^ 6 * (st + 2 ^ 8 * hb))) < 2 ^ 28 := by
    have := add_pow_lt hj hlt4; rwa [← pow_add] at this
  have hlt2 : s + 2 ^ 5 * (j + 2 ^ 3 * (who + 2 ^ 10 * (idx + 2 ^ 6 * (st + 2 ^ 8 * hb)))) < 2 ^ 33 := by
    have := add_pow_lt hs hlt3; rwa [← pow_add] at this
  have hlt1 : w < 2 ^ 41 := by
    rw [hw_eq]; have := add_pow_lt ht hlt2; rwa [← pow_add] at this
  have d1 : w / 2 ^ 8 = s + 2 ^ 5 * (j + 2 ^ 3 * (who + 2 ^ 10 * (idx + 2 ^ 6 * (st + 2 ^ 8 * hb)))) := by
    rw [hw_eq]; exact div_mul_add ht
  have d2 : w / 2 ^ 13 = j + 2 ^ 3 * (who + 2 ^ 10 * (idx + 2 ^ 6 * (st + 2 ^ 8 * hb))) := by
    rw [show (13 : Nat) = 8 + 5 by rfl, div_pow_step, d1]; exact div_mul_add hs
  have d3 : w / 2 ^ 16 = who + 2 ^ 10 * (idx + 2 ^ 6 * (st + 2 ^ 8 * hb)) := by
    rw [show (16 : Nat) = 13 + 3 by rfl, div_pow_step, d2]; exact div_mul_add hj
  have d4 : w / 2 ^ 26 = idx + 2 ^ 6 * (st + 2 ^ 8 * hb) := by
    rw [show (26 : Nat) = 16 + 10 by rfl, div_pow_step, d3]; exact div_mul_add hw
  have d5 : w / 2 ^ 32 = st + 2 ^ 8 * hb := by
    rw [show (32 : Nat) = 26 + 6 by rfl, div_pow_step, d4]; exact div_mul_add hi
  have d6 : w / 2 ^ 40 = hb := by
    rw [show (40 : Nat) = 32 + 8 by rfl, div_pow_step, d5]; exact div_mul_add hst
  refine ⟨lt_trans hlt1 (Nat.pow_lt_pow_right (by decide) (by decide)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw_eq]; exact mod_mul_add ht
  · rw [d1]; exact mod_mul_add hs
  · rw [d2]; exact mod_mul_add hj
  · rw [d3]; exact mod_mul_add hw
  · rw [d4]; exact mod_mul_add hi
  · rw [d5]; exact mod_mul_add hst
  · rw [d6]; exact Nat.mod_eq_of_lt hhb

private theorem unpack_ftsNode_w0 {t s j who pidx lhb rhb : Nat}
    (ht : t < 2 ^ 8) (hs : s < 2 ^ 5) (hj : j < 2 ^ 11) (hw : who < 2 ^ 12)
    (hi : pidx < 2 ^ 4) (hlb : lhb < 2) (hrb : rhb < 2) :
    let w := t + s * 2 ^ 8 + j * 2 ^ 13 + who * 2 ^ 24 + pidx * 2 ^ 36 + lhb * 2 ^ 40 + rhb * 2 ^ 41
    w < 2 ^ 64 ∧ w % 256 = t ∧ w / 2 ^ 8 % 32 = s ∧ w / 2 ^ 13 % 2048 = j ∧
    w / 2 ^ 24 % 4096 = who ∧ w / 2 ^ 36 % 16 = pidx ∧ w / 2 ^ 40 % 2 = lhb ∧
    w / 2 ^ 41 % 2 = rhb := by
  intro w
  have hw_eq : w = t + 2 ^ 8 * (s + 2 ^ 5 * (j + 2 ^ 11 * (who + 2 ^ 12 * (pidx + 2 ^ 4 * (lhb + 2 ^ 1 * rhb))))) := by
    dsimp [w]; ring
  have hlt6 : lhb + 2 ^ 1 * rhb < 2 ^ 2 := by
    have := add_pow_lt (show lhb < 2 ^ 1 by exact hlb) (show rhb < 2 ^ 1 by exact hrb); rwa [← pow_add] at this
  have hlt5 : pidx + 2 ^ 4 * (lhb + 2 ^ 1 * rhb) < 2 ^ 6 := by
    have := add_pow_lt hi hlt6; rwa [← pow_add] at this
  have hlt4 : who + 2 ^ 12 * (pidx + 2 ^ 4 * (lhb + 2 ^ 1 * rhb)) < 2 ^ 18 := by
    have := add_pow_lt hw hlt5; rwa [← pow_add] at this
  have hlt3 : j + 2 ^ 11 * (who + 2 ^ 12 * (pidx + 2 ^ 4 * (lhb + 2 ^ 1 * rhb))) < 2 ^ 29 := by
    have := add_pow_lt hj hlt4; rwa [← pow_add] at this
  have hlt2 : s + 2 ^ 5 * (j + 2 ^ 11 * (who + 2 ^ 12 * (pidx + 2 ^ 4 * (lhb + 2 ^ 1 * rhb)))) < 2 ^ 34 := by
    have := add_pow_lt hs hlt3; rwa [← pow_add] at this
  have hlt1 : w < 2 ^ 42 := by
    rw [hw_eq]; have := add_pow_lt ht hlt2; rwa [← pow_add] at this
  have d1 : w / 2 ^ 8 = s + 2 ^ 5 * (j + 2 ^ 11 * (who + 2 ^ 12 * (pidx + 2 ^ 4 * (lhb + 2 ^ 1 * rhb)))) := by
    rw [hw_eq]; exact div_mul_add ht
  have d2 : w / 2 ^ 13 = j + 2 ^ 11 * (who + 2 ^ 12 * (pidx + 2 ^ 4 * (lhb + 2 ^ 1 * rhb))) := by
    rw [show (13 : Nat) = 8 + 5 by rfl, div_pow_step, d1]; exact div_mul_add hs
  have d3 : w / 2 ^ 24 = who + 2 ^ 12 * (pidx + 2 ^ 4 * (lhb + 2 ^ 1 * rhb)) := by
    rw [show (24 : Nat) = 13 + 11 by rfl, div_pow_step, d2]; exact div_mul_add hj
  have d4 : w / 2 ^ 36 = pidx + 2 ^ 4 * (lhb + 2 ^ 1 * rhb) := by
    rw [show (36 : Nat) = 24 + 12 by rfl, div_pow_step, d3]; exact div_mul_add hw
  have d5 : w / 2 ^ 40 = lhb + 2 ^ 1 * rhb := by
    rw [show (40 : Nat) = 36 + 4 by rfl, div_pow_step, d4]; exact div_mul_add hi
  have d6 : w / 2 ^ 41 = rhb := by
    rw [show (41 : Nat) = 40 + 1 by rfl, div_pow_step, d5]; exact div_mul_add (show lhb < 2 ^ 1 by exact hlb)
  refine ⟨lt_trans hlt1 (Nat.pow_lt_pow_right (by decide) (by decide)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw_eq]; exact mod_mul_add ht
  · rw [d1]; exact mod_mul_add hs
  · rw [d2]; exact mod_mul_add hj
  · rw [d3]; exact mod_mul_add hw
  · rw [d4]; exact mod_mul_add hi
  · rw [d5]; exact mod_mul_add (show lhb < 2 ^ 1 by exact hlb)
  · rw [d6]; exact Nat.mod_eq_of_lt hrb

private theorem unpack_ftsLeaf_w0 {t who leaf hb : Nat}
    (ht : t < 2 ^ 8) (hw : who < 2 ^ 12) (hl : leaf < 2 ^ 20) (hhb : hb < 2) :
    let w := t + who * 2 ^ 8 + leaf * 2 ^ 20 + hb * 2 ^ 40
    w < 2 ^ 64 ∧ w % 256 = t ∧ w / 2 ^ 8 % 4096 = who ∧
    w / 2 ^ 20 % 2 ^ 20 = leaf ∧ w / 2 ^ 40 % 2 = hb := by
  intro w
  have hw_eq : w = t + 2 ^ 8 * (who + 2 ^ 12 * (leaf + 2 ^ 20 * hb)) := by dsimp [w]; ring
  have hlt3 : leaf + 2 ^ 20 * hb < 2 ^ 21 := by
    have := add_pow_lt hl (show hb < 2 ^ 1 by exact hhb); rwa [← pow_add] at this
  have hlt2 : who + 2 ^ 12 * (leaf + 2 ^ 20 * hb) < 2 ^ 33 := by
    have := add_pow_lt hw hlt3; rwa [← pow_add] at this
  have hlt1 : w < 2 ^ 41 := by
    rw [hw_eq]; have := add_pow_lt ht hlt2; rwa [← pow_add] at this
  have d1 : w / 2 ^ 8 = who + 2 ^ 12 * (leaf + 2 ^ 20 * hb) := by rw [hw_eq]; exact div_mul_add ht
  have d2 : w / 2 ^ 20 = leaf + 2 ^ 20 * hb := by
    rw [show (20 : Nat) = 8 + 12 by rfl, div_pow_step, d1]; exact div_mul_add hw
  have d3 : w / 2 ^ 40 = hb := by
    rw [show (40 : Nat) = 20 + 20 by rfl, div_pow_step, d2]; exact div_mul_add hl
  refine ⟨lt_trans hlt1 (Nat.pow_lt_pow_right (by decide) (by decide)), ?_, ?_, ?_, ?_⟩
  · rw [hw_eq]; exact mod_mul_add ht
  · rw [d1]; exact mod_mul_add hw
  · rw [d2]; exact mod_mul_add hl
  · rw [d3]; exact Nat.mod_eq_of_lt hhb

private theorem unpack_wotsCh_w0 {t l leaf ci st hb : Nat}
    (ht : t < 2 ^ 8) (hl : l < 2 ^ 4) (hlf : leaf < 2 ^ 12) (hci : ci < 2 ^ 8)
    (hst : st < 2 ^ 8) (hhb : hb < 2) :
    let w := t + l * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24 + st * 2 ^ 32 + hb * 2 ^ 40
    w < 2 ^ 64 ∧ w % 256 = t ∧ w / 2 ^ 8 % 16 = l ∧ w / 2 ^ 12 % 4096 = leaf ∧
    w / 2 ^ 24 % 256 = ci ∧ w / 2 ^ 32 % 256 = st ∧ w / 2 ^ 40 % 2 = hb := by
  intro w
  have hw_eq : w = t + 2 ^ 8 * (l + 2 ^ 4 * (leaf + 2 ^ 12 * (ci + 2 ^ 8 * (st + 2 ^ 8 * hb)))) := by
    dsimp [w]; ring
  have hlt5 : st + 2 ^ 8 * hb < 2 ^ 9 := by
    have := add_pow_lt hst (show hb < 2 ^ 1 by exact hhb); rwa [← pow_add] at this
  have hlt4 : ci + 2 ^ 8 * (st + 2 ^ 8 * hb) < 2 ^ 17 := by
    have := add_pow_lt hci hlt5; rwa [← pow_add] at this
  have hlt3 : leaf + 2 ^ 12 * (ci + 2 ^ 8 * (st + 2 ^ 8 * hb)) < 2 ^ 29 := by
    have := add_pow_lt hlf hlt4; rwa [← pow_add] at this
  have hlt2 : l + 2 ^ 4 * (leaf + 2 ^ 12 * (ci + 2 ^ 8 * (st + 2 ^ 8 * hb))) < 2 ^ 33 := by
    have := add_pow_lt hl hlt3; rwa [← pow_add] at this
  have hlt1 : w < 2 ^ 41 := by
    rw [hw_eq]; have := add_pow_lt ht hlt2; rwa [← pow_add] at this
  have d1 : w / 2 ^ 8 = l + 2 ^ 4 * (leaf + 2 ^ 12 * (ci + 2 ^ 8 * (st + 2 ^ 8 * hb))) := by
    rw [hw_eq]; exact div_mul_add ht
  have d2 : w / 2 ^ 12 = leaf + 2 ^ 12 * (ci + 2 ^ 8 * (st + 2 ^ 8 * hb)) := by
    rw [show (12 : Nat) = 8 + 4 by rfl, div_pow_step, d1]; exact div_mul_add hl
  have d3 : w / 2 ^ 24 = ci + 2 ^ 8 * (st + 2 ^ 8 * hb) := by
    rw [show (24 : Nat) = 12 + 12 by rfl, div_pow_step, d2]; exact div_mul_add hlf
  have d4 : w / 2 ^ 32 = st + 2 ^ 8 * hb := by
    rw [show (32 : Nat) = 24 + 8 by rfl, div_pow_step, d3]; exact div_mul_add hci
  have d5 : w / 2 ^ 40 = hb := by
    rw [show (40 : Nat) = 32 + 8 by rfl, div_pow_step, d4]; exact div_mul_add hst
  refine ⟨lt_trans hlt1 (Nat.pow_lt_pow_right (by decide) (by decide)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw_eq]; exact mod_mul_add ht
  · rw [d1]; exact mod_mul_add hl
  · rw [d2]; exact mod_mul_add hlf
  · rw [d3]; exact mod_mul_add hci
  · rw [d4]; exact mod_mul_add hst
  · rw [d5]; exact Nat.mod_eq_of_lt hhb

private theorem unpack_wotsPk_w0 {t l leaf mask : Nat}
    (ht : t < 2 ^ 8) (hl : l < 2 ^ 4) (hlf : leaf < 2 ^ 12) (hm : mask < 2 ^ 23) :
    let w := t + l * 2 ^ 8 + leaf * 2 ^ 12 + mask * 2 ^ 24
    w < 2 ^ 64 ∧ w % 256 = t ∧ w / 2 ^ 8 % 16 = l ∧ w / 2 ^ 12 % 4096 = leaf ∧
    w / 2 ^ 24 = mask := by
  intro w
  have hw_eq : w = t + 2 ^ 8 * (l + 2 ^ 4 * (leaf + 2 ^ 12 * mask)) := by dsimp [w]; ring
  have hlt3 : leaf + 2 ^ 12 * mask < 2 ^ 35 := by
    have := add_pow_lt hlf hm; rwa [← pow_add] at this
  have hlt2 : l + 2 ^ 4 * (leaf + 2 ^ 12 * mask) < 2 ^ 39 := by
    have := add_pow_lt hl hlt3; rwa [← pow_add] at this
  have hlt1 : w < 2 ^ 47 := by
    rw [hw_eq]; have := add_pow_lt ht hlt2; rwa [← pow_add] at this
  have d1 : w / 2 ^ 8 = l + 2 ^ 4 * (leaf + 2 ^ 12 * mask) := by rw [hw_eq]; exact div_mul_add ht
  have d2 : w / 2 ^ 12 = leaf + 2 ^ 12 * mask := by
    rw [show (12 : Nat) = 8 + 4 by rfl, div_pow_step, d1]; exact div_mul_add hl
  have d3 : w / 2 ^ 24 = mask := by
    rw [show (24 : Nat) = 12 + 12 by rfl, div_pow_step, d2]; exact div_mul_add hlf
  refine ⟨lt_trans hlt1 (Nat.pow_lt_pow_right (by decide) (by decide)), ?_, ?_, ?_, d3⟩
  · rw [hw_eq]; exact mod_mul_add ht
  · rw [d1]; exact mod_mul_add hl
  · rw [d2]; exact mod_mul_add hlf

private theorem unpack_htNode_w0 {t l h idx lhb rhb : Nat}
    (ht : t < 2 ^ 8) (hl : l < 2 ^ 4) (hh : h < 2 ^ 4) (hi : idx < 2 ^ 24)
    (hlb : lhb < 2) (hrb : rhb < 2) :
    let w := t + l * 2 ^ 8 + h * 2 ^ 12 + idx * 2 ^ 16 + lhb * 2 ^ 40 + rhb * 2 ^ 41
    w < 2 ^ 64 ∧ w % 256 = t ∧ w / 2 ^ 8 % 16 = l ∧ w / 2 ^ 12 % 16 = h ∧
    w / 2 ^ 16 % 2 ^ 24 = idx ∧ w / 2 ^ 40 % 2 = lhb ∧ w / 2 ^ 41 % 2 = rhb := by
  intro w
  have hw_eq : w = t + 2 ^ 8 * (l + 2 ^ 4 * (h + 2 ^ 4 * (idx + 2 ^ 24 * (lhb + 2 ^ 1 * rhb)))) := by
    dsimp [w]; ring
  have hlt5 : lhb + 2 ^ 1 * rhb < 2 ^ 2 := by
    have := add_pow_lt (show lhb < 2 ^ 1 by exact hlb) (show rhb < 2 ^ 1 by exact hrb); rwa [← pow_add] at this
  have hlt4 : idx + 2 ^ 24 * (lhb + 2 ^ 1 * rhb) < 2 ^ 26 := by
    have := add_pow_lt hi hlt5; rwa [← pow_add] at this
  have hlt3 : h + 2 ^ 4 * (idx + 2 ^ 24 * (lhb + 2 ^ 1 * rhb)) < 2 ^ 30 := by
    have := add_pow_lt hh hlt4; rwa [← pow_add] at this
  have hlt2 : l + 2 ^ 4 * (h + 2 ^ 4 * (idx + 2 ^ 24 * (lhb + 2 ^ 1 * rhb))) < 2 ^ 34 := by
    have := add_pow_lt hl hlt3; rwa [← pow_add] at this
  have hlt1 : w < 2 ^ 42 := by
    rw [hw_eq]; have := add_pow_lt ht hlt2; rwa [← pow_add] at this
  have d1 : w / 2 ^ 8 = l + 2 ^ 4 * (h + 2 ^ 4 * (idx + 2 ^ 24 * (lhb + 2 ^ 1 * rhb))) := by
    rw [hw_eq]; exact div_mul_add ht
  have d2 : w / 2 ^ 12 = h + 2 ^ 4 * (idx + 2 ^ 24 * (lhb + 2 ^ 1 * rhb)) := by
    rw [show (12 : Nat) = 8 + 4 by rfl, div_pow_step, d1]; exact div_mul_add hl
  have d3 : w / 2 ^ 16 = idx + 2 ^ 24 * (lhb + 2 ^ 1 * rhb) := by
    rw [show (16 : Nat) = 12 + 4 by rfl, div_pow_step, d2]; exact div_mul_add hh
  have d4 : w / 2 ^ 40 = lhb + 2 ^ 1 * rhb := by
    rw [show (40 : Nat) = 16 + 24 by rfl, div_pow_step, d3]; exact div_mul_add hi
  have d5 : w / 2 ^ 41 = rhb := by
    rw [show (41 : Nat) = 40 + 1 by rfl, div_pow_step, d4]; exact div_mul_add (show lhb < 2 ^ 1 by exact hlb)
  refine ⟨lt_trans hlt1 (Nat.pow_lt_pow_right (by decide) (by decide)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw_eq]; exact mod_mul_add ht
  · rw [d1]; exact mod_mul_add hl
  · rw [d2]; exact mod_mul_add hh
  · rw [d3]; exact mod_mul_add hi
  · rw [d4]; exact mod_mul_add (show lhb < 2 ^ 1 by exact hlb)
  · rw [d5]; exact Nat.mod_eq_of_lt hrb

private theorem unpack_ftsPrf_w0 {t who pair : Nat}
    (ht : t < 2 ^ 8) (hw : who < 2 ^ 12) (hpr : pair < 2 ^ 44) :
    let w := t + who * 2 ^ 8 + pair * 2 ^ 20
    w < 2 ^ 64 ∧ w % 256 = t ∧ w / 2 ^ 8 % 4096 = who ∧ w / 2 ^ 20 % 2 ^ 44 = pair := by
  intro w
  have hw_eq : w = t + 2 ^ 8 * (who + 2 ^ 12 * pair) := by dsimp [w]; ring
  have hlt2 : who + 2 ^ 12 * pair < 2 ^ 56 := by
    have := add_pow_lt hw hpr; rwa [← pow_add] at this
  have hlt1 : w < 2 ^ 64 := by
    rw [hw_eq]; have := add_pow_lt ht hlt2; rwa [← pow_add] at this
  have d1 : w / 2 ^ 8 = who + 2 ^ 12 * pair := by rw [hw_eq]; exact div_mul_add ht
  have d2 : w / 2 ^ 20 = pair := by
    rw [show (20 : Nat) = 8 + 12 by rfl, div_pow_step, d1]; exact div_mul_add hw
  refine ⟨hlt1, ?_, ?_, ?_⟩
  · rw [hw_eq]; exact mod_mul_add ht
  · rw [d1]; exact mod_mul_add hw
  · rw [d2]; exact Nat.mod_eq_of_lt hpr

private theorem unpack_hWots_w0 {t l leaf ctr lhb rhb : Nat}
    (ht : t < 2 ^ 8) (hl : l < 2 ^ 4) (hlf : leaf < 2 ^ 12) (hc : ctr < 2 ^ 24)
    (hlb : lhb < 2) (hrb : rhb < 2) :
    let w := t + l * 2 ^ 8 + leaf * 2 ^ 12 + ctr * 2 ^ 24 + lhb * 2 ^ 48 + rhb * 2 ^ 49
    w < 2 ^ 64 ∧ w % 256 = t ∧ w / 2 ^ 8 % 16 = l ∧ w / 2 ^ 12 % 4096 = leaf ∧
    w / 2 ^ 24 % 2 ^ 24 = ctr ∧ w / 2 ^ 48 % 2 = lhb ∧ w / 2 ^ 49 % 2 = rhb := by
  intro w
  have hw_eq : w = t + 2 ^ 8 * (l + 2 ^ 4 * (leaf + 2 ^ 12 * (ctr + 2 ^ 24 * (lhb + 2 ^ 1 * rhb)))) := by
    dsimp [w]; ring
  have hlt5 : lhb + 2 ^ 1 * rhb < 2 ^ 2 := by
    have := add_pow_lt (show lhb < 2 ^ 1 by exact hlb) (show rhb < 2 ^ 1 by exact hrb); rwa [← pow_add] at this
  have hlt4 : ctr + 2 ^ 24 * (lhb + 2 ^ 1 * rhb) < 2 ^ 26 := by
    have := add_pow_lt hc hlt5; rwa [← pow_add] at this
  have hlt3 : leaf + 2 ^ 12 * (ctr + 2 ^ 24 * (lhb + 2 ^ 1 * rhb)) < 2 ^ 38 := by
    have := add_pow_lt hlf hlt4; rwa [← pow_add] at this
  have hlt2 : l + 2 ^ 4 * (leaf + 2 ^ 12 * (ctr + 2 ^ 24 * (lhb + 2 ^ 1 * rhb))) < 2 ^ 42 := by
    have := add_pow_lt hl hlt3; rwa [← pow_add] at this
  have hlt1 : w < 2 ^ 50 := by
    rw [hw_eq]; have := add_pow_lt ht hlt2; rwa [← pow_add] at this
  have d1 : w / 2 ^ 8 = l + 2 ^ 4 * (leaf + 2 ^ 12 * (ctr + 2 ^ 24 * (lhb + 2 ^ 1 * rhb))) := by
    rw [hw_eq]; exact div_mul_add ht
  have d2 : w / 2 ^ 12 = leaf + 2 ^ 12 * (ctr + 2 ^ 24 * (lhb + 2 ^ 1 * rhb)) := by
    rw [show (12 : Nat) = 8 + 4 by rfl, div_pow_step, d1]; exact div_mul_add hl
  have d3 : w / 2 ^ 24 = ctr + 2 ^ 24 * (lhb + 2 ^ 1 * rhb) := by
    rw [show (24 : Nat) = 12 + 12 by rfl, div_pow_step, d2]; exact div_mul_add hlf
  have d4 : w / 2 ^ 48 = lhb + 2 ^ 1 * rhb := by
    rw [show (48 : Nat) = 24 + 24 by rfl, div_pow_step, d3]; exact div_mul_add hc
  have d5 : w / 2 ^ 49 = rhb := by
    rw [show (49 : Nat) = 48 + 1 by rfl, div_pow_step, d4]; exact div_mul_add (show lhb < 2 ^ 1 by exact hlb)
  refine ⟨lt_trans hlt1 (Nat.pow_lt_pow_right (by decide) (by decide)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw_eq]; exact mod_mul_add ht
  · rw [d1]; exact mod_mul_add hl
  · rw [d2]; exact mod_mul_add hlf
  · rw [d3]; exact mod_mul_add hc
  · rw [d4]; exact mod_mul_add (show lhb < 2 ^ 1 by exact hlb)
  · rw [d5]; exact Nat.mod_eq_of_lt hrb

private theorem htInst_lt_pow64 : HT_INST < 2 ^ 64 := by decide

private theorem frame_siteQuery_ftsTermLeafGuard (pos : Fin HT_INST) (who : Fin W_FULL)
    (leaf : Fin 4) (st : Fin CAPS_TERM_2) (x : Node) :
    frame (siteQuery (.ftsTermLeafGuard pos who leaf st) [x]) =
      some (.ftsTermLeafGuard pos who leaf st, [x]) := by
  apply frame_eq_some_of_cand _ rfl
  have hp := pos.isLt; have hw := who.isLt; have hl := leaf.isLt; have hst := st.isLt
  have hu := unpack_ftsGuard_w0 (t := TAG_FTS_GUARD) (s := S_TERM) (j := 2) (who := who.val)
    (idx := leaf.val) (st := st.val) (hb := nodeHiBit x)
    (by decide) (by decide) (by decide)
    (lt_trans hw (by decide)) (lt_trans hl (by decide)) (lt_trans hst (by decide))
    (nodeHiBit_lt_two x)
  rcases hu with ⟨hlt64, htag, hsEq, hjEq, hwEq, hiEq, hstEq, hhbEq⟩
  have hw0 : (unpackWord (wireFtsGuard pos.val S_TERM 2 who.val leaf.val st.val x).2 0).toNat =
      TAG_FTS_GUARD + S_TERM * 2 ^ 8 + 2 * 2 ^ 13 + who.val * 2 ^ 16 +
      leaf.val * 2 ^ 26 + st.val * 2 ^ 32 + nodeHiBit x * 2 ^ 40 := by
    rw [wireFtsGuard, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hw1 : (unpackWord (wireFtsGuard pos.val S_TERM 2 who.val leaf.val st.val x).2 1).toNat = pos.val := by
    rw [wireFtsGuard, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hp htInst_lt_pow64)]
  have hw2 : unpackWord (wireFtsGuard pos.val S_TERM 2 who.val leaf.val st.val x).2 2 = nodeLo0 x :=
    query_word 1 (by decide) _ (by decide)
  have hw3 : unpackWord (wireFtsGuard pos.val S_TERM 2 who.val leaf.val st.val x).2 3 = nodeLo1 x :=
    query_word 1 (by decide) _ (by decide)
  change frameCand (wireFtsGuard pos.val S_TERM 2 who.val leaf.val st.val x) = _
  simp only [frameCand, hw0, hw1, htag, ↓reduceIte]
  rw [frameCandFtsGuard, hsEq, hjEq, hwEq, hiEq, hstEq, hhbEq]
  simp only [frameCandFtsGuardAux, hw2, hw3, decide_nodeHiBit_eq_one, wordsToNode_parts,
    hp, show ¬ S_TERM < R_MID by decide, ↓reduceDIte, ↓reduceIte, hw, hl, hst, Fin.eta]

private theorem frame_siteQuery_ftsTermLeaf (pos : Fin HT_INST) (who : Fin W_FULL)
    (leaf : Fin 4) (x : Node) :
    frame (siteQuery (.ftsTermLeaf pos who leaf) [x]) = some (.ftsTermLeaf pos who leaf, [x]) := by
  apply frame_eq_some_of_cand _ rfl
  have hp := pos.isLt; have hw := who.isLt; have hl := leaf.isLt
  have hu := unpack_ftsLeaf_w0 (t := TAG_FTS_LEAF) (who := who.val) (leaf := leaf.val)
    (hb := nodeHiBit x) (by decide) (lt_trans hw (by decide)) (lt_trans hl (by decide))
    (nodeHiBit_lt_two x)
  rcases hu with ⟨hlt64, htag, hwEq, hlEq, hhbEq⟩
  have hw0 : (unpackWord (wireFtsLeaf pos.val who.val leaf.val x).2 0).toNat =
      TAG_FTS_LEAF + who.val * 2 ^ 8 + leaf.val * 2 ^ 20 + nodeHiBit x * 2 ^ 40 := by
    rw [wireFtsLeaf, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hw1 : (unpackWord (wireFtsLeaf pos.val who.val leaf.val x).2 1).toNat = pos.val := by
    rw [wireFtsLeaf, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hp htInst_lt_pow64)]
  have hw2 : unpackWord (wireFtsLeaf pos.val who.val leaf.val x).2 2 = nodeLo0 x :=
    query_word 1 (by decide) _ (by decide)
  have hw3 : unpackWord (wireFtsLeaf pos.val who.val leaf.val x).2 3 = nodeLo1 x :=
    query_word 1 (by decide) _ (by decide)
  change frameCand (wireFtsLeaf pos.val who.val leaf.val x) = _
  simp only [frameCand, hw0, hw1, htag, show TAG_FTS_LEAF ≠ TAG_FTS_GUARD by decide,
    show TAG_FTS_LEAF ≠ TAG_FTS_NODE by decide, ↓reduceIte]
  rw [frameCandFtsLeaf, hwEq, hlEq, hhbEq]
  simp only [frameCandFtsLeafAux, hw2, hw3, decide_nodeHiBit_eq_one, wordsToNode_parts,
    hp, hw, hl, ↓reduceDIte, Fin.eta]

private theorem frame_siteQuery_ftsTermEdgeGuard (pos : Fin HT_INST) (who : Fin W_FULL)
    (j : Fin L_TERM) (idx : Fin (2 ^ (j.val + 1))) (st : Fin (termCap j.val)) (x : Node) :
    frame (siteQuery (.ftsTermEdgeGuard pos who j idx st) [x]) =
      some (.ftsTermEdgeGuard pos who j idx st, [x]) := by
  apply frame_eq_some_of_cand _ rfl
  have hp := pos.isLt; have hw := who.isLt; have hj := j.isLt; have hi := idx.isLt; have hst := st.isLt
  have hi64 : idx.val < 2 ^ 6 :=
    lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by unfold L_TERM at hj; omega))
  have hst256 : st.val < 2 ^ 8 := lt_of_lt_of_le hst (by fin_cases j <;> decide)
  have hu := unpack_ftsGuard_w0 (t := TAG_FTS_GUARD) (s := S_TERM) (j := j.val) (who := who.val)
    (idx := idx.val) (st := st.val) (hb := nodeHiBit x)
    (by decide) (by decide) (lt_trans hj (by decide)) (lt_trans hw (by decide))
    hi64 hst256 (nodeHiBit_lt_two x)
  rcases hu with ⟨hlt64, htag, hsEq, hjEq, hwEq, hiEq, hstEq, hhbEq⟩
  have hw0 : (unpackWord (wireFtsGuard pos.val S_TERM j.val who.val idx.val st.val x).2 0).toNat =
      TAG_FTS_GUARD + S_TERM * 2 ^ 8 + j.val * 2 ^ 13 + who.val * 2 ^ 16 +
      idx.val * 2 ^ 26 + st.val * 2 ^ 32 + nodeHiBit x * 2 ^ 40 := by
    rw [wireFtsGuard, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hw1 : (unpackWord (wireFtsGuard pos.val S_TERM j.val who.val idx.val st.val x).2 1).toNat = pos.val := by
    rw [wireFtsGuard, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hp htInst_lt_pow64)]
  have hw2 : unpackWord (wireFtsGuard pos.val S_TERM j.val who.val idx.val st.val x).2 2 = nodeLo0 x :=
    query_word 1 (by decide) _ (by decide)
  have hw3 : unpackWord (wireFtsGuard pos.val S_TERM j.val who.val idx.val st.val x).2 3 = nodeLo1 x :=
    query_word 1 (by decide) _ (by decide)
  change frameCand (wireFtsGuard pos.val S_TERM j.val who.val idx.val st.val x) = _
  simp only [frameCand, hw0, hw1, htag, ↓reduceIte]
  rw [frameCandFtsGuard, hsEq, hjEq, hwEq, hiEq, hstEq, hhbEq]
  simp only [frameCandFtsGuardAux, hw2, hw3, decide_nodeHiBit_eq_one, wordsToNode_parts,
    hp, show ¬ S_TERM < R_MID by decide, show j.val ≠ 2 by unfold L_TERM at hj; omega,
    ↓reduceDIte, ↓reduceIte, hw, hj, hi, hst, Fin.eta]

private theorem frame_siteQuery_ftsTermNode (pos : Fin HT_INST) (who : Fin W_FULL)
    (j : Fin L_TERM) (pidx : Fin (2 ^ j.val)) (lt rt : Node) :
    frame (siteQuery (.ftsTermNode pos who j pidx) [lt, rt]) =
      some (.ftsTermNode pos who j pidx, [lt, rt]) := by
  apply frame_eq_some_of_cand _ rfl
  have hp := pos.isLt; have hw := who.isLt; have hj := j.isLt; have hi := pidx.isLt
  have hi16 : pidx.val < 2 ^ 4 :=
    lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by unfold L_TERM at hj; omega))
  have hu := unpack_ftsNode_w0 (t := TAG_FTS_NODE) (s := S_TERM) (j := j.val) (who := who.val)
    (pidx := pidx.val) (lhb := nodeHiBit lt) (rhb := nodeHiBit rt)
    (by decide) (by decide) (lt_trans hj (by decide)) (lt_trans hw (by decide))
    hi16 (nodeHiBit_lt_two lt) (nodeHiBit_lt_two rt)
  rcases hu with ⟨hlt64, htag, hsEq, hjEq, hwEq, hiEq, hlbEq, hrbEq⟩
  have hw0 : (unpackWord (wireFtsNode pos.val S_TERM j.val who.val pidx.val lt rt).2 0).toNat =
      TAG_FTS_NODE + S_TERM * 2 ^ 8 + j.val * 2 ^ 13 + who.val * 2 ^ 24 +
      pidx.val * 2 ^ 36 + nodeHiBit lt * 2 ^ 40 + nodeHiBit rt * 2 ^ 41 := by
    rw [wireFtsNode, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hw1 : (unpackWord (wireFtsNode pos.val S_TERM j.val who.val pidx.val lt rt).2 1).toNat = pos.val := by
    rw [wireFtsNode, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hp htInst_lt_pow64)]
  have hw2 : unpackWord (wireFtsNode pos.val S_TERM j.val who.val pidx.val lt rt).2 2 = nodeLo0 lt :=
    query_word 1 (by decide) _ (by decide)
  have hw3 : unpackWord (wireFtsNode pos.val S_TERM j.val who.val pidx.val lt rt).2 3 = nodeLo1 lt :=
    query_word 1 (by decide) _ (by decide)
  have hw4 : unpackWord (wireFtsNode pos.val S_TERM j.val who.val pidx.val lt rt).2 4 = nodeLo0 rt :=
    query_word 1 (by decide) _ (by decide)
  have hw5 : unpackWord (wireFtsNode pos.val S_TERM j.val who.val pidx.val lt rt).2 5 = nodeLo1 rt :=
    query_word 1 (by decide) _ (by decide)
  change frameCand (wireFtsNode pos.val S_TERM j.val who.val pidx.val lt rt) = _
  simp only [frameCand, hw0, hw1, htag, show TAG_FTS_NODE ≠ TAG_FTS_GUARD by decide, ↓reduceIte]
  rw [frameCandFtsNode, hsEq, hjEq, hwEq, hiEq, hlbEq, hrbEq]
  simp only [frameCandFtsNodeAux, hw2, hw3, hw4, hw5, decide_nodeHiBit_eq_one, wordsToNode_parts,
    hp, show ¬ S_TERM < R_MID by decide, ↓reduceDIte, ↓reduceIte, hw, hj, hi, Fin.eta]

private theorem frame_siteQuery_ftsMidEdgeGuard (pos : Fin HT_INST) (s : Fin R_MID)
    (who : Fin (ftsRowWidth s.val)) (j : Fin L_MID) (idx : Fin (2 ^ (j.val + 1)))
    (st : Fin (midPhysCap j.val)) (x : Node) :
    frame (siteQuery (.ftsMidEdgeGuard pos s who j idx st) [x]) =
      some (.ftsMidEdgeGuard pos s who j idx st, [x]) := by
  apply frame_eq_some_of_cand _ rfl
  have hp := pos.isLt; have hs := s.isLt; have hw := who.isLt; have hj := j.isLt
  have hi := idx.isLt; have hst := st.isLt
  have hw1024 : who.val < 2 ^ 10 := lt_of_lt_of_le hw (le_trans (ftsRowWidth_le_full s.val) (by decide))
  have hi64 : idx.val < 2 ^ 6 :=
    lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by unfold L_MID at hj; omega))
  have hst256 : st.val < 2 ^ 8 := lt_of_lt_of_le hst (by fin_cases j <;> decide)
  have hu := unpack_ftsGuard_w0 (t := TAG_FTS_GUARD) (s := s.val) (j := j.val) (who := who.val)
    (idx := idx.val) (st := st.val) (hb := nodeHiBit x)
    (by decide) (lt_trans hs (by decide)) (lt_trans hj (by decide)) hw1024 hi64 hst256
    (nodeHiBit_lt_two x)
  rcases hu with ⟨hlt64, htag, hsEq, hjEq, hwEq, hiEq, hstEq, hhbEq⟩
  have hw0 : (unpackWord (wireFtsGuard pos.val s.val j.val who.val idx.val st.val x).2 0).toNat =
      TAG_FTS_GUARD + s.val * 2 ^ 8 + j.val * 2 ^ 13 + who.val * 2 ^ 16 +
      idx.val * 2 ^ 26 + st.val * 2 ^ 32 + nodeHiBit x * 2 ^ 40 := by
    rw [wireFtsGuard, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hw1 : (unpackWord (wireFtsGuard pos.val s.val j.val who.val idx.val st.val x).2 1).toNat = pos.val := by
    rw [wireFtsGuard, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hp htInst_lt_pow64)]
  have hw2 : unpackWord (wireFtsGuard pos.val s.val j.val who.val idx.val st.val x).2 2 = nodeLo0 x :=
    query_word 1 (by decide) _ (by decide)
  have hw3 : unpackWord (wireFtsGuard pos.val s.val j.val who.val idx.val st.val x).2 3 = nodeLo1 x :=
    query_word 1 (by decide) _ (by decide)
  change frameCand (wireFtsGuard pos.val s.val j.val who.val idx.val st.val x) = _
  simp only [frameCand, hw0, hw1, htag, ↓reduceIte]
  rw [frameCandFtsGuard, hsEq, hjEq, hwEq, hiEq, hstEq, hhbEq]
  simp only [frameCandFtsGuardAux, hw2, hw3, decide_nodeHiBit_eq_one, wordsToNode_parts,
    hp, hs, hw, hj, hi, hst, ↓reduceDIte, Fin.eta]

private theorem frame_siteQuery_ftsMidNode (pos : Fin HT_INST) (s : Fin R_MID)
    (who : Fin (ftsRowWidth s.val)) (j : Fin L_MID) (pidx : Fin (2 ^ j.val)) (lt rt : Node) :
    frame (siteQuery (.ftsMidNode pos s who j pidx) [lt, rt]) =
      some (.ftsMidNode pos s who j pidx, [lt, rt]) := by
  apply frame_eq_some_of_cand _ rfl
  have hp := pos.isLt; have hs := s.isLt; have hw := who.isLt; have hj := j.isLt; have hi := pidx.isLt
  have hw4096 : who.val < 2 ^ 12 := lt_of_lt_of_le hw (le_trans (ftsRowWidth_le_full s.val) (by decide))
  have hi16 : pidx.val < 2 ^ 4 :=
    lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by unfold L_MID at hj; omega))
  have hu := unpack_ftsNode_w0 (t := TAG_FTS_NODE) (s := s.val) (j := j.val) (who := who.val)
    (pidx := pidx.val) (lhb := nodeHiBit lt) (rhb := nodeHiBit rt)
    (by decide) (lt_trans hs (by decide)) (lt_trans hj (by decide)) hw4096 hi16
    (nodeHiBit_lt_two lt) (nodeHiBit_lt_two rt)
  rcases hu with ⟨hlt64, htag, hsEq, hjEq, hwEq, hiEq, hlbEq, hrbEq⟩
  have hw0 : (unpackWord (wireFtsNode pos.val s.val j.val who.val pidx.val lt rt).2 0).toNat =
      TAG_FTS_NODE + s.val * 2 ^ 8 + j.val * 2 ^ 13 + who.val * 2 ^ 24 +
      pidx.val * 2 ^ 36 + nodeHiBit lt * 2 ^ 40 + nodeHiBit rt * 2 ^ 41 := by
    rw [wireFtsNode, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hw1 : (unpackWord (wireFtsNode pos.val s.val j.val who.val pidx.val lt rt).2 1).toNat = pos.val := by
    rw [wireFtsNode, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hp htInst_lt_pow64)]
  have hw2 : unpackWord (wireFtsNode pos.val s.val j.val who.val pidx.val lt rt).2 2 = nodeLo0 lt :=
    query_word 1 (by decide) _ (by decide)
  have hw3 : unpackWord (wireFtsNode pos.val s.val j.val who.val pidx.val lt rt).2 3 = nodeLo1 lt :=
    query_word 1 (by decide) _ (by decide)
  have hw4 : unpackWord (wireFtsNode pos.val s.val j.val who.val pidx.val lt rt).2 4 = nodeLo0 rt :=
    query_word 1 (by decide) _ (by decide)
  have hw5 : unpackWord (wireFtsNode pos.val s.val j.val who.val pidx.val lt rt).2 5 = nodeLo1 rt :=
    query_word 1 (by decide) _ (by decide)
  change frameCand (wireFtsNode pos.val s.val j.val who.val pidx.val lt rt) = _
  simp only [frameCand, hw0, hw1, htag, show TAG_FTS_NODE ≠ TAG_FTS_GUARD by decide, ↓reduceIte]
  rw [frameCandFtsNode, hsEq, hjEq, hwEq, hiEq, hlbEq, hrbEq]
  simp only [frameCandFtsNodeAux, hw2, hw3, hw4, hw5, decide_nodeHiBit_eq_one, wordsToNode_parts,
    hp, hs, hw, hj, hi, ↓reduceDIte, Fin.eta]

private theorem frame_siteQuery_ftsUpper (pos : Fin HT_INST) (k : Fin U_TOP)
    (pidx : Fin (2 ^ (U_TOP - 1 - k.val))) (lt rt : Node) :
    frame (siteQuery (.ftsUpper pos k pidx) [lt, rt]) = some (.ftsUpper pos k pidx, [lt, rt]) := by
  apply frame_eq_some_of_cand _ rfl
  have hp := pos.isLt; have hk := k.isLt; have hi := pidx.isLt
  have hi16 : pidx.val < 2 ^ 4 :=
    lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by unfold U_TOP at *; omega))
  have hu := unpack_ftsNode_w0 (t := TAG_FTS_NODE) (s := S_UPPER) (j := k.val) (who := 0)
    (pidx := pidx.val) (lhb := nodeHiBit lt) (rhb := nodeHiBit rt)
    (by decide) (by decide) (lt_trans hk (by decide)) (by decide) hi16
    (nodeHiBit_lt_two lt) (nodeHiBit_lt_two rt)
  rcases hu with ⟨hlt64, htag, hsEq, hjEq, hwEq, hiEq, hlbEq, hrbEq⟩
  have hw0 : (unpackWord (wireFtsNode pos.val S_UPPER k.val 0 pidx.val lt rt).2 0).toNat =
      TAG_FTS_NODE + S_UPPER * 2 ^ 8 + k.val * 2 ^ 13 + 0 * 2 ^ 24 +
      pidx.val * 2 ^ 36 + nodeHiBit lt * 2 ^ 40 + nodeHiBit rt * 2 ^ 41 := by
    rw [wireFtsNode, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hw1 : (unpackWord (wireFtsNode pos.val S_UPPER k.val 0 pidx.val lt rt).2 1).toNat = pos.val := by
    rw [wireFtsNode, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hp htInst_lt_pow64)]
  have hw2 : unpackWord (wireFtsNode pos.val S_UPPER k.val 0 pidx.val lt rt).2 2 = nodeLo0 lt :=
    query_word 1 (by decide) _ (by decide)
  have hw3 : unpackWord (wireFtsNode pos.val S_UPPER k.val 0 pidx.val lt rt).2 3 = nodeLo1 lt :=
    query_word 1 (by decide) _ (by decide)
  have hw4 : unpackWord (wireFtsNode pos.val S_UPPER k.val 0 pidx.val lt rt).2 4 = nodeLo0 rt :=
    query_word 1 (by decide) _ (by decide)
  have hw5 : unpackWord (wireFtsNode pos.val S_UPPER k.val 0 pidx.val lt rt).2 5 = nodeLo1 rt :=
    query_word 1 (by decide) _ (by decide)
  change frameCand (wireFtsNode pos.val S_UPPER k.val 0 pidx.val lt rt) = _
  simp only [frameCand, hw0, hw1, htag, show TAG_FTS_NODE ≠ TAG_FTS_GUARD by decide, ↓reduceIte]
  rw [frameCandFtsNode, hsEq, hjEq, hwEq, hiEq, hlbEq, hrbEq]
  simp only [frameCandFtsNodeAux, hw2, hw3, hw4, hw5, decide_nodeHiBit_eq_one, wordsToNode_parts,
    hp, show ¬ S_UPPER < R_MID by decide, show S_UPPER ≠ S_TERM by decide,
    ↓reduceDIte, ↓reduceIte, hk, hi, Fin.eta]

private theorem frame_siteQuery_htF (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (ci : Fin (htL l.val))
    (st : Fin (htMaxStep l.val ci.val)) (x : Node) :
    frame (siteQuery (.htF l tree leaf ci st) [x]) = some (.htF l tree leaf ci st, [x]) := by
  apply frame_eq_some_of_cand _ rfl
  have hl := l.isLt; have ht := tree.isLt; have hlf := leaf.isLt; have hci := ci.isLt; have hst := st.isLt
  have hlf4096 : leaf.val < 2 ^ 12 := lt_of_lt_of_le hlf (by fin_cases l <;> decide)
  have hci256 : ci.val < 2 ^ 8 := lt_of_lt_of_le hci (by fin_cases l <;> decide)
  have hst256 : st.val < 2 ^ 8 := by
    have : htMaxStep l.val ci.val ≤ 66 := by
      unfold htMaxStep htBase; fin_cases l <;> (simp [htWLo]; split_ifs <;> omega)
    omega
  have ht64 : tree.val < 2 ^ 64 := lt_of_lt_of_le ht (by fin_cases l <;> decide)
  have hu := unpack_wotsCh_w0 (t := TAG_WOTS_CH) (l := l.val) (leaf := leaf.val) (ci := ci.val)
    (st := st.val) (hb := nodeHiBit x)
    (by decide) (lt_trans hl (by decide)) hlf4096 hci256 hst256 (nodeHiBit_lt_two x)
  rcases hu with ⟨hlt64, htag, hlEq, hlfEq, hciEq, hstEq, hhbEq⟩
  have hw0 : (unpackWord (wireWotsChain l.val tree.val leaf.val ci.val st.val x).2 0).toNat =
      TAG_WOTS_CH + l.val * 2 ^ 8 + leaf.val * 2 ^ 12 + ci.val * 2 ^ 24 +
      st.val * 2 ^ 32 + nodeHiBit x * 2 ^ 40 := by
    rw [wireWotsChain, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hw1 : (unpackWord (wireWotsChain l.val tree.val leaf.val ci.val st.val x).2 1).toNat = tree.val := by
    rw [wireWotsChain, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht64]
  have hw2 : unpackWord (wireWotsChain l.val tree.val leaf.val ci.val st.val x).2 2 = nodeLo0 x :=
    query_word 1 (by decide) _ (by decide)
  have hw3 : unpackWord (wireWotsChain l.val tree.val leaf.val ci.val st.val x).2 3 = nodeLo1 x :=
    query_word 1 (by decide) _ (by decide)
  change frameCand (wireWotsChain l.val tree.val leaf.val ci.val st.val x) = _
  simp only [frameCand, hw0, hw1, htag, show TAG_WOTS_CH ≠ TAG_FTS_GUARD by decide,
    show TAG_WOTS_CH ≠ TAG_FTS_NODE by decide, show TAG_WOTS_CH ≠ TAG_FTS_LEAF by decide, ↓reduceIte]
  rw [frameCandWotsCh, hlEq, hlfEq, hciEq, hstEq, hhbEq]
  simp only [frameCandWotsChAux, hw2, hw3, decide_nodeHiBit_eq_one, wordsToNode_parts,
    hl, ht, hlf, hci, hst, ↓reduceDIte, Fin.eta]

private theorem frame_siteQuery_htLeaf (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (leaf : Fin (2 ^ htHeight l.val)) (xs : List Node) (hlen : xs.length = arity (.htLeaf l tree leaf))
    (hpad : ¬ leaf.val < htN l.val → nodeHi (xs.getD 0 0) = false ∧ nodeHi (xs.getD 1 0) = false) :
    frame (siteQuery (.htLeaf l tree leaf) xs) = some (.htLeaf l tree leaf, xs) := by
  apply frame_eq_some_of_cand _ rfl
  have hl := l.isLt; have ht := tree.isLt; have hlf := leaf.isLt
  have hlf4096 : leaf.val < 2 ^ 12 := lt_of_lt_of_le hlf (by fin_cases l <;> decide)
  have ht64 : tree.val < 2 ^ 64 := lt_of_lt_of_le ht (by fin_cases l <;> decide)
  by_cases hpres : leaf.val < htN l.val
  · have hxsLen : xs.length = htL l.val := by simpa [arity, parents, hpres] using hlen
    have hmaskLt : nodesHiMask xs < 2 ^ 23 :=
      lt_of_lt_of_le (nodesHiMask_lt xs)
        (Nat.pow_le_pow_right (by decide) (by rw [hxsLen]; fin_cases l <;> decide))
    have hu := unpack_wotsPk_w0 (t := TAG_WOTS_PK) (l := l.val) (leaf := leaf.val)
      (mask := nodesHiMask xs) (by decide) (lt_trans hl (by decide)) hlf4096 hmaskLt
    rcases hu with ⟨hlt64, htag, hlEq, hlfEq, hmEq⟩
    have hw0 : (unpackWord (wireWotsPk l.val tree.val leaf.val xs).2 0).toNat =
        TAG_WOTS_PK + l.val * 2 ^ 8 + leaf.val * 2 ^ 12 + nodesHiMask xs * 2 ^ 24 := by
      rw [wireWotsPk, query_word 6 (by decide) _ (by decide)]
      simp only [↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    have hw1 : (unpackWord (wireWotsPk l.val tree.val leaf.val xs).2 1).toNat = tree.val := by
      rw [wireWotsPk, query_word 6 (by decide) _ (by decide)]
      simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht64]
    have heps : (List.finRange (htL l.val)).map (fun ci =>
        wordsToNode (unpackWord (wireWotsPk l.val tree.val leaf.val xs).2 (2 + 2 * ci.val))
          (unpackWord (wireWotsPk l.val tree.val leaf.val xs).2 (3 + 2 * ci.val))
          ((nodesHiMask xs).testBit ci.val)) = xs := by
      apply List.ext_getElem (by simp [hxsLen])
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have hi23 : i < 23 := lt_of_lt_of_le (by rwa [hxsLen] at h2) (by fin_cases l <;> decide)
      have hlo0 : unpackWord (wireWotsPk l.val tree.val leaf.val xs).2 (2 + 2 * i) = nodeLo0 (xs.getD i 0) := by
        rw [wireWotsPk, query_word 6 (by decide) _ (by omega)]
        have hne0 : 2 + 2 * i ≠ 0 := by omega
        have hne1 : 2 + 2 * i ≠ 1 := by omega
        have hdiv : (2 + 2 * i - 2) / 2 = i := by omega
        have hmod : (2 + 2 * i - 2) % 2 = 0 := by omega
        simp only [hne0, hne1, ↓reduceIte, hdiv, h2, hmod]
      have hlo1 : unpackWord (wireWotsPk l.val tree.val leaf.val xs).2 (3 + 2 * i) = nodeLo1 (xs.getD i 0) := by
        rw [wireWotsPk, query_word 6 (by decide) _ (by omega)]
        have hne0 : 3 + 2 * i ≠ 0 := by omega
        have hne1 : 3 + 2 * i ≠ 1 := by omega
        have hdiv : (3 + 2 * i - 2) / 2 = i := by omega
        have hmod : (3 + 2 * i - 2) % 2 = 1 := by omega
        simp only [hne0, hne1, ↓reduceIte, hdiv, h2, hmod, show (1 : Nat) ≠ 0 by decide]
      have hbit := nodesHiMask_testBit xs i h2
      rw [hlo0, hlo1, hbit, wordsToNode_parts]
      simp [List.getD_eq_getElem?_getD, h2]
    have hsq : siteQuery (.htLeaf l tree leaf) xs = wireWotsPk l.val tree.val leaf.val xs := by
      simp [siteQuery, hpres]
    rw [hsq]
    simp only [frameCand, hw0, hw1, htag, show TAG_WOTS_PK ≠ TAG_FTS_GUARD by decide,
      show TAG_WOTS_PK ≠ TAG_FTS_NODE by decide, show TAG_WOTS_PK ≠ TAG_FTS_LEAF by decide,
      show TAG_WOTS_PK ≠ TAG_WOTS_CH by decide, ↓reduceIte]
    rw [frameCandWotsPk, hlEq, hlfEq, hmEq]
    simp only [frameCandWotsPkAux, hl, ht, hlf, hpres, ↓reduceDIte, ↓reduceIte, Fin.eta]
    rw [heps]
  · obtain ⟨hl3, htr0⟩ := extPad_layer_eq_three hpres
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp [arity, parents, hpres] at hlen
    obtain ⟨hh0, hh1⟩ := hpad hpres
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hh0 hh1
    have hu := unpack_wotsPk_w0 (t := TAG_WOTS_PK) (l := 3) (leaf := leaf.val) (mask := 0)
      (by decide) (by decide) hlf4096 (by decide)
    rcases hu with ⟨hlt64, htag, hlEq3, hlfEq, hmEq⟩
    simp only [Nat.zero_mul, Nat.add_zero] at hlt64 htag hlEq3 hlfEq hmEq
    have hlEq : (TAG_WOTS_PK + 3 * 2 ^ 8 + leaf.val * 2 ^ 12) / 2 ^ 8 % 16 = l.val :=
      hlEq3.trans hl3.symm
    have hw0 : (unpackWord (wirePadLeaf leaf.val (nodeLo x0) (nodeLo x1)).2 0).toNat =
        TAG_WOTS_PK + 3 * 2 ^ 8 + leaf.val * 2 ^ 12 := by
      rw [wirePadLeaf, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    have hw1 : (unpackWord (wirePadLeaf leaf.val (nodeLo x0) (nodeLo x1)).2 1).toNat = 0 := by
      rw [wirePadLeaf, query_word 1 (by decide) _ (by decide)]; rfl
    have hw2 : unpackWord (wirePadLeaf leaf.val (nodeLo x0) (nodeLo x1)).2 2 = bv128Word (nodeLo x0) 0 :=
      query_word 1 (by decide) _ (by decide)
    have hw3 : unpackWord (wirePadLeaf leaf.val (nodeLo x0) (nodeLo x1)).2 3 = bv128Word (nodeLo x0) 1 :=
      query_word 1 (by decide) _ (by decide)
    have hw4 : unpackWord (wirePadLeaf leaf.val (nodeLo x0) (nodeLo x1)).2 4 = bv128Word (nodeLo x1) 0 :=
      query_word 1 (by decide) _ (by decide)
    have hw5 : unpackWord (wirePadLeaf leaf.val (nodeLo x0) (nodeLo x1)).2 5 = bv128Word (nodeLo x1) 1 :=
      query_word 1 (by decide) _ (by decide)
    have hsq : siteQuery (.htLeaf l tree leaf) [x0, x1] =
        wirePadLeaf leaf.val (nodeLo x0) (nodeLo x1) := by
      simp [siteQuery, hpres]
    rw [hsq]
    simp only [frameCand, hw0, hw1, htag, show TAG_WOTS_PK ≠ TAG_FTS_GUARD by decide,
      show TAG_WOTS_PK ≠ TAG_FTS_NODE by decide, show TAG_WOTS_PK ≠ TAG_FTS_LEAF by decide,
      show TAG_WOTS_PK ≠ TAG_WOTS_CH by decide, ↓reduceIte]
    rw [frameCandWotsPk, hlEq, hlfEq, hmEq]
    have htrEq : (⟨0, by rw [← htr0]; exact ht⟩ : Fin (2 ^ htTreeBits l.val)) = tree := Fin.ext htr0.symm
    simp only [frameCandWotsPkAux, hw2, hw3, hw4, hw5, wordsToBv128_bv128Word,
      seedNode_nodeLo_of_hi_false hh0, seedNode_nodeLo_of_hi_false hh1,
      hl, show 0 < 2 ^ htTreeBits l.val by rw [← htr0]; exact ht, hlf, hpres,
      ↓reduceDIte, ↓reduceIte, Fin.eta, htrEq]

private theorem frame_siteQuery_htH (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
    (h : Fin (htHeight l.val)) (idx : Fin (2 ^ (htHeight l.val - 1 - h.val))) (lt rt : Node) :
    frame (siteQuery (.htH l tree h idx) [lt, rt]) = some (.htH l tree h idx, [lt, rt]) := by
  apply frame_eq_some_of_cand _ rfl
  have hl := l.isLt; have ht := tree.isLt; have hh := h.isLt; have hi := idx.isLt
  have hh16 : h.val < 2 ^ 4 := lt_of_lt_of_le hh (by fin_cases l <;> decide)
  have hi24 : idx.val < 2 ^ 24 :=
    lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by fin_cases l <;> (simp [htHeight]; omega)))
  have ht64 : tree.val < 2 ^ 64 := lt_of_lt_of_le ht (by fin_cases l <;> decide)
  have hu := unpack_htNode_w0 (t := TAG_HT_NODE) (l := l.val) (h := h.val) (idx := idx.val)
    (lhb := nodeHiBit lt) (rhb := nodeHiBit rt)
    (by decide) (lt_trans hl (by decide)) hh16 hi24 (nodeHiBit_lt_two lt) (nodeHiBit_lt_two rt)
  rcases hu with ⟨hlt64, htag, hlEq, hhEq, hiEq, hlbEq, hrbEq⟩
  have hw0 : (unpackWord (wireHtNode l.val tree.val h.val idx.val lt rt).2 0).toNat =
      TAG_HT_NODE + l.val * 2 ^ 8 + h.val * 2 ^ 12 + idx.val * 2 ^ 16 +
      nodeHiBit lt * 2 ^ 40 + nodeHiBit rt * 2 ^ 41 := by
    rw [wireHtNode, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hw1 : (unpackWord (wireHtNode l.val tree.val h.val idx.val lt rt).2 1).toNat = tree.val := by
    rw [wireHtNode, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht64]
  have hw2 : unpackWord (wireHtNode l.val tree.val h.val idx.val lt rt).2 2 = nodeLo0 lt :=
    query_word 1 (by decide) _ (by decide)
  have hw3 : unpackWord (wireHtNode l.val tree.val h.val idx.val lt rt).2 3 = nodeLo1 lt :=
    query_word 1 (by decide) _ (by decide)
  have hw4 : unpackWord (wireHtNode l.val tree.val h.val idx.val lt rt).2 4 = nodeLo0 rt :=
    query_word 1 (by decide) _ (by decide)
  have hw5 : unpackWord (wireHtNode l.val tree.val h.val idx.val lt rt).2 5 = nodeLo1 rt :=
    query_word 1 (by decide) _ (by decide)
  change frameCand (wireHtNode l.val tree.val h.val idx.val lt rt) = _
  simp only [frameCand, hw0, hw1, htag, show TAG_HT_NODE ≠ TAG_FTS_GUARD by decide,
    show TAG_HT_NODE ≠ TAG_FTS_NODE by decide, show TAG_HT_NODE ≠ TAG_FTS_LEAF by decide,
    show TAG_HT_NODE ≠ TAG_WOTS_CH by decide, show TAG_HT_NODE ≠ TAG_WOTS_PK by decide, ↓reduceIte]
  rw [frameCandHtNode, hlEq, hhEq, hiEq, hlbEq, hrbEq]
  simp only [frameCandHtNodeAux, hw2, hw3, hw4, hw5, decide_nodeHiBit_eq_one, wordsToNode_parts,
    hl, ht, hh, hi, ↓reduceDIte, Fin.eta]

/-- Soundness & completeness of `frame` on every canonical `siteQuery` (with `nodeHi = false` on `EXT-PAD` seeds). -/
theorem frame_siteQuery (s : Site) (xs : List Node) (hlen : xs.length = arity s)
    (hpad : ∀ l tree leaf, s = .htLeaf l tree leaf → ¬ leaf.val < htN l.val →
      nodeHi (xs.getD 0 0) = false ∧ nodeHi (xs.getD 1 0) = false) :
    frame (siteQuery s xs) = some (s, xs) := by
  cases s with
  | ftsTermLeafGuard pos who leaf st =>
    rcases xs with _ | ⟨x, _ | _⟩ <;> simp [arity, parents] at hlen
    exact frame_siteQuery_ftsTermLeafGuard pos who leaf st x
  | ftsTermLeaf pos who leaf =>
    rcases xs with _ | ⟨x, _ | _⟩ <;> simp [arity, parents] at hlen
    exact frame_siteQuery_ftsTermLeaf pos who leaf x
  | ftsTermEdgeGuard pos who j idx st =>
    rcases xs with _ | ⟨x, _ | _⟩ <;> simp [arity, parents] at hlen
    exact frame_siteQuery_ftsTermEdgeGuard pos who j idx st x
  | ftsTermNode pos who j pidx =>
    rcases xs with _ | ⟨lt, _ | ⟨rt, _ | _⟩⟩ <;> simp [arity, parents] at hlen
    exact frame_siteQuery_ftsTermNode pos who j pidx lt rt
  | ftsMidEdgeGuard pos s who j idx st =>
    rcases xs with _ | ⟨x, _ | _⟩ <;> simp [arity, parents] at hlen
    exact frame_siteQuery_ftsMidEdgeGuard pos s who j idx st x
  | ftsMidNode pos s who j pidx =>
    rcases xs with _ | ⟨lt, _ | ⟨rt, _ | _⟩⟩ <;> simp [arity, parents] at hlen
    exact frame_siteQuery_ftsMidNode pos s who j pidx lt rt
  | ftsUpper pos k pidx =>
    rcases xs with _ | ⟨lt, _ | ⟨rt, _ | _⟩⟩ <;> simp [arity, parents] at hlen
    exact frame_siteQuery_ftsUpper pos k pidx lt rt
  | htF l tree leaf ci st =>
    rcases xs with _ | ⟨x, _ | _⟩ <;> simp [arity, parents] at hlen
    exact frame_siteQuery_htF l tree leaf ci st x
  | htLeaf l tree leaf =>
    exact frame_siteQuery_htLeaf l tree leaf xs hlen (hpad l tree leaf rfl)
  | htH l tree h idx =>
    rcases xs with _ | ⟨lt, _ | ⟨rt, _ | _⟩⟩ <;> simp [arity, parents] at hlen
    exact frame_siteQuery_htH l tree h idx lt rt

theorem prfFrame_prfQuery (a : PrfAddr) (sk : BitVec 128) :
    prfFrame (prfQuery a sk) = some (a, sk) := by
  cases a with
  | fts pos who pair =>
    have hp := pos.isLt; have hw := who.isLt; have hpr := pair.isLt
    have hu := unpack_ftsPrf_w0 (t := TAG_FTS_PRF) (who := who.val) (pair := pair.val)
      (by decide) (lt_trans hw (by decide)) (lt_trans hpr (by decide))
    rcases hu with ⟨hlt64, htag, hwEq, hprEq⟩
    have hw0 : (unpackWord (wireFtsPrf pos.val who.val pair.val sk).2 0).toNat =
        TAG_FTS_PRF + who.val * 2 ^ 8 + pair.val * 2 ^ 20 := by
      rw [wireFtsPrf, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    have hw1 : (unpackWord (wireFtsPrf pos.val who.val pair.val sk).2 1).toNat = pos.val := by
      rw [wireFtsPrf, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hp htInst_lt_pow64)]
    have hw2 : unpackWord (wireFtsPrf pos.val who.val pair.val sk).2 2 = bv128Word sk 0 :=
      query_word 1 (by decide) _ (by decide)
    have hw3 : unpackWord (wireFtsPrf pos.val who.val pair.val sk).2 3 = bv128Word sk 1 :=
      query_word 1 (by decide) _ (by decide)
    apply prfFrame_eq_some_of_cand _ (by simp only [prfQuery, hw2, hw3, wordsToBv128_bv128Word]) rfl
    change prfFrameCand (wireFtsPrf pos.val who.val pair.val sk) = _
    simp only [prfFrameCand, hw0, hw1, htag, ↓reduceIte]
    rw [hwEq, hprEq]
    simp only [prfFrameCandFtsAux, hp, hw, hpr, ↓reduceDIte, Fin.eta]
  | ht l tree leaf pair =>
    have hl := l.isLt; have ht := tree.isLt; have hlf := leaf.isLt; have hpr := pair.isLt
    have hlf4096 : leaf.val < 2 ^ 12 := lt_of_lt_of_le hlf (by fin_cases l <;> decide)
    have hpr23 : pair.val < 2 ^ 23 := lt_of_lt_of_le hpr (by fin_cases l <;> decide)
    have ht64 : tree.val < 2 ^ 64 := lt_of_lt_of_le ht (by fin_cases l <;> decide)
    have hu := unpack_wotsPk_w0 (t := TAG_WOTS_PRF) (l := l.val) (leaf := leaf.val) (mask := pair.val)
      (by decide) (lt_trans hl (by decide)) hlf4096 hpr23
    rcases hu with ⟨hlt64, htag, hlEq, hlfEq, hprEq⟩
    have hw0 : (unpackWord (wireWotsPrf l.val tree.val leaf.val pair.val sk).2 0).toNat =
        TAG_WOTS_PRF + l.val * 2 ^ 8 + leaf.val * 2 ^ 12 + pair.val * 2 ^ 24 := by
      rw [wireWotsPrf, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    have hw1 : (unpackWord (wireWotsPrf l.val tree.val leaf.val pair.val sk).2 1).toNat = tree.val := by
      rw [wireWotsPrf, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht64]
    have hw2 : unpackWord (wireWotsPrf l.val tree.val leaf.val pair.val sk).2 2 = bv128Word sk 0 :=
      query_word 1 (by decide) _ (by decide)
    have hw3 : unpackWord (wireWotsPrf l.val tree.val leaf.val pair.val sk).2 3 = bv128Word sk 1 :=
      query_word 1 (by decide) _ (by decide)
    apply prfFrame_eq_some_of_cand _ (by simp only [prfQuery, hw2, hw3, wordsToBv128_bv128Word]) rfl
    change prfFrameCand (wireWotsPrf l.val tree.val leaf.val pair.val sk) = _
    simp only [prfFrameCand, hw0, hw1, htag, show TAG_WOTS_PRF ≠ TAG_FTS_PRF by decide, ↓reduceIte]
    rw [hlEq, hlfEq, hprEq]
    simp only [prfFrameCandHtAux, hl, ht, hlf, hpr, ↓reduceDIte, Fin.eta]

theorem wotsFrame_wireHWots (w : WotsLeaf) (ctr : Nat) (hctr : ctr < 2 ^ 24) (lt rt : Node) :
    wotsFrame (wireHWots w.l.val w.tree.val w.leaf.val ctr lt rt) = some (w, ctr, lt, rt) := by
  rcases w with ⟨l, tree, leaf⟩
  have hl := l.isLt; have ht := tree.isLt; have hlf := leaf.isLt
  have hlf4096 : leaf.val < 2 ^ 12 := lt_of_lt_of_le hlf (by fin_cases l <;> decide)
  have ht64 : tree.val < 2 ^ 64 := lt_of_lt_of_le ht (by fin_cases l <;> decide)
  have hu := unpack_hWots_w0 (t := TAG_H_WOTS) (l := l.val) (leaf := leaf.val) (ctr := ctr)
    (lhb := nodeHiBit lt) (rhb := nodeHiBit rt)
    (by decide) (lt_trans hl (by decide)) hlf4096 hctr (nodeHiBit_lt_two lt) (nodeHiBit_lt_two rt)
  rcases hu with ⟨hlt64, htag, hlEq, hlfEq, hcEq, hlbEq, hrbEq⟩
  have hw0 : (unpackWord (wireHWots l.val tree.val leaf.val ctr lt rt).2 0).toNat =
      TAG_H_WOTS + l.val * 2 ^ 8 + leaf.val * 2 ^ 12 + ctr * 2 ^ 24 +
      nodeHiBit lt * 2 ^ 48 + nodeHiBit rt * 2 ^ 49 := by
    rw [wireHWots, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have hw1 : (unpackWord (wireHWots l.val tree.val leaf.val ctr lt rt).2 1).toNat = tree.val := by
    rw [wireHWots, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht64]
  have hw2 : unpackWord (wireHWots l.val tree.val leaf.val ctr lt rt).2 2 = nodeLo0 lt :=
    query_word 1 (by decide) _ (by decide)
  have hw3 : unpackWord (wireHWots l.val tree.val leaf.val ctr lt rt).2 3 = nodeLo1 lt :=
    query_word 1 (by decide) _ (by decide)
  have hw4 : unpackWord (wireHWots l.val tree.val leaf.val ctr lt rt).2 4 = nodeLo0 rt :=
    query_word 1 (by decide) _ (by decide)
  have hw5 : unpackWord (wireHWots l.val tree.val leaf.val ctr lt rt).2 5 = nodeLo1 rt :=
    query_word 1 (by decide) _ (by decide)
  unfold wotsFrame
  simp only [hw0, hw1, htag, ↓reduceIte]
  rw [hlEq, hlfEq, hcEq, hlbEq, hrbEq]
  simp only [wotsFrameAux, hw2, hw3, hw4, hw5, decide_nodeHiBit_eq_one, wordsToNode_parts,
    hl, ht, hlf, ↓reduceDIte, Fin.eta]
  rw [if_pos trivial]

theorem hMsgFrame_wireHMsg (r : RVal) (msg : Message) :
    hMsgFrame (wireHMsg r msg) = some (r, msg) := by
  have hr := r.isLt
  have hw0 : (unpackWord (wireHMsg r msg).2 0).toNat = TAG_H_MSG := by
    rw [wireHMsg, query_word 1 (by decide) _ (by decide)]
    change (BitVec.ofNat 64 TAG_H_MSG).toNat = TAG_H_MSG
    decide
  have hw1 : (unpackWord (wireHMsg r msg).2 1).toNat = r.toNat % 2 ^ 64 := by
    rw [wireHMsg, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_mod]
  have hw2 : (unpackWord (wireHMsg r msg).2 2).toNat = r.toNat / 2 ^ 64 := by
    rw [wireHMsg, query_word 1 (by decide) _ (by decide)]; change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  have hw3 : unpackWord (wireHMsg r msg).2 3 = msgWord msg 0 := query_word 1 (by decide) _ (by decide)
  have hw4 : unpackWord (wireHMsg r msg).2 4 = msgWord msg 1 := query_word 1 (by decide) _ (by decide)
  have hw5 : unpackWord (wireHMsg r msg).2 5 = msgWord msg 2 := query_word 1 (by decide) _ (by decide)
  have hw6 : unpackWord (wireHMsg r msg).2 6 = msgWord msg 3 := query_word 1 (by decide) _ (by decide)
  have hrEq : BitVec.ofNat 97 (r.toNat % 2 ^ 64 + r.toNat / 2 ^ 64 * 2 ^ 64) = r := by
    apply BitVec.eq_of_toNat_eq
    rw [Nat.mul_comm, Nat.mod_add_div, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
  unfold hMsgFrame
  dsimp only
  rw [hw0, if_pos rfl, hw1, hw2, if_pos (show r.toNat / 2 ^ 64 < 2 ^ 33 by omega),
    hw3, hw4, hw5, hw6, wordsToMsg_msgWord, hrEq, if_pos rfl]

theorem prfMsgFrame_wirePrfMsg (sk : BitVec 128) (msg : Message) :
    prfMsgFrame (wirePrfMsg sk msg) = some (sk, msg) := by
  have hw0 : (unpackWord (wirePrfMsg sk msg).2 0).toNat = TAG_PRF_MSG := by
    rw [wirePrfMsg, query_word 1 (by decide) _ (by decide)]
    change (BitVec.ofNat 64 TAG_PRF_MSG).toNat = TAG_PRF_MSG
    decide
  have hw1 : unpackWord (wirePrfMsg sk msg).2 1 = bv128Word sk 0 := query_word 1 (by decide) _ (by decide)
  have hw2 : unpackWord (wirePrfMsg sk msg).2 2 = bv128Word sk 1 := query_word 1 (by decide) _ (by decide)
  have hw3 : unpackWord (wirePrfMsg sk msg).2 3 = msgWord msg 0 := query_word 1 (by decide) _ (by decide)
  have hw4 : unpackWord (wirePrfMsg sk msg).2 4 = msgWord msg 1 := query_word 1 (by decide) _ (by decide)
  have hw5 : unpackWord (wirePrfMsg sk msg).2 5 = msgWord msg 2 := query_word 1 (by decide) _ (by decide)
  have hw6 : unpackWord (wirePrfMsg sk msg).2 6 = msgWord msg 3 := query_word 1 (by decide) _ (by decide)
  unfold prfMsgFrame
  dsimp only
  rw [hw0, if_pos rfl, hw1, hw2, hw3, hw4, hw5, hw6, wordsToBv128_bv128Word, wordsToMsg_msgWord, if_pos rfl]

/-! ### 6. Planted Assignment, Circuit Overlay, & Honest Agreement -/

/-- Planted circuit values: 128-bit step-0 PRF seeds and full 256-bit answers of every site. -/
structure CircuitVals where
  sv : Seed → BitVec 128
  av : Site → BitVec 256

/-- Reduced 129-bit node value carried on circuit wire `lbl`. -/
def labelNode (v : CircuitVals) : Label → Node
  | .inl sd => seedNode (v.sv sd)
  | .inr s  => siteRed s (v.av s)

/-- The canonical `HASH` query of circuit site `s` under planted assignment `v`. -/
def canonicalQuery (v : CircuitVals) (s : Site) : Query :=
  siteQuery s ((parents s).map (labelNode v))

theorem frame_canonicalQuery (v : CircuitVals) (s : Site) :
    frame (canonicalQuery v s) = some (s, (parents s).map (labelNode v)) := by
  apply frame_siteQuery s ((parents s).map (labelNode v)) (by simp [arity])
  intro l tree leaf hs hpad
  subst hs
  simp only [parents, hpad, ↓reduceIte, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ, labelNode, nodeHi_seedNode, and_self]

/-- The 256-bit PRF answer pairing two 128-bit seeds `(lo, hi)`. -/
def packPrfPair (lo hi : BitVec 128) : BitVec 256 := hi ++ lo

theorem packPrfPair_lo (lo hi : BitVec 128) : (packPrfPair lo hi).extractLsb' 0 128 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [packPrfPair, BitVec.getLsbD_extractLsb', hi', decide_true, Nat.zero_add, Bool.true_and]
  rw [BitVec.getLsbD_append, if_pos hi']

theorem packPrfPair_hi (lo hi : BitVec 128) : (packPrfPair lo hi).extractLsb' 128 128 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [packPrfPair, BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append, if_neg (by omega : ¬ (128 + i < 128)), Nat.add_sub_cancel_left]

/-- Planted PRF answer for `PrfAddr`, preserving `(base q)[128..255]` on odd-`htL` trailing pairs
    (`htL 0 = 21`, `htL 3 = 23`) so `circuitOverlay` stays uniform on unused upper halves. -/
def prfVal (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) : PrfAddr → BitVec 256
  | .fts pos who pair =>
      packPrfPair (v.sv (.fts pos who ⟨2 * pair.val, by have := pair.isLt; omega⟩))
                  (v.sv (.fts pos who ⟨2 * pair.val + 1, by have := pair.isLt; omega⟩))
  | a@(.ht l tree leaf pair) =>
      let i0 := 2 * pair.val
      let i1 := i0 + 1
      let lo := if h0 : i0 < htL l.val then v.sv (.ht l tree leaf ⟨i0, h0⟩)
                else (base (prfQuery a skSeed)).extractLsb' 0 128
      let hi := if h1 : i1 < htL l.val then v.sv (.ht l tree leaf ⟨i1, h1⟩)
                else (base (prfQuery a skSeed)).extractLsb' 128 128
      packPrfPair lo hi

/-- Planted circuit overlay onto any base hash `base : Hash`. -/
def circuitOverlay (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) (q : Query) : BitVec 256 :=
  match prfFrame q with
  | some (a, sk) => if sk = skSeed then prfVal base skSeed v a else base q
  | none =>
    match frame q with
    | some (s, xs) => if xs = (parents s).map (labelNode v) then v.av s else base q
    | none => base q

/-- Agreement of a concrete oracle `h : Hash` with planted circuit values `(skSeed, v)`.
    Splits `prfHtLo` / `prfHtHi` so odd-`htL` trailing upper halves remain unconstrained. -/
structure AgreesOnCircuit (h : Hash) (skSeed : BitVec 128) (v : CircuitVals) : Prop where
  prfFts : ∀ (pos : Fin HT_INST) (who : Fin W_FULL) (pair : Fin 2),
      h (prfQuery (.fts pos who pair) skSeed) =
        packPrfPair (v.sv (.fts pos who ⟨2 * pair.val, by have := pair.isLt; omega⟩))
                    (v.sv (.fts pos who ⟨2 * pair.val + 1, by have := pair.isLt; omega⟩))
  prfHtLo : ∀ (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
      (leaf : Fin (2 ^ htHeight l.val)) (pair : Fin ((htL l.val + 1) / 2))
      (h0 : 2 * pair.val < htL l.val),
      (h (prfQuery (.ht l tree leaf pair) skSeed)).extractLsb' 0 128 =
        v.sv (.ht l tree leaf ⟨2 * pair.val, h0⟩)
  prfHtHi : ∀ (l : Fin D_LAYERS) (tree : Fin (2 ^ htTreeBits l.val))
      (leaf : Fin (2 ^ htHeight l.val)) (pair : Fin ((htL l.val + 1) / 2))
      (h1 : 2 * pair.val + 1 < htL l.val),
      (h (prfQuery (.ht l tree leaf pair) skSeed)).extractLsb' 128 128 =
        v.sv (.ht l tree leaf ⟨2 * pair.val + 1, h1⟩)
  site : ∀ s : Site, h (canonicalQuery v s) = v.av s

theorem circuitOverlay_agrees (base : Hash) (skSeed : BitVec 128) (v : CircuitVals) :
    AgreesOnCircuit (circuitOverlay base skSeed v) skSeed v where
  prfFts pos who pair := by
    rw [circuitOverlay, prfFrame_prfQuery]
    dsimp only
    rw [if_pos rfl]
    rfl
  prfHtLo l tree leaf pair h0 := by
    rw [circuitOverlay, prfFrame_prfQuery]
    dsimp only
    rw [if_pos rfl, prfVal, dif_pos h0, packPrfPair_lo]
  prfHtHi l tree leaf pair h1 := by
    rw [circuitOverlay, prfFrame_prfQuery]
    dsimp only
    rw [if_pos rfl, prfVal, dif_pos h1, packPrfPair_hi]
  site s := by
    have hfr := frame_canonicalQuery v s
    have hprf : prfFrame (canonicalQuery v s) = none := by
      cases hp : prfFrame (canonicalQuery v s) with
      | none => rfl
      | some p => exact absurd (frame_eq_none_of_prfFrame hp) (by rw [hfr]; simp)
    rw [circuitOverlay, hprf, hfr]
    dsimp only
    rw [if_pos rfl]

/-- Target-matching predicate at site `s`: PK match at `topRootSite`, reduced-node match elsewhere. -/
def matchesSite (v : CircuitVals) (s : Site) (x : BitVec 256) : Prop :=
  if s = topRootSite then pkRootOf x = pkRootOf (v.av topRootSite)
  else siteRed s x = labelNode v (.inr s)

theorem matchesSite_of_red {v : CircuitVals} {s : Site} {x : BitVec 256}
    (hne : s ≠ topRootSite) (h : siteRed s x = labelNode v (.inr s)) : matchesSite v s x := by
  simp [matchesSite, hne, h]

theorem matchesSite_of_pk {v : CircuitVals} {x : BitVec 256}
    (h : pkRootOf x = pkRootOf (v.av topRootSite)) : matchesSite v topRootSite x := by
  simp [matchesSite, h]

/-- Merged FTS forest children `(left, right)` at `pos` (`u = 3`, `k = 1`, `pidx = 0, 1`). -/
def forestChildren (v : CircuitVals) (pos : Fin HT_INST) : Node × Node :=
  (labelNode v (.inr (.ftsUpper pos ⟨1, by decide⟩ ⟨0, by decide⟩)),
   labelNode v (.inr (.ftsUpper pos ⟨1, by decide⟩ ⟨1, by decide⟩)))

private theorem htHeight_sub_two_lt (l : Fin D_LAYERS) : htHeight l.val - 2 < htHeight l.val := by
  fin_cases l <;> decide

private theorem zero_lt_htTopPairs (l : Fin D_LAYERS) :
    0 < 2 ^ (htHeight l.val - 1 - (htHeight l.val - 2)) := by
  fin_cases l <;> decide

private theorem one_lt_htTopPairs (l : Fin D_LAYERS) :
    1 < 2 ^ (htHeight l.val - 1 - (htHeight l.val - 2)) := by
  fin_cases l <;> decide

/-- Merged child pair fed into `H_wots` at WOTS leaf `w`:
    - `l = 0`: `forestChildren v pos` where `pos = tree * 512 + leaf`;
    - `l = l' + 1`: the two top-1 children of the `(l', childTree)` HT tree! -/
def honestMsgChild (v : CircuitVals) (w : WotsLeaf) : Node × Node :=
  if hl0 : w.l.val = 0 then
    let posVal := w.tree.val * 512 + w.leaf.val
    if hp : posVal < HT_INST then
      forestChildren v ⟨posVal, hp⟩
    else (0, 0)
  else
    let lp : Fin D_LAYERS := ⟨w.l.val - 1, by have := w.l.isLt; omega⟩
    let cTreeVal := w.tree.val * 2 ^ htHeight w.l.val + w.leaf.val
    have hcTree : cTreeVal < 2 ^ htTreeBits lp.val := by
      have htb := htTreeBits_eq_add lp.val (by dsimp [lp]; have := w.l.isLt; unfold D_LAYERS at *; omega)
      have hsucc : lp.val + 1 = w.l.val := by dsimp [lp]; omega
      rw [hsucc] at htb
      rw [htb, pow_add]
      have h1 : (w.tree.val + 1) * 2 ^ htHeight w.l.val ≤ 2 ^ htTreeBits w.l.val * 2 ^ htHeight w.l.val :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt w.tree.isLt)
      have h2 := w.leaf.isLt
      dsimp [cTreeVal]
      nlinarith
    let cTree : Fin (2 ^ htTreeBits lp.val) := ⟨cTreeVal, hcTree⟩
    let hTop : Fin (htHeight lp.val) := ⟨htHeight lp.val - 2, htHeight_sub_two_lt lp⟩
    (labelNode v (.inr (.htH lp cTree hTop ⟨0, zero_lt_htTopPairs lp⟩)),
     labelNode v (.inr (.htH lp cTree hTop ⟨1, one_lt_htTopPairs lp⟩)))

end ShrincsGolfCandidate.Cubic3S.Security.Circuit
