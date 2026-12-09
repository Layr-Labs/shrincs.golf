import ShrincsGolfCandidate.M167_2832.BudgetsSign

/-!
# `M167_2832` Completeness & `CapReduce` Core Machinery (`BudgetsCapCore.lean`)

Provides all scheme-specific mixed-radix HT prefix maps, canonical per-layer failure predicates,
generic `EB` / `Pats` / `Ncap` / `ratio_count_ge_dep` counting lemmas, and unified `nL l / 32`
numeric tail bounds (`conc_tail32 ≤ 2^-299`, `cap_tail32 ≤ 2^-146`, `msg_tail32 ≤ 2^-150`).

Shared directly between `BudgetsCompleteness.lean` (`FAILURE = 2^-128`) and `CapReduce.lean`
(`2^-145` reduction from capped `signIdeal` to uncapped `signIdealPlain`).

PIS-2 skip rule (SKIP SEMANTICS = B, capped continue, `WotsSkip.SKIP_K = 6`): a layer search fails
(`htLayerFailsAt`, `WotsSkip.searchLoopSkip … = none`) iff no skip-valid hit precedes the
`SKIP_K + 1`-st skipped hit within `htMaxCtr l` counters. `SkipB.searchSkipVal_none_imp` splits
the failure into counter exhaustion of the signer decoder (`≤ 2^-htPrBits l` on the `N_SKIP`
counters) or `SKIP_K + 1` skipped hits before the first skip-valid hit (the first-good pattern `EB`,
`≤ ((N_HTX l - N_SKIP l) / N_SKIP l)^(SKIP_K + 1)`); `qq l` is the sum of the two terms.
-/

namespace ShrincsGolfCandidate.M167_2832.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

/-! ### 1. Mixed-Radix `HTPos` Prefix Bijection (`N = [960, 960, 512, 422]`) -/

/-- Number of valid layer-`l` HT prefixes at each layer. -/
def nL : Nat → Nat
  | 0 => HT_INST
  | 1 => 960 * 512 * 422
  | 2 => 512 * 422
  | _ => 422

/-- Number of `HTPos` positions under one layer-`l` prefix (`nL l * bwL l = HT_INST`). -/
def bwL : Nat → Nat
  | 0 => 1
  | 1 => 960
  | 2 => 960 * 960
  | _ => 960 * 960 * 512

/-- Block width of `(l, x)`. -/
def bw (b : Nat × Nat) : Nat := bwL b.1

theorem nL_mul_bwL {l : Nat} (hl : l < D_LAYERS) : nL l * bwL l = HT_INST := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

/-- Layer-`l` prefix index in `0 .. nL l - 1` for `p : HTPos`. -/
def posPref : Nat → HTPos → Nat
  | 0, (l0, l1, l2, l3) => l0.val + 960 * (l1.val + 960 * (l2.val + 512 * l3.val))
  | 1, (_, l1, l2, l3) => l1.val + 960 * (l2.val + 512 * l3.val)
  | 2, (_, _, l2, l3) => l2.val + 512 * l3.val
  | _, (_, _, _, l3) => l3.val

theorem posPref_lt {l : Nat} (hl : l < D_LAYERS) (p : HTPos) : posPref l p < nL l := by
  rcases p with ⟨l0, l1, l2, l3⟩
  have h0 := l0.isLt; have h1 := l1.isLt; have h2 := l2.isLt; have h3 := l3.isLt
  simp only [htN] at h0 h1 h2 h3
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp only [posPref, nL, HT_INST] <;> omega

/-- Canonical representative `HTPos` of layer-`l` prefix `x < nL l`. -/
def repPos : Nat → Nat → HTPos
  | 0, x =>
      (⟨x % 960, Nat.mod_lt _ (by decide)⟩,
       ⟨(x / 960) % 960, Nat.mod_lt _ (by decide)⟩,
       ⟨(x / (960 * 960)) % 512, Nat.mod_lt _ (by decide)⟩,
       ⟨(x / (960 * 960 * 512)) % 422, Nat.mod_lt _ (by decide)⟩)
  | 1, x =>
      (⟨0, by decide⟩,
       ⟨x % 960, Nat.mod_lt _ (by decide)⟩,
       ⟨(x / 960) % 512, Nat.mod_lt _ (by decide)⟩,
       ⟨(x / (960 * 512)) % 422, Nat.mod_lt _ (by decide)⟩)
  | 2, x =>
      (⟨0, by decide⟩, ⟨0, by decide⟩,
       ⟨x % 512, Nat.mod_lt _ (by decide)⟩,
       ⟨(x / 512) % 422, Nat.mod_lt _ (by decide)⟩)
  | _, x =>
      (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩,
       ⟨x % 422, Nat.mod_lt _ (by decide)⟩)

theorem posPref_repPos {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    posPref l (repPos l x) = x := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp only [posPref, repPos, nL, HT_INST] at hx ⊢ <;> omega

theorem posPref0_inj {p q : HTPos} (h : posPref 0 p = posPref 0 q) : p = q := by
  rcases p with ⟨a0, a1, a2, a3⟩; rcases q with ⟨b0, b1, b2, b3⟩
  have ha0 : a0.val < 960 := a0.isLt; have ha1 : a1.val < 960 := a1.isLt
  have ha2 : a2.val < 512 := a2.isLt; have ha3 : a3.val < 422 := a3.isLt
  have hb0 : b0.val < 960 := b0.isLt; have hb1 : b1.val < 960 := b1.isLt
  have hb2 : b2.val < 512 := b2.isLt; have hb3 : b3.val < 422 := b3.isLt
  simp only [posPref] at h
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
    (dsimp only; omega)

theorem htTree_htLeaf_of_posPref {l : Nat} (hl : l < D_LAYERS) {p q : HTPos}
    (h : posPref l p = posPref l q) :
    htTree l (htPosToNat p) = htTree l (htPosToNat q) ∧
    htLeaf l (htPosToNat p) = htLeaf l (htPosToNat q) := by
  rcases p with ⟨a0, a1, a2, a3⟩; rcases q with ⟨b0, b1, b2, b3⟩
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have ha3 := a3.isLt
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  simp only [htN] at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [posPref, htPosToNat, htTree, htLeaf, htBitOffset, htHeight] at h ⊢ <;>
    exact ⟨by omega, by omega⟩

theorem posPref_eq_of_htTree_htLeaf {l : Nat} (hl : l < D_LAYERS) {p q : HTPos}
    (ht : htTree l (htPosToNat p) = htTree l (htPosToNat q))
    (hf : htLeaf l (htPosToNat p) = htLeaf l (htPosToNat q)) :
    posPref l p = posPref l q := by
  rcases p with ⟨a0, a1, a2, a3⟩; rcases q with ⟨b0, b1, b2, b3⟩
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have ha3 := a3.isLt
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  simp only [htN] at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [posPref, htPosToNat, htTree, htLeaf, htBitOffset, htHeight] at ht hf ⊢ <;> omega

theorem htTree_pred_of_posPref {l : Nat} (hl : l < D_LAYERS) (hpos : 0 < l) {p q : HTPos}
    (h : posPref l p = posPref l q) :
    htTree (l - 1) (htPosToNat p) = htTree (l - 1) (htPosToNat q) := by
  rcases p with ⟨a0, a1, a2, a3⟩; rcases q with ⟨b0, b1, b2, b3⟩
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have ha3 := a3.isLt
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  simp only [htN] at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  have hcases : l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl <;>
    simp only [posPref, htPosToNat, htTree, htBitOffset, htHeight] at h ⊢ <;> omega

theorem card_posPref_le (l x : Nat) (hl : l < D_LAYERS) :
    (Finset.univ.filter fun p : HTPos => posPref l p = x).card ≤ bwL l := by
  by_cases hx : x < nL l
  · rw [← Fintype.card_subtype]
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl
    · let e : {p : HTPos // posPref 0 p = x} ≃ Unit := {
        toFun := fun _ => ()
        invFun := fun _ => ⟨repPos 0 x, posPref_repPos (by decide) hx⟩
        left_inv := fun ⟨p, hp⟩ => Subtype.ext (posPref0_inj (by rw [posPref_repPos (by decide) hx, hp]))
        right_inv := fun () => rfl }
      rw [Fintype.card_congr e]; simp [bwL]
    · let e : {p : HTPos // posPref 1 p = x} ≃ Fin 960 := {
        toFun := fun ⟨p, _⟩ => p.1
        invFun := fun a0 =>
          let r := repPos 1 x
          ⟨(a0, r.2.1, r.2.2.1, r.2.2.2), posPref_repPos (by decide) hx⟩
        left_inv := fun ⟨⟨a0, a1, a2, a3⟩, hp⟩ => by
          apply Subtype.ext
          have ha1 : a1.val < 960 := a1.isLt; have ha2 : a2.val < 512 := a2.isLt
          have ha3 : a3.val < 422 := a3.isLt
          simp only [posPref, repPos, nL] at hp hx ⊢
          refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
            (dsimp only; omega)
        right_inv := fun _ => rfl }
      rw [Fintype.card_congr e]; simp [bwL]
    · let e : {p : HTPos // posPref 2 p = x} ≃ Fin 960 × Fin 960 := {
        toFun := fun ⟨p, _⟩ => (p.1, p.2.1)
        invFun := fun (a0, a1) =>
          let r := repPos 2 x
          ⟨(a0, a1, r.2.2.1, r.2.2.2), posPref_repPos (by decide) hx⟩
        left_inv := fun ⟨⟨a0, a1, a2, a3⟩, hp⟩ => by
          apply Subtype.ext
          have ha2 : a2.val < 512 := a2.isLt; have ha3 : a3.val < 422 := a3.isLt
          simp only [posPref, repPos, nL] at hp hx ⊢
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
            (dsimp only; omega)
        right_inv := fun _ => rfl }
      rw [Fintype.card_congr e]; simp [bwL]
    · let e : {p : HTPos // posPref 3 p = x} ≃ Fin 960 × Fin 960 × Fin 512 := {
        toFun := fun ⟨p, _⟩ => (p.1, p.2.1, p.2.2.1)
        invFun := fun (a0, a1, a2) =>
          let r := repPos 3 x
          ⟨(a0, a1, a2, r.2.2.2), posPref_repPos (by decide) hx⟩
        left_inv := fun ⟨⟨a0, a1, a2, a3⟩, hp⟩ => by
          apply Subtype.ext
          have ha3 : a3.val < 422 := a3.isLt
          simp only [posPref, repPos, nL] at hp hx ⊢
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))
          dsimp only; omega
        right_inv := fun _ => rfl }
      rw [Fintype.card_congr e]; simp [bwL]
  · have hemp : Finset.univ.filter (fun p : HTPos => posPref l p = x) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; exact hx (h ▸ posPref_lt hl p)
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-! ### 2. Canonical Per-Layer Failure & `OnlyQueries` Dependence -/

/-- Dummy `GoodDigest` at any `p : HTPos`. -/
def gdAtPos (p : HTPos) : GoodDigest where
  lf0 := p.1
  lf1 := p.2.1
  lf2 := p.2.2.1
  lf3 := p.2.2.2
  uInit := ⟨0, by decide⟩
  leaves0 := fun _ => ⟨0, by decide⟩
  leaf11 := ⟨0, by decide⟩
  rk0 := ⟨0, by decide⟩
  rkM := fun _ => ⟨0, by decide⟩
  rk11 := ⟨0, by decide⟩

@[simp] theorem gdAtPos_htPos (p : HTPos) : (gdAtPos p).htPos = p := rfl
@[simp] theorem gdAtPos_posNat (p : HTPos) : (gdAtPos p).posNat = htPosToNat p := rfl

/-- Canonical HT input pair `(curL, curR)` at layer `l` of `p : HTPos`. -/
def htCanonCurPos (h : Hash) (skSeed : BitVec 128) : Nat → HTPos → Node × Node
  | 0, p => bgsTopPair h skSeed (htPosToNat p)
  | l + 1, p =>
      (htTreeNode h skSeed l (htTree l (htPosToNat p)) (htHeight l - 1) 0,
       htTreeNode h skSeed l (htTree l (htPosToNat p)) (htHeight l - 1) 1)

/-- Canonical auth0 carry at layer `l` of `p : HTPos`. -/
def htCanonCarryPos (h : Hash) (skSeed : BitVec 128) (l : Nat) (p : HTPos) : Nat :=
  (auth0Strip l (htCanonAuth0 h skSeed l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p)))).2

theorem htTreeNode_inMerkle_pub (h : Hash) (skSeed : BitVec 128) (ly tree k idx : Nat) :
    InMerkle (htHeightExtra ly k) (htTreeNode h skSeed ly tree k idx) := by
  cases k with
  | zero => unfold htTreeNode; split_ifs <;> exact inMerkle_merkleNodeOf _ _
  | succ _ => exact inMerkle_merkleNodeOf _ _

theorem htCanonCarryPos_lt (h : Hash) (skSeed : BitVec 128) (l : Nat) (p : HTPos) :
    htCanonCarryPos h skSeed l p < htCarryT l :=
  auth0Strip_carry_lt l _

/-- Layer `l` of `p : HTPos` fails its WOTS+C search within `htMaxCtr l` counters. -/
def layerFails (h : Hash) (skSeed : BitVec 128) (l : Nat) (p : HTPos) : Prop :=
  htLayerFailsAt h skSeed l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p))
    (htCanonCurPos h skSeed l p).1 (htCanonCurPos h skSeed l p).2

theorem eval_searchLoop_eq_none_iff {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) :
    ∀ fuel ctr0, evalWithAnswerFn h (searchLoop inputs decode fuel ctr0) = none ↔
      ∀ c, ctr0 ≤ c → c < ctr0 + fuel → decode (h (inputs c)) = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro ctr0; simp only [searchLoop, evalWithAnswerFn_pure, true_iff]; intro c h1 h2; omega
  | succ fuel ih =>
    intro ctr0
    unfold searchLoop
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    cases hd : decode (h (inputs ctr0)) with
    | some v =>
      simp only [evalWithAnswerFn_pure, reduceCtorEq, false_iff]
      intro hall; have := hall ctr0 le_rfl (by omega); rw [hd] at this; exact absurd this (by simp)
    | none =>
      dsimp only; rw [ih (ctr0 + 1)]
      constructor
      · intro hall c h1 h2; by_cases hc : c = ctr0
        · subst hc; exact hd
        · exact hall c (by omega) (by omega)
      · intro hall c h1 h2; exact hall c (by omega) (by omega)

/-- Layer failure under the skip rule (B): the pure capped search on the layer's answers returns `none`. -/
theorem layerFails_iff (h : Hash) (skSeed : BitVec 128) (l : Nat) (p : HTPos) :
    layerFails h skSeed l p ↔
      WotsSkip.searchSkipVal
        (fun c => h (wireHWots l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p)) c
          (htCanonCurPos h skSeed l p).1 (htCanonCurPos h skSeed l p).2))
        (decodeHWotsTarget l (htCanonCarryPos h skSeed l p)) (WotsSkip.skipOK l) (htMaxCtr l) 0
        WotsSkip.SKIP_K = none := by
  unfold layerFails htLayerFailsAt htCanonCarryPos
  rw [WotsSkip.evalWithAnswerFn_searchLoopSkip]

theorem layerFails_congr_pref (h : Hash) (skSeed : BitVec 128) {l : Nat} (hl : l < D_LAYERS)
    {p q : HTPos} (hpq : posPref l p = posPref l q) :
    layerFails h skSeed l p ↔ layerFails h skSeed l q := by
  obtain ⟨ht, hf⟩ := htTree_htLeaf_of_posPref hl hpq
  have hcur : htCanonCurPos h skSeed l p = htCanonCurPos h skSeed l q := by
    cases l with
    | zero => rw [posPref0_inj hpq]
    | succ l' =>
      have htp := htTree_pred_of_posPref hl (Nat.zero_lt_succ _) hpq
      simp only [Nat.add_sub_cancel] at htp
      simp only [htCanonCurPos, htp]
  unfold layerFails
  rw [ht, hf, hcur]

theorem layerFails_3_iff (h : Hash) (skSeed : BitVec 128) (p : HTPos) :
    layerFails h skSeed 3 p ↔ htLayerFails3 h skSeed p.2.2.2.val := by
  rcases p with ⟨l0, l1, l2, l3⟩
  have h0 : l0.val < 960 := l0.isLt; have h1 : l1.val < 960 := l1.isLt
  have h2 : l2.val < 512 := l2.isLt; have h3 : l3.val < 422 := l3.isLt
  have ht3 : htTree 3 (htPosToNat (l0, l1, l2, l3)) = 0 := by
    simp only [htTree, htPosToNat, htBitOffset, htHeight]; omega
  have ht2 : htTree 2 (htPosToNat (l0, l1, l2, l3)) = l3.val := by
    simp only [htTree, htPosToNat, htBitOffset, htHeight]; omega
  have hlf3 : htLeaf 3 (htPosToNat (l0, l1, l2, l3)) = l3.val := htLeaf_htPosToNat_3 _
  unfold layerFails htLayerFails3
  dsimp only [htCanonCurPos]
  rw [ht3, ht2, hlf3]; rfl

theorem layerFails_2_iff (h : Hash) (skSeed : BitVec 128) (p : HTPos) :
    layerFails h skSeed 2 p ↔ htLayerFails2 h skSeed p.2.2.2.val p.2.2.1.val := by
  rcases p with ⟨l0, l1, l2, l3⟩
  have h0 : l0.val < 960 := l0.isLt; have h1 : l1.val < 960 := l1.isLt
  have h2 : l2.val < 512 := l2.isLt; have h3 : l3.val < 422 := l3.isLt
  have ht2 : htTree 2 (htPosToNat (l0, l1, l2, l3)) = l3.val := by
    simp only [htTree, htPosToNat, htBitOffset, htHeight]; omega
  have ht1 : htTree 1 (htPosToNat (l0, l1, l2, l3)) = l2.val + 512 * l3.val := by
    simp only [htTree, htPosToNat, htBitOffset, htHeight]; omega
  have hlf2 : htLeaf 2 (htPosToNat (l0, l1, l2, l3)) = l2.val := htLeaf_htPosToNat_2 _
  unfold layerFails htLayerFails2
  dsimp only [htCanonCurPos]
  rw [ht2, ht1, hlf2]; rfl

theorem htTreeNode_congr {h1 h2 : Hash} (heq : ∀ q, queryTag q < 2 → h1 q = h2 q)
    (skSeed : BitVec 128) (ly tree : Nat) :
    ∀ k idx, htTreeNode h1 skSeed ly tree k idx = htTreeNode h2 skSeed ly tree k idx := by
  intro k
  induction k with
  | zero =>
    intro idx
    unfold htTreeNode
    split_ifs
    · have e1 := (eval_htLeafM_spec h1 skSeed ly tree idx none (fun _ h => by cases h))
      have e2 := (eval_htLeafM_spec h2 skSeed ly tree idx none (fun _ h => by cases h))
      have hcon := evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_htLeafM skSeed ly tree idx none) heq
      rw [e1, e2] at hcon
      exact congrArg (merkleNodeOf (htLeafExtra ly)) (congrArg Prod.fst hcon)
    · have hcon := evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_htPadLeafM skSeed ly tree idx) heq
      simpa only [htPadLeafM, htPadLeafRaw, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_htLeafHashM] using
        congrArg (merkleNodeOf (htLeafExtra ly)) hcon
  | succ k ih =>
    intro idx
    unfold htTreeNode
    rw [ih (2 * idx), ih (2 * idx + 1), ← evalWithAnswerFn_htNodeHashM h1, ← evalWithAnswerFn_htNodeHashM h2,
      evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_htNodeHashM ..) heq]

theorem htCanonCurPos_congr {h1 h2 : Hash} (heq : ∀ q, queryTag q < 2 → h1 q = h2 q)
    (skSeed : BitVec 128) (l : Nat) (p : HTPos) :
    htCanonCurPos h1 skSeed l p = htCanonCurPos h2 skSeed l p := by
  cases l with
  | zero =>
    change bgsTopPair h1 skSeed (gdAtPos p).posNat = bgsTopPair h2 skSeed (gdAtPos p).posNat
    have s1 := (eval_bgsSignFtsM_spec h1 skSeed (gdAtPos p)).1
    have s2 := (eval_bgsSignFtsM_spec h2 skSeed (gdAtPos p)).1
    have hc := evalWithAnswerFn_congr_of_onlyQueries (onlyQueries_bgsSignFtsM skSeed (gdAtPos p)) heq
    rw [← s1, ← s2, hc]
  | succ l' =>
    exact Prod.ext (htTreeNode_congr heq _ _ _ _ _) (htTreeNode_congr heq _ _ _ _ _)

theorem htCanonCarryPos_congr {h1 h2 : Hash} (heq : ∀ q, queryTag q < 2 → h1 q = h2 q)
    (skSeed : BitVec 128) (l : Nat) (p : HTPos) :
    htCanonCarryPos h1 skSeed l p = htCanonCarryPos h2 skSeed l p := by
  unfold htCanonCarryPos htCanonAuth0
  rw [htTreeNode_congr heq]

theorem layerFails_congr_hash {h1 h2 : Hash} (heq : ∀ q, queryTag q ≠ TAG_H_MSG → h1 q = h2 q)
    (skSeed : BitVec 128) (l : Nat) (p : HTPos) :
    layerFails h1 skSeed l p ↔ layerFails h2 skSeed l p := by
  have heq2 : ∀ q, queryTag q < 2 → h1 q = h2 q := fun q hq => heq q (by unfold TAG_H_MSG; omega)
  rw [layerFails_iff, layerFails_iff, htCanonCurPos_congr heq2, htCanonCarryPos_congr heq2]
  have hq : (fun c => h1 (wireHWots l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p)) c
      (htCanonCurPos h2 skSeed l p).1 (htCanonCurPos h2 skSeed l p).2)) =
      (fun c => h2 (wireHWots l (htTree l (htPosToNat p)) (htLeaf l (htPosToNat p)) c
      (htCanonCurPos h2 skSeed l p).1 (htCanonCurPos h2 skSeed l p).2)) :=
    funext fun c => heq _ (by rw [queryTag_wireHWots]; decide)
  rw [hq]

private theorem gd_htLeafAt_eq_htLeaf (gd : GoodDigest) {l : Nat} (hl : l < 4) :
    gd.htLeafAt l = htLeaf l (htPosToNat gd.htPos) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact (htLeaf_htPosToNat_0 gd.htPos).symm
  · exact (htLeaf_htPosToNat_1 gd.htPos).symm
  · exact (htLeaf_htPosToNat_2 gd.htPos).symm
  · exact (htLeaf_htPosToNat_3 gd.htPos).symm

/-- Full 4-layer failure specification for `signAttemptM`. -/
theorem eval_signAttemptM_inl_spec (h : Hash) (skSeed : BitVec 128) (r : RVal) (gd : GoodDigest) (fl : Nat)
    (hres : evalWithAnswerFn h (signAttemptM skSeed (canonL3Heap h skSeed) r gd) = Sum.inl fl) :
    fl < D_LAYERS ∧ layerFails h skSeed fl gd.htPos := by
  have hbgs := (eval_bgsSignFtsM_spec h skSeed gd).1
  unfold signAttemptM at hres; dsimp only at hres
  rw [evalWithAnswerFn_bind] at hres
  generalize evalWithAnswerFn h (bgsSignFtsM skSeed gd) = bgsRes at hbgs hres
  rcases bgsRes with ⟨⟨bgsL, bgsR⟩, step1G, bgsEdges, bgsMk⟩
  dsimp only at hbgs hres
  rw [evalWithAnswerFn_bind] at hres
  generalize hs0 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 0 bgsL bgsR) = res0
  have hl0 := eval_signHtLayerM_spec h skSeed gd (by decide : 0 < 4) bgsL bgsR res0 hs0
  rw [hs0] at hres; clear hs0
  cases res0 with
  | none =>
    rw [evalWithAnswerFn_pure] at hres
    have hfl : fl = 0 := (Sum.inl.inj hres).symm; subst hfl
    refine ⟨by decide, ?_⟩
    have hlf := gd_htLeafAt_eq_htLeaf gd (by decide : 0 < 4)
    rw [hlf] at hl0
    have h1 : (bgsTopPair h skSeed (htPosToNat gd.htPos)).1 = bgsL := congrArg Prod.fst hbgs.symm
    have h2 : (bgsTopPair h skSeed (htPosToNat gd.htPos)).2 = bgsR := congrArg Prod.snd hbgs.symm
    change htLayerFailsAt h skSeed 0 (htTree 0 gd.posNat) (htLeaf 0 (htPosToNat gd.htPos))
      (bgsTopPair h skSeed (htPosToNat gd.htPos)).1 (bgsTopPair h skSeed (htPosToNat gd.htPos)).2
    rw [h1, h2]; exact hl0
  | some o0 =>
    rcases o0 with ⟨r0, a0, s0, c0, m0, l0, r0n⟩
    have hl0Top := hl0.2.2.2.2.2.2.2.2.1 (by decide)
    clear hl0
    rw [evalWithAnswerFn_bind] at hres
    generalize hs1 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 1 l0 r0n) = res1
    have hl1 := eval_signHtLayerM_spec h skSeed gd (by decide : 1 < 4) l0 r0n res1 hs1
    rw [hs1] at hres; clear hs1
    cases res1 with
    | none =>
      rw [evalWithAnswerFn_pure] at hres
      have hfl : fl = 1 := (Sum.inl.inj hres).symm; subst hfl
      refine ⟨by decide, ?_⟩
      have hlf := gd_htLeafAt_eq_htLeaf gd (by decide : 1 < 4)
      rw [hlf, hl0Top.1, hl0Top.2] at hl1
      exact hl1
    | some o1 =>
      rcases o1 with ⟨r1, a1, s1, c1, m1, l1, r1n⟩
      have hl1Top := hl1.2.2.2.2.2.2.2.2.1 (by decide)
      clear hl1
      rw [evalWithAnswerFn_bind] at hres
      generalize hs2 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 2 l1 r1n) = res2
      have hl2 := eval_signHtLayerM_spec h skSeed gd (by decide : 2 < 4) l1 r1n res2 hs2
      rw [hs2] at hres; clear hs2
      cases res2 with
      | none =>
        rw [evalWithAnswerFn_pure] at hres
        have hfl : fl = 2 := (Sum.inl.inj hres).symm; subst hfl
        refine ⟨by decide, ?_⟩
        have hlf := gd_htLeafAt_eq_htLeaf gd (by decide : 2 < 4)
        rw [hlf, hl1Top.1, hl1Top.2] at hl2
        exact hl2
      | some o2 =>
        rcases o2 with ⟨r2, a2, s2, c2, m2, l2, r2n⟩
        have hl2Top := hl2.2.2.2.2.2.2.2.2.1 (by decide)
        clear hl2
        rw [evalWithAnswerFn_bind] at hres
        generalize hs3 : evalWithAnswerFn h (signHtLayerM skSeed (canonL3Heap h skSeed) gd 3 l2 r2n) = res3
        have hl3 := eval_signHtLayerM_spec h skSeed gd (by decide : 3 < 4) l2 r2n res3 hs3
        rw [hs3] at hres; clear hs3
        cases res3 with
        | none =>
          rw [evalWithAnswerFn_pure] at hres
          have hfl : fl = 3 := (Sum.inl.inj hres).symm; subst hfl
          refine ⟨by decide, ?_⟩
          have hlf := gd_htLeafAt_eq_htLeaf gd (by decide : 3 < 4)
          rw [hlf, hl2Top.1, hl2Top.2] at hl3
          exact hl3
        | some o3 =>
          rcases o3 with ⟨r3, a3, s3, c3, m3, _, _⟩
          rw [evalWithAnswerFn_pure] at hres; cases hres

/-! ### 3. Honest Execution Bridge -/

theorem evalWithAnswerFn_honest_success_of_sign {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (h : Hash) (sk : SecretKey) (msg : Message)
    (hsign : (evalWithAnswerFn h (signIdeal sk msg)).isSome) :
    (evalWithAnswerFn h ((m167Sub layout image).honest sk msg)).success = true := by
  have hkg : (evalWithAnswerFn h ((m167Sub layout image).run .keygen sk)).output =
      some (evalWithAnswerFn h (keygenIdeal sk)) :=
    (href h .keygen sk).trans (by
      change evalWithAnswerFn h (some <$> keygenIdeal sk) = _
      rw [map_eq_bind_pure_comp, evalWithAnswerFn_bind, Function.comp_apply, evalWithAnswerFn_pure])
  have hsg : (evalWithAnswerFn h ((m167Sub layout image).run .sign (sk, msg))).output =
      evalWithAnswerFn h (signIdeal sk msg) := href h .sign (sk, msg)
  cases hsig : evalWithAnswerFn h (signIdeal sk msg) with
  | none => simp [hsig] at hsign
  | some sig =>
    have hvr : (evalWithAnswerFn h ((m167Sub layout image).run .verify
        (msg, evalWithAnswerFn h (keygenIdeal sk), sig))).output = some () :=
      (href h .verify (msg, evalWithAnswerFn h (keygenIdeal sk), sig)).trans (by
        change evalWithAnswerFn h ((fun ok => if ok then some () else none) <$>
          verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = some ()
        rw [map_eq_bind_pure_comp, evalWithAnswerFn_bind, Function.comp_apply, evalWithAnswerFn_pure,
          Scheme.honest_correct h sk msg sig hsig, if_pos rfl])
    simp only [Submission.honest, evalWithAnswerFn_bind, hkg, hsg, hsig, evalWithAnswerFn_pure]
    change (evalWithAnswerFn h ((m167Sub layout image).run .verify
      (msg, evalWithAnswerFn h (keygenIdeal sk), sig))).output.isSome = true
    exact congrArg Option.isSome hvr

theorem evalWithAnswerFn_everyMessageSucceeds_of_good {layout : Layout} {image : Program → Riscv.Image}
    (href : OutputRefines layout image) (h : Hash) (sk : SecretKey)
    (hgood : ∀ msg : Message, (evalWithAnswerFn h (signIdeal sk msg)).isSome) :
    evalWithAnswerFn h ((m167Sub layout image).everyMessageSucceeds sk) = true := by
  have hhon : ∀ msg : Message, (evalWithAnswerFn h ((m167Sub layout image).honest sk msg)).success = true :=
    fun msg => evalWithAnswerFn_honest_success_of_sign href h sk msg (hgood msg)
  have loop : ∀ (messages : List Message),
      evalWithAnswerFn h
        (forIn messages true fun msg ok => do
          let result ← (m167Sub layout image).honest sk msg
          pure (ForInStep.yield (ok && result.success))) = true := by
    intro messages
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg rest ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hhon, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList

/-! ### 4. Generic Eager-Table Counting (`card_fun_forall_dep`, `ratio_count_ge_dep`, `EB`) -/

theorem card_filter_prod {A B : Type} [Fintype A] [Fintype B] (R : A × B → Prop) [DecidablePred R] :
    (Finset.univ.filter R).card = ∑ b : B, (Finset.univ.filter (fun a : A => R (a, b))).card := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm

theorem card_fun_ne_zero (α : Type) [Fintype α] [DecidableEq α] :
    (Fintype.card (α → BitVec 256) : ENNReal) ≠ 0 := by
  rw [Fintype.card_fun, card_bitVec_any, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.pow_ne_zero (ENNReal.pow_ne_zero (by norm_num) _) _

theorem card_fun_ne_top (α : Type) [Fintype α] [DecidableEq α] :
    (Fintype.card (α → BitVec 256) : ENNReal) ≠ ⊤ :=
  ENNReal.natCast_ne_top _

open Classical in
theorem card_fun_forall_dep {α : Type} [Fintype α] [DecidableEq α] (T : Finset α)
    (Bad : α → BitVec 256 → Prop) :
    (Fintype.card {g : α → BitVec 256 // ∀ x ∈ T, Bad x (g x)} : ENNReal) =
      (∏ x ∈ T, (Fintype.card {u : BitVec 256 // Bad x u} : ENNReal) / 2 ^ 256) *
        Fintype.card (α → BitVec 256) := by
  let e : {g : α → BitVec 256 // ∀ x ∈ T, Bad x (g x)} ≃
      ((x : {x : α // x ∈ T}) → {u : BitVec 256 // Bad x.1 u}) × ({x : α // x ∉ T} → BitVec 256) := {
    toFun := fun g => (fun x => ⟨g.1 x.1, g.2 x.1 x.2⟩, fun x => g.1 x.1)
    invFun := fun p => ⟨fun x => if h : x ∈ T then (p.1 ⟨x, h⟩).1 else p.2 ⟨x, h⟩,
      fun x hx => by simp only [hx, ↓reduceDIte]; exact (p.1 ⟨x, hx⟩).2⟩
    left_inv := fun g => by apply Subtype.ext; funext x; by_cases hx : x ∈ T <;> simp [hx]
    right_inv := fun p => by
      rcases p with ⟨f1, f2⟩; apply Prod.ext
      · funext ⟨x, hx⟩; apply Subtype.ext; simp [hx]
      · funext ⟨x, hx⟩; simp [hx] }
  have hN0 : (2 : ENNReal) ^ 256 ≠ 0 := pow_ne_zero _ two_ne_zero
  have hNt : (2 : ENNReal) ^ 256 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hcT : Fintype.card {x : α // x ∉ T} = Fintype.card α - T.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hle : T.card ≤ Fintype.card α := Finset.card_le_univ T
  have hsplit : ((2 : ENNReal) ^ 256) ^ Fintype.card α =
      ((2 : ENNReal) ^ 256) ^ T.card * ((2 : ENNReal) ^ 256) ^ (Fintype.card α - T.card) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have key : ∀ P : ENNReal, P * ((2 : ENNReal) ^ 256) ^ (Fintype.card α - T.card) =
      P * ((2 : ENNReal) ^ 256)⁻¹ ^ T.card * ((2 : ENNReal) ^ 256) ^ Fintype.card α := by
    intro P
    rw [hsplit, ← ENNReal.inv_pow, ← mul_assoc, mul_assoc P,
      ENNReal.inv_mul_cancel (pow_ne_zero _ hN0) (ENNReal.pow_ne_top hNt), mul_one]
  have hB : ((Fintype.card (BitVec 256) : Nat) : ENNReal) = 2 ^ 256 := by
    rw [card_bitVec_any]; norm_cast
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, Fintype.card_fun, hcT,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hB, Nat.cast_prod,
    Finset.prod_coe_sort T (fun x => (Fintype.card {u : BitVec 256 // Bad x u} : ENNReal))]
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const]
  exact key _

private def BadSDep {α β : Type} (Q : Nat → Finset α) (dec : Nat → BitVec 256 → Option β)
    (S : Finset Nat) (q : α) (u : BitVec 256) : Prop :=
  ∀ x ∈ S, q ∈ Q x → dec x u = none

open Classical in
theorem ratio_count_ge_dep {α β : Type} [Fintype α] [DecidableEq α] (n k R : Nat) (Q : Nat → Finset α)
    (hQcard : ∀ x, x < n → (Q x).card = R)
    (hdisj : ∀ x y, x < n → y < n → x ≠ y → Disjoint (Q x) (Q y))
    (dec : Nat → BitVec 256 → Option β) (f : ENNReal)
    (hBad : ∀ x, x < n → failMass (dec x) ≤ f)
    (bs : (α → BitVec 256) → Finset Nat)
    (hbs : ∀ g x, x ∈ bs g ↔ x < n ∧ ∀ q ∈ Q x, dec x (g q) = none) :
    ((Finset.univ.filter fun g : α → BitVec 256 => k ≤ (bs g).card).card : ENNReal) ≤
      (n.choose k : ENNReal) * f ^ (k * R) * Fintype.card (α → BitVec 256) := by
  have hsub : (Finset.univ.filter fun g : α → BitVec 256 => k ≤ (bs g).card) ⊆
      ((Finset.range n).powersetCard k).biUnion
        (fun S => Finset.univ.filter fun g : α → BitVec 256 => ∀ q ∈ S.biUnion Q, BadSDep Q dec S q (g q)) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hg.2
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_range.mpr ((hbs g x).mp (hS hx)).1, hcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro q _ x hx hqx
    exact ((hbs g x).mp (hS hx)).2 q hqx
  have hSbound : ∀ S ∈ (Finset.range n).powersetCard k,
      ((Finset.univ.filter fun g : α → BitVec 256 => ∀ q ∈ S.biUnion Q, BadSDep Q dec S q (g q)).card : ENNReal) ≤
        f ^ (k * R) * Fintype.card (α → BitVec 256) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [← Fintype.card_subtype (p := fun g : α → BitVec 256 => ∀ q ∈ S.biUnion Q, BadSDep Q dec S q (g q))]
    rw [card_fun_forall_dep (S.biUnion Q) (BadSDep Q dec S)]
    refine mul_le_mul' ?_ le_rfl
    rw [Finset.prod_biUnion (fun x hx y hy hxy => hdisj x y (Finset.mem_range.mp (hS.1 hx))
      (Finset.mem_range.mp (hS.1 hy)) hxy)]
    calc ∏ x ∈ S, ∏ q ∈ Q x, (Fintype.card {u : BitVec 256 // BadSDep Q dec S q u} : ENNReal) / 2 ^ 256
        ≤ ∏ x ∈ S, ∏ _q ∈ Q x, f := by
          apply Finset.prod_le_prod'; intro x hx
          apply Finset.prod_le_prod'; intro q hq
          refine le_trans ?_ (hBad x (Finset.mem_range.mp (hS.1 hx)))
          rw [failMass_eq_card_subtype]
          apply ENNReal.div_le_div_right
          exact_mod_cast Fintype.card_subtype_mono _ _ (fun u (hu : BadSDep Q dec S q u) => hu x hx hq)
      _ = ∏ _x ∈ S, f ^ R := Finset.prod_congr rfl fun x hx => by
          rw [Finset.prod_const, hQcard x (Finset.mem_range.mp (hS.1 hx))]
      _ = f ^ (k * R) := by rw [Finset.prod_const, hS.2, ← pow_mul, mul_comm]
  calc ((Finset.univ.filter fun g : α → BitVec 256 => k ≤ (bs g).card).card : ENNReal)
      ≤ ((((Finset.range n).powersetCard k).biUnion
          (fun S => Finset.univ.filter fun g : α → BitVec 256 => ∀ q ∈ S.biUnion Q, BadSDep Q dec S q (g q))).card : ENNReal) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ S ∈ (Finset.range n).powersetCard k,
          ((Finset.univ.filter fun g : α → BitVec 256 => ∀ q ∈ S.biUnion Q, BadSDep Q dec S q (g q)).card : ENNReal) := by
        rw [← Nat.cast_sum]; exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ (Finset.range n).powersetCard k, f ^ (k * R) * Fintype.card (α → BitVec 256) :=
        Finset.sum_le_sum hSbound
    _ = (n.choose k : ENNReal) * f ^ (k * R) * Fintype.card (α → BitVec 256) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_range, mul_assoc]

namespace SkipB

/-- Independence of events on disjoint coordinate sets: if `P` reads `g` only on `T` and `R` only off
`T`, then `#{P ∧ R} · #all = #{P} · #{R}`. -/
theorem card_and_indep {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] (T : Finset α)
    (P R : (α → V) → Prop) [DecidablePred P] [DecidablePred R]
    (hP : ∀ g g' : α → V, (∀ x ∈ T, g x = g' x) → (P g ↔ P g'))
    (hR : ∀ g g' : α → V, (∀ x, x ∉ T → g x = g' x) → (R g ↔ R g')) :
    Fintype.card {g : α → V // P g ∧ R g} * Fintype.card (α → V) =
      Fintype.card {g : α → V // P g} * Fintype.card {g : α → V // R g} := by
  classical
  let e : (α → V) ≃ ({x // x ∈ T} → V) × ({x // x ∉ T} → V) :=
    Equiv.piEquivPiSubtypeProd (fun x => x ∈ T) (fun _ => V)
  have he1 : ∀ (a : {x // x ∈ T} → V) (b : {x // x ∉ T} → V) (x : α) (hx : x ∈ T),
      e.symm (a, b) x = a ⟨x, hx⟩ := by
    intro a b x hx; simp [e, Equiv.piEquivPiSubtypeProd, hx]
  have he2 : ∀ (a : {x // x ∈ T} → V) (b : {x // x ∉ T} → V) (x : α) (hx : x ∉ T),
      e.symm (a, b) x = b ⟨x, hx⟩ := by
    intro a b x hx; simp [e, Equiv.piEquivPiSubtypeProd, hx]
  let P' : ({x // x ∈ T} → V) → Prop := fun a => ∃ b, P (e.symm (a, b))
  let R' : ({x // x ∉ T} → V) → Prop := fun b => ∃ a, R (e.symm (a, b))
  have hPe : ∀ g, P g ↔ P' (e g).1 := by
    intro g; constructor
    · intro h; exact ⟨(e g).2, by rw [Prod.mk.eta, Equiv.symm_apply_apply]; exact h⟩
    · rintro ⟨b, hb⟩
      exact (hP _ _ (fun x hx => by rw [he1 _ _ x hx]; rfl)).mp hb
  have hRe : ∀ g, R g ↔ R' (e g).2 := by
    intro g; constructor
    · intro h; exact ⟨(e g).1, by rw [Prod.mk.eta, Equiv.symm_apply_apply]; exact h⟩
    · rintro ⟨a, ha⟩
      exact (hR _ _ (fun x hx => by rw [he2 _ _ x hx]; rfl)).mp ha
  have h1 : Fintype.card {g : α → V // P g ∧ R g} =
      Fintype.card {a // P' a} * Fintype.card {b // R' b} := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr ((e.subtypeEquiv (p := fun g => P g ∧ R g)
      (q := fun s => P' s.1 ∧ R' s.2) (fun g => by rw [hPe g, hRe g])).trans Equiv.subtypeProdEquivProd)
  have h2 : Fintype.card {g : α → V // P g} =
      Fintype.card {a // P' a} * Fintype.card ({x // x ∉ T} → V) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr ((e.subtypeEquiv (p := fun g => P g) (q := fun s => P' s.1)
      (fun g => hPe g)).trans Equiv.prodSubtypeFstEquivSubtypeProd)
  have h3 : Fintype.card {g : α → V // R g} =
      Fintype.card {b // R' b} * Fintype.card ({x // x ∈ T} → V) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr (((e.trans (Equiv.prodComm _ _)).subtypeEquiv (p := fun g => R g)
      (q := fun s => R' s.1) (fun g => hRe g)).trans Equiv.prodSubtypeFstEquivSubtypeProd)
  have h4 : Fintype.card (α → V) =
      Fintype.card ({x // x ∈ T} → V) * Fintype.card ({x // x ∉ T} → V) := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr e
  rw [h1, h2, h3, h4]; ring

end SkipB

/-! ### 5. First-Good Pattern Hitting (`EB` & `card_EB_le`) -/

def EBaux {U : Type} (G : U → Prop) (A : U → Prop) (K : List U → Prop) : List U → Prop
  | [] => False
  | u :: us => (A u ∧ K us) ∨ (¬ G u ∧ EBaux G A K us)

def EB {U : Type} (G : U → Prop) : List (U → Prop) → List U → Prop
  | [], _ => True
  | A :: As, us => EBaux G A (EB G As) us

private theorem card_head_split {α : Type} [Fintype α] [DecidableEq α] (q : α) (qs : List α) (hq : q ∉ qs)
    (P : BitVec 256 → Prop) [DecidablePred P] (Q : List (BitVec 256) → Prop) [DecidablePred Q] :
    (Fintype.card {g : α → BitVec 256 // P (g q) ∧ Q (qs.map g)} : ENNReal) * 2 ^ 256 =
      (Fintype.card {u : BitVec 256 // P u} : ENNReal) * Fintype.card {g : α → BitVec 256 // Q (qs.map g)} := by
  classical
  have hmap : ∀ (g : α → BitVec 256) (u : BitVec 256), qs.map (Function.update g q u) = qs.map g := by
    intro g u; apply List.map_congr_left; intro a ha
    have hne : a ≠ q := fun h => hq (by rw [← h]; exact ha)
    exact Function.update_of_ne hne u g
  have e : ∀ P' : BitVec 256 → Prop, {g : α → BitVec 256 // P' (g q) ∧ Q (qs.map g)} ≃
      {u : BitVec 256 // P' u} × {g : α → BitVec 256 // g q = 0 ∧ Q (qs.map g)} := fun P' => {
    toFun := fun g => (⟨g.1 q, g.2.1⟩, ⟨Function.update g.1 q 0, Function.update_self q 0 g.1,
      by rw [hmap]; exact g.2.2⟩)
    invFun := fun p => ⟨Function.update p.2.1 q p.1.1, by rw [Function.update_self]; exact p.1.2,
      by rw [hmap]; exact p.2.2.2⟩
    left_inv := fun g => by apply Subtype.ext; simp only [Function.update_idem, Function.update_eq_self]
    right_inv := fun p => by
      rcases p with ⟨⟨u, hu⟩, ⟨g, hg0, hgQ⟩⟩
      refine Prod.ext (Subtype.ext (Function.update_self q u g)) (Subtype.ext ?_)
      show Function.update (Function.update g q u) q 0 = g
      rw [Function.update_idem]; funext a
      by_cases ha : a = q
      · subst ha; rw [Function.update_self, hg0]
      · rw [Function.update_of_ne ha] }
  have h1 := Fintype.card_congr (e P)
  have h2 : Fintype.card {g : α → BitVec 256 // Q (qs.map g)} =
      Fintype.card {u : BitVec 256 // True} * Fintype.card {g : α → BitVec 256 // g q = 0 ∧ Q (qs.map g)} := by
    rw [← Fintype.card_prod, ← Fintype.card_congr (e (fun _ => True))]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => by simp))
  have h3 : Fintype.card {u : BitVec 256 // True} = 2 ^ 256 := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)), card_bitVec_any]
  rw [h1, Fintype.card_prod, h2, h3]; push_cast; ring

private theorem eb_alg (cA cG cnG P T : ENNReal) (hcG0 : cG ≠ 0) (hcGt : cG ≠ ⊤) :
    cA * (P * T) + cnG * (cA / cG * P * T) = cA / cG * P * T * (cG + cnG) := by
  have hx : cA / cG * cG = cA := ENNReal.div_mul_cancel hcG0 hcGt
  generalize cA / cG = x at hx ⊢; subst hx; ring

open Classical in
theorem card_EB_le {α : Type} [Fintype α] [DecidableEq α] (G : BitVec 256 → Prop)
    (hG : Fintype.card {u : BitVec 256 // G u} ≠ 0) :
    ∀ (qs : List α), qs.Nodup → ∀ (As : List (BitVec 256 → Prop)), (∀ A ∈ As, ∀ u, A u → ¬ G u) →
      (Fintype.card {g : α → BitVec 256 // EB G As (qs.map g)} : ENNReal) ≤
        (As.map (fun A => (Fintype.card {u : BitVec 256 // A u} : ENNReal) /
          (Fintype.card {u : BitVec 256 // G u} : ENNReal))).prod * (Fintype.card (α → BitVec 256) : ENNReal) := by
  intro qs
  induction qs with
  | nil =>
    intro _ As _
    cases As with
    | nil => simp only [List.map_nil, List.prod_nil, one_mul]; exact_mod_cast Fintype.card_subtype_le _
    | cons A As =>
      have h0 : Fintype.card {g : α → BitVec 256 // EB G (A :: As) (List.map g [])} = 0 :=
        Fintype.card_eq_zero_iff.mpr ⟨fun g => g.2⟩
      rw [h0, Nat.cast_zero]; exact bot_le
  | cons q qs ih =>
    intro hnd As hAs
    have hq : q ∉ qs := (List.nodup_cons.mp hnd).1
    have hnd' : qs.Nodup := (List.nodup_cons.mp hnd).2
    cases As with
    | nil => simp only [List.map_nil, List.prod_nil, one_mul]; exact_mod_cast Fintype.card_subtype_le _
    | cons A As =>
      have hcG0 : (Fintype.card {u : BitVec 256 // G u} : ENNReal) ≠ 0 := by exact_mod_cast hG
      have hcGt : (Fintype.card {u : BitVec 256 // G u} : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      have ih1 := ih hnd' As (fun A' hA' => hAs A' (List.mem_cons_of_mem _ hA'))
      have ih2 := ih hnd' (A :: As) hAs
      simp only [List.map_cons, List.prod_cons] at ih2 ⊢
      have hsub : Fintype.card {g : α → BitVec 256 // EB G (A :: As) ((q :: qs).map g)} ≤
          Fintype.card {g : α → BitVec 256 // A (g q) ∧ EB G As (qs.map g)} +
            Fintype.card {g : α → BitVec 256 // ¬ G (g q) ∧ EB G (A :: As) (qs.map g)} := by
        rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
        intro g hg; rw [Finset.mem_filter] at hg
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        exact (hg.2 : (A (g q) ∧ EB G As (qs.map g)) ∨ (¬ G (g q) ∧ EB G (A :: As) (qs.map g))).elim
          (fun h => Or.inl ⟨Finset.mem_univ _, h⟩) (fun h => Or.inr ⟨Finset.mem_univ _, h⟩)
      have h1 := card_head_split q qs hq A (EB G As)
      have h2 := card_head_split q qs hq (fun u => ¬ G u) (EB G (A :: As))
      beta_reduce at h1 h2
      have hNsum : (Fintype.card {u : BitVec 256 // G u} : ENNReal) +
          (Fintype.card {u : BitVec 256 // ¬ G u} : ENNReal) = 2 ^ 256 := by
        have hc := Fintype.card_subtype_compl (fun u : BitVec 256 => G u)
        have hle := Fintype.card_subtype_le (fun u : BitVec 256 => G u)
        rw [card_bitVec_any] at hc hle
        exact_mod_cast (show Fintype.card {u : BitVec 256 // G u} + Fintype.card {u : BitVec 256 // ¬ G u} = 2 ^ 256 by omega)
      have hN0 : (2 : ENNReal) ^ 256 ≠ 0 := pow_ne_zero _ two_ne_zero
      have hNt : (2 : ENNReal) ^ 256 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      refine (ENNReal.mul_le_mul_iff_left hN0 hNt).mp ?_
      calc (Fintype.card {g : α → BitVec 256 // EB G (A :: As) ((q :: qs).map g)} : ENNReal) * 2 ^ 256
          ≤ ((Fintype.card {g : α → BitVec 256 // A (g q) ∧ EB G As (qs.map g)} : ENNReal) +
              Fintype.card {g : α → BitVec 256 // ¬ G (g q) ∧ EB G (A :: As) (qs.map g)}) * 2 ^ 256 := by
            gcongr; exact_mod_cast hsub
        _ = (Fintype.card {u : BitVec 256 // A u} : ENNReal) *
              Fintype.card {g : α → BitVec 256 // EB G As (qs.map g)} +
            (Fintype.card {u : BitVec 256 // ¬ G u} : ENNReal) *
              Fintype.card {g : α → BitVec 256 // EB G (A :: As) (qs.map g)} := by
            rw [add_mul, h1, h2]
        _ ≤ _ := add_le_add (mul_le_mul' le_rfl ih1) (mul_le_mul' le_rfl ih2)
        _ = _ := by rw [eb_alg _ _ _ _ _ hcG0 hcGt, hNsum]

open Classical in
theorem prod_ite_le (P : (Nat × Nat) → Prop) (w r : (Nat × Nat) → ENNReal) (c : ENNReal) :
    ∀ β : List (Nat × Nat), (∀ b ∈ β, r b ≤ (if P b then w b else 0) * c) →
      (β.map r).prod ≤ (if ∀ b ∈ β, P b then (β.map w).prod else 0) * c ^ β.length := by
  intro β
  induction β with
  | nil => intro _; simp
  | cons b β ih =>
    intro h
    have hb := h b List.mem_cons_self
    have hrest := ih (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.forall_mem_cons]
    calc r b * (β.map r).prod
        ≤ ((if P b then w b else 0) * c) * ((if ∀ b ∈ β, P b then (β.map w).prod else 0) * c ^ β.length) :=
          mul_le_mul' hb hrest
      _ = _ := by
          by_cases h1 : P b
          · by_cases h2 : ∀ b' ∈ β, P b'
            · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, pow_succ]; ring
            · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), zero_mul, mul_zero, zero_mul]
          · rw [if_neg h1, zero_mul, zero_mul, if_neg (fun h => h1 h.1), zero_mul]

open Classical in
theorem prod_ite_le' (P : (Nat × Nat) → Prop) (w r : (Nat × Nat) → ENNReal) (c : ENNReal)
    (β : List (Nat × Nat)) (n : Nat) (hn : β.length = n) (h : ∀ b ∈ β, r b ≤ (if P b then w b else 0) * c) :
    (β.map r).prod ≤ (if ∀ b ∈ β, P b then (β.map w).prod else 0) * c ^ n := by
  subst hn; exact prod_ite_le P w r c β h

/-! ### 6. Block Patterns, `MemoPR`, and Integer Potential `Ncap` -/

/-- Memoized rejected prefix sets (layers 2 and 3). -/
structure MemoPR where
  b2 : Finset Nat
  b3 : Finset Nat

def MemoPR.empty : MemoPR := ⟨∅, ∅⟩

def memoOf (badL3 : List Nat) (badL2 : List (Nat × Nat)) : MemoPR :=
  ⟨(badL2.map fun p => p.2 + 512 * p.1).toFinset, badL3.toFinset⟩

def Blocks : Finset (Nat × Nat) :=
  ((Finset.range D_LAYERS) ×ˢ (Finset.range HT_INST)).filter (fun b => b.2 < nL b.1)

theorem mem_Blocks {b : Nat × Nat} : b ∈ Blocks ↔ b.1 < D_LAYERS ∧ b.2 < nL b.1 := by
  unfold Blocks
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    have hle : nL b.1 ≤ HT_INST := by
      have hcases : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3 := by unfold D_LAYERS at h1; omega
      rcases hcases with h | h | h | h <;> rw [h] <;> decide
    exact ⟨⟨h1, lt_of_lt_of_le h3 hle⟩, h3⟩

def okB (m : MemoPR) (b : Nat × Nat) : Prop := (b.1 = 2 → b.2 ∉ m.b2) ∧ (b.1 = 3 → b.2 ∉ m.b3)

def memoB (m : MemoPR) (b : Nat × Nat) : MemoPR :=
  if b.1 = 2 then { m with b2 := insert b.2 m.b2 }
  else if b.1 = 3 then { m with b3 := insert b.2 m.b3 } else m

theorem memoB_memoOf (badL3 : List Nat) (badL2 : List (Nat × Nat)) (fl : Nat) (gd : GoodDigest) :
    memoOf (if fl = 3 then gd.lf3.val :: badL3 else badL3)
      (if fl = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2) =
    memoB (memoOf badL3 badL2) (fl, posPref fl gd.htPos) := by
  unfold memoOf memoB
  by_cases h2 : fl = 2
  · subst h2; simp [GoodDigest.htPos, posPref]
  · by_cases h3 : fl = 3
    · subst h3; simp [GoodDigest.htPos, posPref]
    · simp [h2, h3]

open Classical in
noncomputable def Pats : MemoPR → Nat → Finset (List (Nat × Nat))
  | _, 0 => {[]}
  | m, n + 1 => (Blocks.filter (okB m)).biUnion
      (fun b => (Pats (memoB m b) n).map ⟨List.cons b, List.cons_injective⟩)

theorem mem_Pats_cons {m : MemoPR} {n : Nat} {b : Nat × Nat} {β : List (Nat × Nat)} :
    b :: β ∈ Pats m (n + 1) ↔ b ∈ Blocks ∧ okB m b ∧ β ∈ Pats (memoB m b) n := by
  classical
  simp only [Pats, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
    List.cons.injEq]
  exact ⟨fun ⟨_, ⟨hb', hok⟩, _, hβ', h1, h2⟩ => by subst h1 h2; exact ⟨hb', hok, hβ'⟩,
    fun ⟨hb, hok, hβ⟩ => ⟨b, ⟨hb, hok⟩, β, hβ, rfl, rfl⟩⟩

theorem Pats_props : ∀ (n : Nat) (m : MemoPR) (β : List (Nat × Nat)), β ∈ Pats m n →
    β.length = n ∧ ∀ b ∈ β, b ∈ Blocks := by
  intro n
  induction n with
  | zero =>
    intro m β hβ; simp only [Pats, Finset.mem_singleton] at hβ; subst hβ; simp
  | succ n ih =>
    intro m β hβ
    cases β with
    | nil =>
      simp only [Pats, Finset.mem_biUnion, Finset.mem_map] at hβ
      obtain ⟨_, _, _, _, h⟩ := hβ; exact absurd h (List.cons_ne_nil _ _)
    | cons b β =>
      rw [mem_Pats_cons] at hβ
      obtain ⟨hlen, hall⟩ := ih _ β hβ.2.2
      refine ⟨by simp [hlen], fun b' hb' => ?_⟩
      rcases List.mem_cons.mp hb' with rfl | h
      · exact hβ.1
      · exact hall b' h

open Classical in
theorem sum_Pats_succ (m : MemoPR) (n : Nat) (f : List (Nat × Nat) → ENNReal) :
    ∑ β ∈ Pats m (n + 1), f β = ∑ b ∈ Blocks.filter (okB m), ∑ β ∈ Pats (memoB m b) n, f (b :: β) := by
  classical
  rw [Pats, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_map _ _ _
  · intro b1 _ b2 _ hne
    simp only [Function.onFun]; rw [Finset.disjoint_left]
    intro β h1 h2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
    exact hne (List.cons.inj h).1.symm

/-- Fresh-layer weight `≥ HT_INST · qq l` (`HT_INST · 2^(-htPrBits l)` rounded up, with room for the skip-cap term). -/
def freshLayerWt : Nat → Nat
  | 0 => 759601
  | 1 => 11869
  | 2 => 186
  | _ => 12

/-- Integer potential for `REJ_CAP = 25`:
    `759824 = 25 + 759601 + 186 + 12` (repeat weight of `≤ 25` layer-0 blocks + fresh layers `0, 2, 3`),
    `960 * j` (repeats of `j` layer-1 blocks), `11869` (fresh layer 1). -/
def Ncap : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, j => (759824 + 960 * j) * Ncap n j + 11869 * Ncap n (j + 1)

/-- Per-block failure mass under the skip rule (B): counter exhaustion of the signer decoder plus the
    `SKIP_K + 1` skipped hits before the first skip-valid hit. -/
noncomputable def qq (l : Nat) : ENNReal :=
  ((2 : ENNReal) ^ htPrBits l)⁻¹ +
    (((N_HTX l - WotsSkip.N_SKIP l : Nat) : ENNReal) / (WotsSkip.N_SKIP l : ENNReal)) ^ (WotsSkip.SKIP_K + 1)

theorem qq_eq_ofReal (l : Nat) :
    qq l = ENNReal.ofReal (((2 : ℝ) ^ htPrBits l)⁻¹ +
      (((N_HTX l - WotsSkip.N_SKIP l : Nat) : ℝ) / (WotsSkip.N_SKIP l : ℝ)) ^ (WotsSkip.SKIP_K + 1)) := by
  have hN : (0 : ℝ) < (WotsSkip.N_SKIP l : ℝ) := by exact_mod_cast WotsSkip.nSkip_pos l
  have hAN : (0 : ℝ) ≤ ((N_HTX l - WotsSkip.N_SKIP l : Nat) : ℝ) / (WotsSkip.N_SKIP l : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [ENNReal.ofReal_add (by positivity) (pow_nonneg hAN _), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow hAN, ENNReal.ofReal_div_of_pos hN,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  unfold qq
  norm_num

/-- `qq l ≤ a / b` from one natural-number inequality (cross-multiplied). -/
theorem qq_le_of_nat {l a b : Nat} (hb : 0 < b)
    (h : (WotsSkip.N_SKIP l ^ (WotsSkip.SKIP_K + 1) +
          (N_HTX l - WotsSkip.N_SKIP l) ^ (WotsSkip.SKIP_K + 1) * 2 ^ htPrBits l) * b ≤
        a * (2 ^ htPrBits l * WotsSkip.N_SKIP l ^ (WotsSkip.SKIP_K + 1))) :
    qq l ≤ (a : ENNReal) / (b : ENNReal) := by
  have hN : (0 : ℝ) < (WotsSkip.N_SKIP l : ℝ) := by exact_mod_cast WotsSkip.nSkip_pos l
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [qq_eq_ofReal, ← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_natCast b,
    ← ENNReal.ofReal_div_of_pos hbR]
  apply ENNReal.ofReal_le_ofReal
  have hR : ((WotsSkip.N_SKIP l ^ (WotsSkip.SKIP_K + 1) +
          (N_HTX l - WotsSkip.N_SKIP l) ^ (WotsSkip.SKIP_K + 1) * 2 ^ htPrBits l) * b : Nat) ≤
        ((a * (2 ^ htPrBits l * WotsSkip.N_SKIP l ^ (WotsSkip.SKIP_K + 1)) : Nat) : ℝ) := by
    exact_mod_cast h
  push_cast at hR
  set N : ℝ := (WotsSkip.N_SKIP l : ℝ)
  set A : ℝ := ((N_HTX l - WotsSkip.N_SKIP l : Nat) : ℝ)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ htPrBits l := by positivity
  have hx : ((2 : ℝ) ^ htPrBits l)⁻¹ + (A / N) ^ (WotsSkip.SKIP_K + 1) =
      (N ^ (WotsSkip.SKIP_K + 1) + A ^ (WotsSkip.SKIP_K + 1) * 2 ^ htPrBits l) /
        (2 ^ htPrBits l * N ^ (WotsSkip.SKIP_K + 1)) := by
    rw [div_pow]
    field_simp
  rw [hx, div_le_div_iff₀ (by positivity) hbR]
  linarith

noncomputable def qpow : Finset (Nat × Nat) → List (Nat × Nat) → ENNReal
  | _, [] => 1
  | D, b :: β => (if b ∈ D then 1 else qq b.1) * qpow (insert b D) β

theorem qpow_eq : ∀ (β : List (Nat × Nat)) (D : Finset (Nat × Nat)),
    qpow D β = ∏ b ∈ β.toFinset \ D, qq b.1 := by
  intro β
  induction β with
  | nil => intro D; simp [qpow]
  | cons b β ih =>
    intro D
    rw [qpow, ih, List.toFinset_cons]
    by_cases hb : b ∈ D
    · rw [if_pos hb, one_mul, Finset.insert_eq_of_mem hb, Finset.insert_sdiff_of_mem _ hb]
    · have hset : insert b β.toFinset \ D = insert b (β.toFinset \ insert b D) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; by_cases hxb : x = b <;> simp [hxb, hb]
      rw [if_neg hb, hset, Finset.prod_insert (by simp)]

def WD (D : Finset (Nat × Nat)) : Nat := ∑ b ∈ D.filter (fun b => b.1 < 2), bw b

theorem WD_insert {D : Finset (Nat × Nat)} {b : Nat × Nat} (hb : b ∉ D) :
    WD (insert b D) = WD D + (if b.1 < 2 then bw b else 0) := by
  unfold WD; rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by rw [Finset.mem_filter]; tauto)]; ring
  · rw [add_zero]

theorem sum_Blocks (g : Nat → ENNReal) :
    ∑ b ∈ Blocks, g b.1 = ∑ l ∈ Finset.range D_LAYERS, (nL l : ENNReal) * g l := by
  unfold Blocks
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun l hl => ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hle : nL l ≤ HT_INST := by
    have h1 := Finset.mem_range.mp hl
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at h1; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hfil : (Finset.range HT_INST).filter (fun x => x < nL l) = Finset.range (nL l) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfil, Finset.card_range]

theorem pos_qq_le {l : Nat} (hl : l < D_LAYERS) :
    (HT_INST : ENNReal) * qq l ≤ (freshLayerWt l : ENNReal) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  have hq : qq l ≤ (freshLayerWt l : ENNReal) / (HT_INST : ENNReal) := by
    apply qq_le_of_nat (by decide)
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [WotsSkip.nSkip_eq_0]; decide +kernel
    · rw [WotsSkip.nSkip_eq_1]; decide +kernel
    · rw [WotsSkip.nSkip_eq_2]; decide +kernel
    · rw [WotsSkip.nSkip_eq_3]; decide +kernel
  have hH : (HT_INST : ENNReal) ≠ 0 := by simp [HT_INST]
  have hH' : (HT_INST : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc (HT_INST : ENNReal) * qq l ≤ (HT_INST : ENNReal) * ((freshLayerWt l : ENNReal) / (HT_INST : ENNReal)) :=
        mul_le_mul' le_rfl hq
    _ = (freshLayerWt l : ENNReal) := ENNReal.mul_div_cancel hH hH'

theorem nL_bwL_qq_le {l : Nat} (hl : l < D_LAYERS) :
    (nL l : ENNReal) * (bwL l : ENNReal) * qq l ≤ (freshLayerWt l : ENNReal) := by
  rw [← Nat.cast_mul, nL_mul_bwL hl]
  exact pos_qq_le hl

open Classical in
theorem patsum_le : ∀ (n : Nat) (m : MemoPR) (D : Finset (Nat × Nat)) (j : Nat),
    (∀ b ∈ D, b.1 = 2 → b.2 ∈ m.b2) → (∀ b ∈ D, b.1 = 3 → b.2 ∈ m.b3) → (∀ b ∈ D, b.1 < D_LAYERS) →
    WD D + n ≤ 960 * j + 26 →
    ∑ β ∈ Pats m n, (β.map (fun b => (bw b : ENNReal))).prod * qpow D β ≤ (Ncap n j : ENNReal) := by
  intro n
  induction n with
  | zero => intro m D j _ _ _ _; simp [Pats, qpow, Ncap]
  | succ n ih =>
    intro m D j h2 h3 hL hW
    classical
    rw [sum_Pats_succ]
    let j' : Nat × Nat → Nat := fun b => if b ∉ D ∧ b.1 = 1 then j + 1 else j
    have hb : ∀ b ∈ Blocks.filter (okB m),
        ∑ β ∈ Pats (memoB m b) n, ((b :: β).map (fun b => (bw b : ENNReal))).prod * qpow D (b :: β) ≤
          (bw b : ENNReal) * (if b ∈ D then 1 else qq b.1) * (Ncap n (j' b) : ENNReal) := by
      intro b hbM
      have hbB : b ∈ Blocks := (Finset.mem_filter.mp hbM).1
      have hbl : b.1 < D_LAYERS := (mem_Blocks.mp hbB).1
      have h2' : ∀ x ∈ insert b D, x.1 = 2 → x.2 ∈ (memoB m b).b2 := by
        intro x hx hx2; rcases Finset.mem_insert.mp hx with rfl | hxD
        · unfold memoB; simp [hx2]
        · unfold memoB; split_ifs <;> simp [h2 x hxD hx2]
      have h3' : ∀ x ∈ insert b D, x.1 = 3 → x.2 ∈ (memoB m b).b3 := by
        intro x hx hx3; rcases Finset.mem_insert.mp hx with rfl | hxD
        · unfold memoB; simp [hx3]
        · unfold memoB; split_ifs <;> simp [h3 x hxD hx3]
      have hL' : ∀ x ∈ insert b D, x.1 < D_LAYERS := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxD
        · exact hbl
        · exact hL x hxD
      have hW' : WD (insert b D) + n ≤ 960 * j' b + 26 := by
        by_cases hbD : b ∈ D
        · rw [Finset.insert_eq_of_mem hbD]
          have : j' b = j := if_neg (fun h => h.1 hbD)
          rw [this]; omega
        · rw [WD_insert hbD]
          by_cases h0 : b.1 = 0
          · have : j' b = j := if_neg (fun h => by omega)
            have hbw : bw b = 1 := by unfold bw; rw [h0]; rfl
            rw [this, if_pos (by omega), hbw]; omega
          · by_cases h1 : b.1 = 1
            · have : j' b = j + 1 := if_pos ⟨hbD, h1⟩
              have hbw : bw b = 960 := by unfold bw; rw [h1]; rfl
              rw [this, if_pos (by omega), hbw]; omega
            · have : j' b = j := if_neg (fun h => h1 h.2)
              rw [this, if_neg (by omega)]; omega
      have hih := ih (memoB m b) (insert b D) (j' b) h2' h3' hL' hW'
      calc ∑ β ∈ Pats (memoB m b) n, ((b :: β).map (fun b => (bw b : ENNReal))).prod * qpow D (b :: β)
          = (bw b : ENNReal) * (if b ∈ D then 1 else qq b.1) *
              ∑ β ∈ Pats (memoB m b) n, (β.map (fun b => (bw b : ENNReal))).prod * qpow (insert b D) β := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            simp only [List.map_cons, List.prod_cons, qpow]; ring
        _ ≤ (bw b : ENNReal) * (if b ∈ D then 1 else qq b.1) * (Ncap n (j' b) : ENNReal) :=
            mul_le_mul' le_rfl hih
    refine (Finset.sum_le_sum hb).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Blocks.filter (okB m)) (fun b => b ∈ D)]
    have hrep : ∑ b ∈ (Blocks.filter (okB m)).filter (fun b => b ∈ D),
        (bw b : ENNReal) * (if b ∈ D then 1 else qq b.1) * (Ncap n (j' b) : ENNReal) ≤
          ((960 * j + 25 : Nat) : ENNReal) * (Ncap n j : ENNReal) := by
      have hsub : (Blocks.filter (okB m)).filter (fun b => b ∈ D) ⊆ D.filter (fun b => b.1 < 2) := by
        intro b hb
        obtain ⟨hbM, hbD⟩ := Finset.mem_filter.mp hb
        obtain ⟨hok2, hok3⟩ := (Finset.mem_filter.mp hbM).2
        refine Finset.mem_filter.mpr ⟨hbD, ?_⟩
        by_contra hge
        have hl4 := hL b hbD
        have hcases : b.1 = 2 ∨ b.1 = 3 := by unfold D_LAYERS at hl4; omega
        rcases hcases with h | h
        · exact hok2 h (h2 b hbD h)
        · exact hok3 h (h3 b hbD h)
      calc ∑ b ∈ (Blocks.filter (okB m)).filter (fun b => b ∈ D),
            (bw b : ENNReal) * (if b ∈ D then 1 else qq b.1) * (Ncap n (j' b) : ENNReal)
          = ∑ b ∈ (Blocks.filter (okB m)).filter (fun b => b ∈ D), (bw b : ENNReal) * (Ncap n j : ENNReal) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hbD : b ∈ D := (Finset.mem_filter.mp hb).2
            have : j' b = j := if_neg (fun h => h.1 hbD)
            rw [if_pos hbD, mul_one, this]
        _ ≤ ∑ b ∈ D.filter (fun b => b.1 < 2), (bw b : ENNReal) * (Ncap n j : ENNReal) :=
            Finset.sum_le_sum_of_subset hsub
        _ = (WD D : ENNReal) * (Ncap n j : ENNReal) := by rw [← Finset.sum_mul, WD, Nat.cast_sum]
        _ ≤ ((960 * j + 25 : Nat) : ENNReal) * (Ncap n j : ENNReal) := by
            gcongr; exact_mod_cast (show WD D ≤ 960 * j + 25 by omega)
    have hfresh : ∑ b ∈ (Blocks.filter (okB m)).filter (fun b => ¬ b ∈ D),
        (bw b : ENNReal) * (if b ∈ D then 1 else qq b.1) * (Ncap n (j' b) : ENNReal) ≤
          ∑ b ∈ Blocks, (bwL b.1 : ENNReal) * qq b.1 * (Ncap n (if b.1 = 1 then j + 1 else j) : ENNReal) := by
      calc ∑ b ∈ (Blocks.filter (okB m)).filter (fun b => ¬ b ∈ D),
            (bw b : ENNReal) * (if b ∈ D then 1 else qq b.1) * (Ncap n (j' b) : ENNReal)
          = ∑ b ∈ (Blocks.filter (okB m)).filter (fun b => ¬ b ∈ D),
              (bwL b.1 : ENNReal) * qq b.1 * (Ncap n (if b.1 = 1 then j + 1 else j) : ENNReal) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hbD : b ∉ D := (Finset.mem_filter.mp hb).2
            have : j' b = if b.1 = 1 then j + 1 else j := by
              by_cases h1 : b.1 = 1
              · rw [if_pos h1]; exact if_pos ⟨hbD, h1⟩
              · rw [if_neg h1]; exact if_neg (fun h => h1 h.2)
            rw [if_neg hbD, this]; rfl
        _ ≤ _ := Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hBl : ∑ b ∈ Blocks, (bwL b.1 : ENNReal) * qq b.1 *
        (Ncap n (if b.1 = 1 then j + 1 else j) : ENNReal) ≤
          759601 * (Ncap n j : ENNReal) + 11869 * (Ncap n (j + 1) : ENNReal) +
          186 * (Ncap n j : ENNReal) + 12 * (Ncap n j : ENNReal) := by
      rw [sum_Blocks (fun l => (bwL l : ENNReal) * qq l * (Ncap n (if l = 1 then j + 1 else j) : ENNReal))]
      calc ∑ l ∈ Finset.range D_LAYERS, (nL l : ENNReal) * ((bwL l : ENNReal) * qq l *
            (Ncap n (if l = 1 then j + 1 else j) : ENNReal))
          ≤ ∑ l ∈ Finset.range D_LAYERS, (freshLayerWt l : ENNReal) *
              (Ncap n (if l = 1 then j + 1 else j) : ENNReal) := by
            apply Finset.sum_le_sum; intro l hl
            rw [← mul_assoc, ← mul_assoc]
            exact mul_le_mul' (nL_bwL_qq_le (Finset.mem_range.mp hl)) le_rfl
        _ = _ := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, D_LAYERS, freshLayerWt]
            norm_num
    calc _ ≤ ((960 * j + 25 : Nat) : ENNReal) * (Ncap n j : ENNReal) +
          (759601 * (Ncap n j : ENNReal) + 11869 * (Ncap n (j + 1) : ENNReal) +
           186 * (Ncap n j : ENNReal) + 12 * (Ncap n j : ENNReal)) := add_le_add hrep (hfresh.trans hBl)
      _ = (Ncap (n + 1) j : ENNReal) := by simp only [Ncap]; push_cast; ring

attribute [irreducible] Pats Blocks

/-! ### 7. Unified `nL l / 32` Numeric Tails (`conc_tail32`, `cap_tail32`, `msg_tail32`) -/

private theorem pow_le_three_pow_mul_factorial : ∀ k : Nat, (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_le_three_pow_mul_factorial k
    have hstep : ((k + 1 : Nat) : ℝ) ^ (k + 1) ≤ (3 : ℝ) * ((k + 1 : Nat) : ℝ) * (k : ℝ) ^ k := by
      cases k with
      | zero => norm_num
      | succ m =>
        have hm : (0 : ℝ) < (m + 1 : Nat) := by positivity
        have h1 : ((m + 1 + 1 : Nat) : ℝ) / ((m + 1 : Nat) : ℝ) = 1 + 1 / ((m + 1 : Nat) : ℝ) := by
          push_cast; field_simp
        have hexp : (1 + 1 / ((m + 1 : Nat) : ℝ)) ^ (m + 1) ≤ Real.exp 1 := by
          calc (1 + 1 / ((m + 1 : Nat) : ℝ)) ^ (m + 1)
              ≤ (Real.exp (1 / ((m + 1 : Nat) : ℝ))) ^ (m + 1) :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((m + 1 : Nat) : ℝ))]) _
            _ = Real.exp (((m + 1 : Nat) : ℝ) * (1 / ((m + 1 : Nat) : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by congr 1; field_simp
        have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have hrat : (((m + 1 + 1 : Nat) : ℝ) / ((m + 1 : Nat) : ℝ)) ^ (m + 1) ≤ 3 := by
          rw [h1]; exact hexp.trans he3
        rw [div_pow, div_le_iff₀ (pow_pos hm _)] at hrat
        rw [pow_succ']
        have := mul_le_mul_of_nonneg_left hrat (show (0 : ℝ) ≤ ((m + 1 + 1 : Nat) : ℝ) by positivity)
        linarith
    calc ((k + 1 : Nat) : ℝ) ^ (k + 1)
        ≤ 3 * ((k + 1 : Nat) : ℝ) * (k : ℝ) ^ k := hstep
      _ ≤ 3 * ((k + 1 : Nat) : ℝ) * ((3 : ℝ) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (3 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; ring

theorem choose_div32_le (n : Nat) (h32 : n ≤ 33 * (n / 32)) :
    (n.choose (n / 32) : ℝ) ≤ (2 : ℝ) ^ (7 * (n / 32)) := by
  set k := n / 32 with hk
  have h1 : (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : n.choose k * k.factorial ≤ n ^ k := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact_mod_cast hnat
  have hst := pow_le_three_pow_mul_factorial k
  have h2 : (n.choose k : ℝ) * ((k : ℝ) ^ k) ≤ (3 : ℝ) ^ k * ((n : ℝ) ^ k) := by
    calc (n.choose k : ℝ) * (k : ℝ) ^ k
        ≤ (n.choose k : ℝ) * ((3 : ℝ) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)
      _ = (3 : ℝ) ^ k * ((n.choose k : ℝ) * (k.factorial : ℝ)) := by ring
      _ ≤ (3 : ℝ) ^ k * (n : ℝ) ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)
  by_cases hk0 : k = 0
  · rw [hk0]; simp
  · have hkpos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) k
    have hn : (n : ℝ) ≤ 33 * (k : ℝ) := by exact_mod_cast h32
    have hup := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn k) (show 0 ≤ (3 : ℝ) ^ k by positivity)
    have h3 : (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (99 : ℝ) ^ k * (k : ℝ) ^ k := by
      calc _ ≤ (3 : ℝ) ^ k * (33 * (k : ℝ)) ^ k := h2.trans hup
        _ = ((3 : ℝ) * 33) ^ k * (k : ℝ) ^ k := by rw [mul_pow, mul_pow]; ring
        _ = (99 : ℝ) ^ k * (k : ℝ) ^ k := by norm_num
    have h4 : (n.choose k : ℝ) ≤ (99 : ℝ) ^ k := le_of_mul_le_mul_right h3 hkpos
    calc (n.choose k : ℝ) ≤ (99 : ℝ) ^ k := h4
      _ ≤ (128 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = ((2 : ℝ) ^ 7) ^ k := by norm_num
      _ = (2 : ℝ) ^ (7 * k) := by rw [← pow_mul]

theorem nL_floor32_bounds {l : Nat} (hl : l < D_LAYERS) :
    nL l ≤ 33 * (nL l / 32) ∧ 7 < htPrBits l ∧ 299 ≤ (htPrBits l - 7) * (nL l / 32) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem failMass_decodeHWotsTarget_zero_ofReal (l : Nat) :
    failMass (decodeHWotsTarget l 0) = ENNReal.ofReal (((2 ^ 144 - N_ACC l : Nat) : ℝ) / 2 ^ 144) := by
  rw [failMass_decodeHWotsTarget_zero, ENNReal.ofReal_div_of_pos (by positivity)]
  simp [ENNReal.ofReal_natCast, ENNReal.ofReal_pow]

theorem fm_pow_le_qq {l : Nat} (hl : l < D_LAYERS) :
    failMass (decodeHWotsTarget l 0) ^ htMaxCtr l ≤ qq l := by
  rw [failMass_decodeHWotsTarget_zero_ofReal, ← ENNReal.ofReal_pow (by positivity)]
  refine (ENNReal.ofReal_le_ofReal (ht_range_fail l hl)).trans ?_
  unfold qq
  refine le_trans (le_of_eq ?_) le_self_add
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
  simp [ENNReal.inv_pow]

/-- Per-layer exponent with `qq l ≤ 2^-qqExp l` (`htPrBits l - 1` on every layer; the skip-cap term
    `((N_HTX - N_SKIP)/N_SKIP)^7 ≈ 2^-88.2` is far below `2^-htPrBits l`). -/
def qqExp : Nat → Nat
  | 0 => 17
  | 1 => 23
  | 2 => 29
  | _ => 33

theorem qq_le_qqExp {l : Nat} (hl : l < D_LAYERS) : qq l ≤ ((2 : ENNReal) ^ qqExp l)⁻¹ := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  have h := qq_le_of_nat (l := l) (a := 1) (b := 2 ^ qqExp l) (by positivity) (by
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [WotsSkip.nSkip_eq_0]; decide +kernel
    · rw [WotsSkip.nSkip_eq_1]; decide +kernel
    · rw [WotsSkip.nSkip_eq_2]; decide +kernel
    · rw [WotsSkip.nSkip_eq_3]; decide +kernel)
  simpa [one_div] using h

theorem nL_dvd32_qq {l : Nat} (hl : l < D_LAYERS) :
    nL l ≤ 33 * (nL l / 32) ∧ 7 < qqExp l ∧ 299 ≤ (qqExp l - 7) * (nL l / 32) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem conc_tail32 {l : Nat} (hl : l < D_LAYERS) :
    ((nL l).choose (nL l / 32) : ENNReal) * qq l ^ (nL l / 32) ≤ ENNReal.ofReal ((1 / 2) ^ 299) := by
  obtain ⟨h32, h7, h299⟩ := nL_dvd32_qq hl
  set k := nL l / 32 with hk
  have hchR := choose_div32_le (nL l) h32
  have hch : (nL l).choose k ≤ 2 ^ (7 * k) := by exact_mod_cast hchR
  have hchE : ((nL l).choose k : ENNReal) ≤ (2 : ENNReal) ^ (7 * k) := by exact_mod_cast hch
  have hR : ENNReal.ofReal ((1 / 2) ^ 299) = ((2 : ENNReal) ^ 299)⁻¹ := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [ENNReal.inv_pow]
  rw [hR]
  have hsplit : qqExp l * k = 7 * k + (qqExp l - 7) * k := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
  calc ((nL l).choose k : ENNReal) * qq l ^ k
      ≤ (2 : ENNReal) ^ (7 * k) * (((2 : ENNReal) ^ qqExp l)⁻¹) ^ k :=
        mul_le_mul' hchE (pow_le_pow_left₀ (by simp) (qq_le_qqExp hl) k)
    _ = ((2 : ENNReal) ^ ((qqExp l - 7) * k))⁻¹ := by
        rw [← ENNReal.inv_pow, ← pow_mul, hsplit, pow_add, ENNReal.mul_inv (by left; positivity) (by left; simp),
          ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
    _ ≤ ((2 : ENNReal) ^ 299)⁻¹ := by
        apply ENNReal.inv_le_inv.mpr
        exact pow_le_pow_right₀ (by norm_num) h299

/-- Tight cap certificate at `good ≥ 7/8 · HT_INST`: `2^256 · Ncap 26 0 / G0^26 ≤ 2^-146` (58 bits to spare). -/
theorem cap_num32 : Ncap 26 0 * 2 ^ 402 ≤ (HT_INST - HT_INST / 8) ^ 26 := by
  decide +kernel

theorem cap_tail32 :
    (2 : ENNReal) ^ 256 * ((((HT_INST - HT_INST / 8 : Nat) : ENNReal))⁻¹ ^ (REJ_CAP + 1) *
      (Ncap (REJ_CAP + 1) 0 : ENNReal)) ≤ ENNReal.ofReal ((1 / 2) ^ 146) := by
  have hN := cap_num32
  have hR : ENNReal.ofReal ((1 / 2) ^ 146) = ((2 : ENNReal) ^ 146)⁻¹ := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [ENNReal.inv_pow]
  have hNe : ((Ncap 26 0 * 2 ^ 402 : Nat) : ENNReal) ≤ (((HT_INST - HT_INST / 8) ^ 26 : Nat) : ENNReal) := by
    exact_mod_cast hN
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hNe
  generalize ((HT_INST - HT_INST / 8 : Nat) : ENNReal) = g at hNe ⊢
  rw [show REJ_CAP + 1 = 26 from rfl, ← ENNReal.inv_pow, hR, ENNReal.le_inv_iff_mul_le]
  generalize (Ncap 26 0 : ENNReal) = N at hNe ⊢
  calc (2 : ENNReal) ^ 256 * ((g ^ 26)⁻¹ * N) * 2 ^ 146
      = N * (2 ^ 256 * 2 ^ 146) * (g ^ 26)⁻¹ := by ring
    _ = N * 2 ^ 402 * (g ^ 26)⁻¹ := by rw [← pow_add]
    _ ≤ 1 := by rw [← div_eq_mul_inv]; exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hNe)

/-- No-good-trial tail: `2^256 · (1 - 7/8 · p_acc)^(2^26) ≤ 2^-150`. -/
theorem msg_tail32 :
    (2 : ENNReal) ^ 256 * ENNReal.ofReal (1 - (7 : ℝ) / 8 * ((HMSG_PASS_174 : ℝ) / HMSG_DEN_174)) ^ M_FTS ≤
      ENNReal.ofReal ((1 / 2) ^ 150) := by
  set y : ℝ := (7 : ℝ) / 8 * ((HMSG_PASS_174 : ℝ) / HMSG_DEN_174) with hy
  have hy_lb : (7 : ℝ) / (8 * 133000) ≤ y := by
    rw [hy]
    have hnat : HMSG_DEN_174 ≤ 133000 * HMSG_PASS_174 := by decide +kernel
    have hR : (HMSG_DEN_174 : ℝ) ≤ (133000 : ℝ) * (HMSG_PASS_174 : ℝ) := by
      exact_mod_cast hnat
    have hden : (0 : ℝ) < (HMSG_DEN_174 : ℝ) := by unfold HMSG_DEN_174; positivity
    have hfrac : (1 : ℝ) / 133000 ≤ (HMSG_PASS_174 : ℝ) / HMSG_DEN_174 := by
      rw [div_le_div_iff₀ (by positivity) hden]; linarith
    linarith
  have hy_ub : y ≤ 1 := by
    rw [hy]
    have hle : (HMSG_PASS_174 : ℝ) / HMSG_DEN_174 ≤ 1 :=
      (div_le_one (by unfold HMSG_DEN_174; positivity)).mpr (by exact_mod_cast hmsg_pass_le)
    linarith
  have hy0 : 0 ≤ 1 - y := by linarith
  rw [← ENNReal.ofReal_pow hy0, show (2 : ENNReal) ^ 256 = ENNReal.ofReal (2 ^ 256) by
    rw [ENNReal.ofReal_pow (by norm_num)]; simp, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hexp : (1 - y) ^ M_FTS ≤ Real.exp (-(M_FTS * y)) := by
    calc (1 - y) ^ M_FTS ≤ Real.exp (-y) ^ M_FTS :=
          pow_le_pow_left₀ hy0 (by linarith [Real.add_one_le_exp (-y)]) _
      _ = Real.exp (-(M_FTS * y)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h400 : (400 : ℝ) ≤ (M_FTS : ℝ) * ((7 : ℝ) / (8 * 133000)) := by
    unfold M_FTS; norm_num
  have hMy : (400 : ℝ) ≤ (M_FTS : ℝ) * y :=
    h400.trans (mul_le_mul_of_nonneg_left hy_lb (by positivity))
  have hl2 := Real.log_two_lt_d9
  calc (2 : ℝ) ^ 256 * (1 - y) ^ M_FTS ≤ 2 ^ 256 * Real.exp (-400) :=
        mul_le_mul_of_nonneg_left (hexp.trans (Real.exp_le_exp.mpr (by linarith))) (by positivity)
    _ = Real.exp (256 * Real.log 2 - 400) := by
        rw [Real.exp_sub, Real.exp_neg,
          show (256 : ℝ) * Real.log 2 = ((256 : Nat) : ℝ) * Real.log 2 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
        ring
    _ ≤ Real.exp (150 * Real.log (1 / 2)) := by
        apply Real.exp_le_exp.mpr; rw [one_div, Real.log_inv]; nlinarith
    _ = (1 / 2) ^ 150 := by
        rw [show (150 : ℝ) * Real.log (1 / 2) = ((150 : Nat) : ℝ) * Real.log (1 / 2) by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]

set_option exponentiation.threshold 2000 in
theorem total_cap_tail :
    (D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 299) + ENNReal.ofReal ((1 / 2) ^ 146) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) := by
  have h4 : (D_LAYERS : ENNReal) = ENNReal.ofReal 4 := by unfold D_LAYERS; simp
  rw [h4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

set_option exponentiation.threshold 2000 in
theorem total_comp_tail :
    (D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 299) + ENNReal.ofReal ((1 / 2) ^ 150) +
      ENNReal.ofReal ((1 / 2) ^ 146) ≤ FAILURE := by
  have h4 : (D_LAYERS : ENNReal) = ENNReal.ofReal 4 := by unfold D_LAYERS; simp
  rw [h4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hF : FAILURE = ENNReal.ofReal ((1 / 2) ^ 128) := by
    rw [FAILURE, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [ENNReal.inv_pow]
  rw [hF]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end ShrincsGolfCandidate.M167_2832.Budgets
