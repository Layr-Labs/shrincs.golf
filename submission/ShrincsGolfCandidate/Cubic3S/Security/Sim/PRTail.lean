import ShrincsGolfCandidate.Cubic3S.Security.Sim.PRScheme
import ShrincsGolfCandidate.Lib.FiniteTable
import ShrincsGolfCandidate.Lib.DetachedGameR97

/-!
# Cubic3S Track S3: Path-Rejection Tail, Survivor Count, & Digest Law (`Sim/PRTail.lean`)

Port of `Bgs4/Ext2899/Ext16b/PRTail2899.lean` onto `Cubic3S` (`PR_BITS = 36`, all-layer `L0..L3`,
`k_fail = [51, 16, 9, 6]`, `surv_frac ≥ 0.989550721`, concentration tail `≤ 4 · 2^-172 = 2^-170`):
1. Exact conditional counting (`splitFn`, `card_filter_forall_mem`, `card_split_count`) on a uniform
   table split into `H_wots` (`TAG_H_WOTS`) vs non-`H_wots` coordinates.
2. `prob_failCount_fixedKey` and `prTailHyp_cubic3S`:
   `Pr[k ≤ failCount (Fω D ω) l] ≤ C(prLeaves l, k) · 2^{-36·k}`.
3. Good-key concentration (`GoodKey F ↔ ∀ l, failCount F l < kFail l`):
   - `prob_not_goodKey_le`: `Pr[¬ GoodKey (Fω D ω)] ≤ 4 · 2^-172` (`≤ 2^-170`);
   - `card_survivors_of_goodKey`: `GoodKey F → 127502639566 ≤ (survivors F).card`
     (`127502639566 / 128849018880 = 0.989550721...`, exact 4-layer `surv_frac`).
4. Exact 4-word `H_msg` constant-fiber counting (`card_decodeHMsg_filter` via `Codebook.hmsgAcceptEquiv`),
   `prDigest S` (uniform position on `S` × independent uniform `FtsBody`), `trialPR_law`, and
   loop-shape-invariant `trialLoop_law` / `prLoop_law` + `prmPR`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Sim

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Lib.FiniteTable (tableDraw extend tableSampler)
open ShrincsGolfCandidate.Lib.BudgetsInfra (card_bitVec_any)
open scoped ENNReal BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

attribute [local irreducible] survivors

/-! ### 1. Generic Counting on a Uniform Table Split into Two Parts -/

section Count

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- Split a function on `I` into its restrictions to `π` and to `¬π`. -/
def splitFn (π : I → Prop) [DecidablePred π] : (I → V) ≃ ({i // π i} → V) × ({i // ¬ π i} → V) where
  toFun g := (fun a => g a.1, fun b => g b.1)
  invFun p i := if hi : π i then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  left_inv g := by
    funext i
    by_cases hi : π i
    · simp only [dif_pos hi]
    · simp only [dif_neg hi]
  right_inv p := by
    obtain ⟨p1, p2⟩ := p
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · show (if hi : π a.1 then p1 ⟨a.1, hi⟩ else p2 ⟨a.1, hi⟩) = p1 a
      rw [dif_pos a.2]
    · show (if hi : π b.1 then p1 ⟨b.1, hi⟩ else p2 ⟨b.1, hi⟩) = p2 b
      rw [dif_neg b.2]

/-- Functions `W → V` constrained to a set `B` on a finite set `A0` of coordinates. -/
theorem card_filter_forall_mem {W : Type} [Fintype W] [DecidableEq W] (A0 : Finset W) (B : Finset V) :
    (Finset.univ.filter fun f : W → V => ∀ a ∈ A0, f a ∈ B).card * Fintype.card V ^ A0.card =
      B.card ^ A0.card * Fintype.card V ^ Fintype.card W := by
  have hpi : (Finset.univ.filter fun f : W → V => ∀ a ∈ A0, f a ∈ B) =
      Fintype.piFinset fun a => if a ∈ A0 then B else Finset.univ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro H a
      split_ifs with ha
      · exact H a ha
      · exact Finset.mem_univ _
    · intro H a ha
      have := H a
      rwa [if_pos ha] at this
  have hcardA : (Finset.univ.filter fun a : W => a ∈ A0) = A0 := by
    ext a; simp
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W)) (fun a => a ∈ A0)
  rw [hcardA, Finset.card_univ] at hsplit
  have hfun : (fun a : W => (if a ∈ A0 then B else (Finset.univ : Finset V)).card) =
      fun a => if a ∈ A0 then B.card else Fintype.card V := by
    funext a; split_ifs <;> simp
  rw [hpi, Fintype.card_piFinset, hfun, Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcardA]
  rw [mul_assoc, ← pow_add]
  congr 2
  omega

/-- Conditional count: if `A g ⊆ {π}` depends only on `¬π` coordinates and has card `m`,
    then `#{g | ∀ a ∈ A g, g a ∈ B} · |V|^m = |I → V| · |B|^m`. -/
theorem card_split_count (π : I → Prop) [DecidablePred π] [Inhabited V]
    (A : (I → V) → Finset {i // π i}) (B : Finset V) (m : ℕ)
    (hA : ∀ g g' : I → V, (∀ i, ¬ π i → g i = g' i) → A g = A g')
    (hm : ∀ g, (A g).card = m) :
    (Finset.univ.filter fun g : I → V => ∀ a ∈ A g, g a.1 ∈ B).card * Fintype.card V ^ m =
      Fintype.card (I → V) * B.card ^ m := by
  set e := splitFn (V := V) π with he
  have h1 : (Finset.univ.filter fun g : I → V => ∀ a ∈ A g, g a.1 ∈ B).card =
      (Finset.univ.filter fun p : ({i // π i} → V) × ({i // ¬ π i} → V) =>
        ∀ a ∈ A (e.symm p), (e.symm p) a.1 ∈ B).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv fun g => by simp)
  have h2 : (Finset.univ.filter fun p : ({i // π i} → V) × ({i // ¬ π i} → V) =>
        ∀ a ∈ A (e.symm p), (e.symm p) a.1 ∈ B).card =
      ∑ gN : {i // ¬ π i} → V, (Finset.univ.filter fun gW : {i // π i} → V =>
        ∀ a ∈ A (e.symm (gW, gN)), (e.symm (gW, gN)) a.1 ∈ B).card := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun gN _ => ?_
    rw [Finset.card_filter]
  have h3 : ∀ (gN : {i // ¬ π i} → V) (gW : {i // π i} → V),
      (∀ a ∈ A (e.symm (gW, gN)), (e.symm (gW, gN)) a.1 ∈ B) ↔
        (∀ a ∈ A (e.symm (default, gN)), gW a ∈ B) := by
    intro gN gW
    have hAeq : A (e.symm (gW, gN)) = A (e.symm (default, gN)) := by
      refine hA _ _ fun i hi => ?_
      show (if h : π i then gW ⟨i, h⟩ else gN ⟨i, h⟩) =
        (if h : π i then (default : {i // π i} → V) ⟨i, h⟩ else gN ⟨i, h⟩)
      rw [dif_neg hi, dif_neg hi]
    rw [hAeq]
    refine forall₂_congr fun a _ => ?_
    show (if h : π a.1 then gW ⟨a.1, h⟩ else gN ⟨a.1, h⟩) ∈ B ↔ gW a ∈ B
    rw [dif_pos a.2]
  have h4 : ∀ gN : {i // ¬ π i} → V,
      (Finset.univ.filter fun gW : {i // π i} → V =>
        ∀ a ∈ A (e.symm (gW, gN)), (e.symm (gW, gN)) a.1 ∈ B).card * Fintype.card V ^ m =
      B.card ^ m * Fintype.card V ^ Fintype.card {i // π i} := by
    intro gN
    have hf : (Finset.univ.filter fun gW : {i // π i} → V =>
        ∀ a ∈ A (e.symm (gW, gN)), (e.symm (gW, gN)) a.1 ∈ B) =
        Finset.univ.filter fun gW : {i // π i} → V => ∀ a ∈ A (e.symm (default, gN)), gW a ∈ B :=
      Finset.filter_congr fun gW _ => h3 gN gW
    rw [hf, ← hm (e.symm (default, gN))]
    exact card_filter_forall_mem _ B
  rw [h1, h2, Finset.sum_mul, Finset.sum_congr rfl fun gN _ => h4 gN, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Fintype.card_fun, Fintype.card_fun]
  have hIW : Fintype.card {i // π i} + Fintype.card {i // ¬ π i} = Fintype.card I := by
    rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl π)
  rw [← hIW, pow_add]
  ring

end Count

/-! ### 2. Real Game Key/Oracle Law & `PRTailHyp` (`PR_BITS = 36`) -/

/-- The key/oracle law of the real game on finite domain `D`. -/
noncomputable def keyOracleDraw (D : Finset Query) : ProbComp (SecretKey × (D → BitVec 256)) := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  let g ← tableDraw D
  pure (sk, g)

/-- Per-leaf failure indicator for a fixed oracle `h` and `skSeed`. -/
noncomputable def FX (h : Hash) (skSeed : BitVec 128) : Fin D_LAYERS → ℕ → Bool := fun l x => by
  classical exact decide (leafFail h skSeed l.val x)

theorem FX_eq_true (h : Hash) (skSeed : BitVec 128) (l : Fin D_LAYERS) (x : ℕ) :
    FX h skSeed l x = true ↔ leafFail h skSeed l.val x := by
  unfold FX; simp only [decide_eq_true_eq]

theorem FX_eq_false (h : Hash) (skSeed : BitVec 128) (l : Fin D_LAYERS) (x : ℕ) :
    FX h skSeed l x = false ↔ ¬ leafFail h skSeed l.val x := by
  unfold FX; simp only [decide_eq_false_iff_not]

/-- `F ω` for `ω = (sk, g)` under the eager table `extend D ∅ g`. -/
noncomputable def Fω (D : Finset Query) (ω : SecretKey × (D → BitVec 256)) : Fin D_LAYERS → ℕ → Bool :=
  FX (extend D ∅ ω.2) (skSeedOf ω.1)

/-- `D` contains every HT counter-search query the signer can ever make (any node values). -/
def CoversWots (D : Finset Query) : Prop :=
  ∀ (l : Fin D_LAYERS) (x c : ℕ) (lt rt : Node), x < prLeaves l → c < htRadix l.val →
    wireHWots l.val (x / 2 ^ htHeight l.val) (x % 2 ^ htHeight l.val) c lt rt ∈ D

/-- All HT counter-search queries (finite since `Node = BitVec 129`). -/
noncomputable def wotsDom : Finset Query := by
  classical
  exact Finset.univ.biUnion fun l : Fin D_LAYERS =>
    (Finset.range (prLeaves l) ×ˢ Finset.range (htRadix l.val)).biUnion fun xc =>
      (Finset.univ : Finset (Node × Node)).image fun p =>
        wireHWots l.val (xc.1 / 2 ^ htHeight l.val) (xc.1 % 2 ^ htHeight l.val) xc.2 p.1 p.2

theorem coversWots_union (D : Finset Query) : CoversWots (D ∪ wotsDom) := by
  classical
  intro l x c lt rt hx hc
  refine Finset.mem_union_right _ ?_
  unfold wotsDom
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_range,
    Finset.mem_image, Prod.exists]
  exact ⟨l, x, c, ⟨hx, hc⟩, lt, rt, rfl⟩

theorem extend_empty_apply (D : Finset Query) (g : D → BitVec 256) (q : Query) :
    extend D ∅ g q = if hq : q ∈ D then g ⟨q, hq⟩ else 0 := rfl

theorem extend_agree_t01 (D : Finset Query) {g g' : D → BitVec 256}
    (hgg : ∀ a : D, ¬ queryTag a.1 = TAG_H_WOTS → g a = g' a) :
    ∀ q, T01 q → extend D ∅ g q = extend D ∅ g' q := by
  intro q hq
  rw [extend_empty_apply, extend_empty_apply]
  by_cases hD : q ∈ D
  · rw [dif_pos hD, dif_pos hD]; exact hgg ⟨q, hD⟩ (t01_ne_wots hq)
  · rw [dif_neg hD, dif_neg hD]

/-- The `TAG_H_WOTS` coordinates of `D`. -/
abbrev WotsCoord (D : Finset Query) := {a : D // queryTag a.1 = TAG_H_WOTS}

theorem wQ_mem {D : Finset Query} (hD : CoversWots D) (h : Hash) (s : BitVec 128) (l : Fin D_LAYERS)
    {x c : ℕ} (hx : x < prLeaves l) (hc : c < htRadix l.val) : wQ h s l.val x c ∈ D :=
  hD l x c _ _ hx hc

noncomputable def searchPt (D : Finset Query) (hD : CoversWots D) (s : BitVec 128) (l : Fin D_LAYERS)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (prLeaves l)) (g : D → BitVec 256)
    (xc : {xc // xc ∈ S ×ˢ Finset.range (htRadix l.val)}) : WotsCoord D :=
  ⟨⟨wQ (extend D ∅ g) s l.val xc.1.1 xc.1.2,
    wQ_mem hD _ s l (Finset.mem_range.mp (hS (Finset.mem_product.mp xc.2).1))
      (Finset.mem_range.mp (Finset.mem_product.mp xc.2).2)⟩, queryTag_wQ _ _ _ _ _⟩

noncomputable def searchSet (D : Finset Query) (hD : CoversWots D) (s : BitVec 128) (l : Fin D_LAYERS)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (prLeaves l)) (g : D → BitVec 256) : Finset (WotsCoord D) :=
  (S ×ˢ Finset.range (htRadix l.val)).attach.image (searchPt D hD s l S hS g)

theorem card_searchSet (D : Finset Query) (hD : CoversWots D) (s : BitVec 128) (l : Fin D_LAYERS)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (prLeaves l)) (g : D → BitVec 256) :
    (searchSet D hD s l S hS g).card = S.card * htRadix l.val := by
  unfold searchSet
  rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_product, Finset.card_range]
  intro xc1 xc2 heq
  have h1 := congrArg (fun a : WotsCoord D => a.1.1) heq
  change wQ (extend D ∅ g) s l.val xc1.1.1 xc1.1.2 = wQ (extend D ∅ g) s l.val xc2.1.1 xc2.1.2 at h1
  have hm1 := Finset.mem_product.mp xc1.2
  have hm2 := Finset.mem_product.mp xc2.2
  have hx1 := lt_trans (Finset.mem_range.mp (hS hm1.1)) (prLeaves_lt l)
  have hx2 := lt_trans (Finset.mem_range.mp (hS hm2.1)) (prLeaves_lt l)
  have hc1 := lt_trans (Finset.mem_range.mp hm1.2) (htRadix_lt l)
  have hc2 := lt_trans (Finset.mem_range.mp hm2.2) (htRadix_lt l)
  obtain ⟨ex, ec⟩ := wQ_inj l.isLt hx1 hx2 hc1 hc2 h1
  exact Subtype.ext (Prod.ext ex ec)

theorem searchSet_congr (D : Finset Query) (hD : CoversWots D) (s : BitVec 128) (l : Fin D_LAYERS)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (prLeaves l)) (g g' : D → BitVec 256)
    (hgg : ∀ a : D, ¬ queryTag a.1 = TAG_H_WOTS → g a = g' a) :
    searchSet D hD s l S hS g = searchSet D hD s l S hS g' := by
  have hh := extend_agree_t01 D hgg
  have hpt : searchPt D hD s l S hS g = searchPt D hD s l S hS g' :=
    funext fun xc => Subtype.ext (Subtype.ext (wQ_congr hh s l.val xc.1.1 xc.1.2))
  unfold searchSet
  rw [hpt]

def rejSet (l : ℕ) : Finset (BitVec 256) := Finset.univ.filter fun a => decodeHWots l a = none

theorem allFail_iff (D : Finset Query) (hD : CoversWots D) (s : BitVec 128) (l : Fin D_LAYERS)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (prLeaves l)) (g : D → BitVec 256) :
    (∀ x ∈ S, FX (extend D ∅ g) s l x = true) ↔ ∀ a ∈ searchSet D hD s l S hS g, g a.1 ∈ rejSet l.val := by
  constructor
  · intro H a ha
    unfold searchSet at ha
    obtain ⟨xc, _, rfl⟩ := Finset.mem_image.mp ha
    have hm := Finset.mem_product.mp xc.2
    have hfail := (FX_eq_true _ _ _ _).mp (H _ hm.1) xc.1.2 (Finset.mem_range.mp hm.2)
    have hq : wQ (extend D ∅ g) s l.val xc.1.1 xc.1.2 ∈ D :=
      wQ_mem hD _ s l (Finset.mem_range.mp (hS hm.1)) (Finset.mem_range.mp hm.2)
    rw [extend_empty_apply D g (wQ (extend D ∅ g) s l.val xc.1.1 xc.1.2), dif_pos hq] at hfail
    simp only [rejSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hfail
  · intro H x hx
    rw [FX_eq_true]
    intro c hc
    have hmem : ((x, c) : ℕ × ℕ) ∈ S ×ˢ Finset.range (htRadix l.val) :=
      Finset.mem_product.mpr ⟨hx, Finset.mem_range.mpr hc⟩
    have ha := H _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨(x, c), hmem⟩))
    simp only [rejSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hq : wQ (extend D ∅ g) s l.val x c ∈ D := wQ_mem hD _ s l (Finset.mem_range.mp (hS hx)) hc
    rw [extend_empty_apply D g (wQ (extend D ∅ g) s l.val x c), dif_pos hq]
    exact ha

theorem card_allFail (D : Finset Query) (hD : CoversWots D) (s : BitVec 128) (l : Fin D_LAYERS)
    (S : Finset ℕ) (hS : S ⊆ Finset.range (prLeaves l)) :
    (Finset.univ.filter fun g : D → BitVec 256 => ∀ x ∈ S, FX (extend D ∅ g) s l x = true).card *
        (2 ^ 256) ^ (S.card * htRadix l.val) =
      Fintype.card (D → BitVec 256) * rejCount l.val ^ (S.card * htRadix l.val) := by
  have hf : (Finset.univ.filter fun g : D → BitVec 256 => ∀ x ∈ S, FX (extend D ∅ g) s l x = true) =
      Finset.univ.filter fun g : D → BitVec 256 => ∀ a ∈ searchSet D hD s l S hS g, g a.1 ∈ rejSet l.val :=
    Finset.filter_congr fun g _ => allFail_iff D hD s l S hS g
  have hrej : (rejSet l.val).card = rejCount l.val := card_decodeHWots_none l.val l.isLt
  have hV : Fintype.card (BitVec 256) = 2 ^ 256 := card_bitVec_any 256
  rw [hf, ← hrej, ← hV]
  exact card_split_count (fun a : D => queryTag a.1 = TAG_H_WOTS) (searchSet D hD s l S hS) (rejSet l.val)
    (S.card * htRadix l.val) (fun g g' hgg => searchSet_congr D hD s l S hS g g' hgg)
    (fun g => card_searchSet D hD s l S hS g)

theorem card_failCount_le (D : Finset Query) (s : BitVec 128) (l : Fin D_LAYERS) (k : ℕ) :
    (Finset.univ.filter fun g : D → BitVec 256 => k ≤ failCount (FX (extend D ∅ g) s) l).card ≤
      ∑ S ∈ (Finset.range (prLeaves l)).powersetCard k,
        (Finset.univ.filter fun g : D → BitVec 256 => ∀ x ∈ S, FX (extend D ∅ g) s l x = true).card := by
  classical
  refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
  intro g hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
  unfold failCount at hg
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hg
  rw [Finset.mem_biUnion]
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro x hx
  exact (Finset.mem_filter.mp (hSsub hx)).2

theorem probEvent_tableDraw (D : Finset Query) (E : (D → BitVec 256) → Prop) [DecidablePred E] :
    Pr[E | tableDraw D] = ENNReal.ofReal
      (((Finset.univ.filter E).card : ℝ) / (Fintype.card (D → BitVec 256) : ℝ)) := by
  have hN : (0 : ℝ) < (Fintype.card (D → BitVec 256) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  unfold tableDraw
  exact probEvent_uniformSample _ E

/-- **Per-layer tail for a fixed key (`PR_BITS = 36`).** -/
theorem prob_failCount_fixedKey (D : Finset Query) (hD : CoversWots D) (s : BitVec 128)
    (l : Fin D_LAYERS) (k : ℕ) :
    Pr[fun g => k ≤ failCount (FX (extend D ∅ g) s) l | tableDraw D] ≤
      ENNReal.ofReal (((prLeaves l).choose k : ℝ) * (((2 : ℝ) ^ PR_BITS)⁻¹) ^ k) := by
  rw [probEvent_tableDraw]
  refine ENNReal.ofReal_le_ofReal ?_
  set N : ℕ := Fintype.card (D → BitVec 256) with hNdef
  set R : ℕ := htRadix l.val with hR
  set q : ℝ := (rejCount l.val : ℝ) / 2 ^ 256 with hq
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos
  have hS : ∀ S ∈ (Finset.range (prLeaves l)).powersetCard k,
      (((Finset.univ.filter fun g : D → BitVec 256 => ∀ x ∈ S,
          FX (extend D ∅ g) s l x = true).card : ℕ) : ℝ) = (N : ℝ) * q ^ (k * R) := by
    intro S hSm
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hSm
    have hc := card_allFail D hD s l S hsub
    rw [hcard] at hc
    have hcR : ((((Finset.univ.filter fun g : D → BitVec 256 => ∀ x ∈ S,
          FX (extend D ∅ g) s l x = true).card : ℕ) : ℝ) * ((2 : ℝ) ^ 256) ^ (k * R)) =
        (N : ℝ) * (rejCount l.val : ℝ) ^ (k * R) := by exact_mod_cast hc
    have h2 : ((2 : ℝ) ^ 256) ^ (k * R) ≠ 0 := by positivity
    rw [hq, div_pow, ← mul_div_assoc, eq_div_iff h2]
    exact hcR
  have hsum := card_failCount_le D s l k
  have hsumR : (((Finset.univ.filter fun g : D → BitVec 256 =>
      k ≤ failCount (FX (extend D ∅ g) s) l).card : ℕ) : ℝ) ≤
      ∑ S ∈ (Finset.range (prLeaves l)).powersetCard k, (N : ℝ) * q ^ (k * R) := by
    rw [← Finset.sum_congr rfl hS]
    exact_mod_cast hsum
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul] at hsumR
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hqR : q ^ R ≤ ((2 : ℝ) ^ PR_BITS)⁻¹ := rej_ratio_pow_le l.val l.isLt
  have hpow : q ^ (k * R) ≤ (((2 : ℝ) ^ PR_BITS)⁻¹) ^ k := by
    rw [mul_comm k R, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hq0 R) hqR k
  rw [div_le_iff₀ hNpos]
  calc _ ≤ ((prLeaves l).choose k : ℝ) * ((N : ℝ) * q ^ (k * R)) := hsumR
    _ = ((prLeaves l).choose k : ℝ) * q ^ (k * R) * N := by ring
    _ ≤ ((prLeaves l).choose k : ℝ) * (((2 : ℝ) ^ PR_BITS)⁻¹) ^ k * N := by gcongr

/-- **Key-averaged `PRTailHyp` for `Cubic3S`** (`PR_BITS = 36`, all 4 layers). -/
theorem prTailHyp_cubic3S (D : Finset Query) (hD : CoversWots D) (l : Fin D_LAYERS) (k : ℕ) :
    Pr[fun ω => k ≤ failCount (Fω D ω) l | keyOracleDraw D] ≤
      ENNReal.ofReal (((prLeaves l).choose k : ℝ) * (((2 : ℝ) ^ PR_BITS)⁻¹) ^ k) := by
  unfold keyOracleDraw
  rw [probEvent_bind_eq_tsum]
  set B := ENNReal.ofReal (((prLeaves l).choose k : ℝ) * (((2 : ℝ) ^ PR_BITS)⁻¹) ^ k)
  have hinner : ∀ sk : SecretKey,
      Pr[fun ω => k ≤ failCount (Fω D ω) l | tableDraw D >>= fun g => pure (sk, g)] ≤ B := by
    intro sk
    rw [bind_pure_comp, probEvent_map]
    exact prob_failCount_fixedKey D hD (skSeedOf sk) l k
  calc _ ≤ ∑' sk, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] * B :=
        ENNReal.tsum_le_tsum fun sk => by gcongr; exact hinner sk
    _ = (∑' sk, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)]) * B := ENNReal.tsum_mul_right
    _ ≤ 1 * B := by gcongr; exact tsum_probOutput_le_one
    _ = B := one_mul _

/-! ### 3. Good-Key Concentration Event (`k_fail = [51, 16, 9, 6]`, `surv_frac ≥ 0.989550721`) -/

/-- Good-key concentration event across all 4 HT layers (`k_fail = [51, 16, 9, 6]`). -/
def GoodKey (F : Fin D_LAYERS → ℕ → Bool) : Prop :=
  ∀ l : Fin D_LAYERS, failCount F l < kFail l

/-- Exact integer certificate for `n^k * 2^172 ≤ k! * 2^(36*k)` at `k_fail = [51, 16, 9, 6]`. -/
theorem conc_nat_bound (l : Fin D_LAYERS) :
    (prLeaves l) ^ (kFail l) * 2 ^ 172 ≤ (kFail l).factorial * 2 ^ (PR_BITS * kFail l) := by
  fin_cases l <;> decide +kernel

/-- Each layer's concentration tail is `≤ 2^-172`. -/
theorem conc_layer_bound (l : Fin D_LAYERS) :
    ((prLeaves l).choose (kFail l) : ℝ) * (((2 : ℝ) ^ PR_BITS)⁻¹) ^ (kFail l) ≤ ((2 : ℝ) ^ 172)⁻¹ := by
  have hch : (prLeaves l).choose (kFail l) * (kFail l).factorial ≤ (prLeaves l) ^ (kFail l) := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have hnat : (prLeaves l).choose (kFail l) * 2 ^ 172 ≤ 2 ^ (PR_BITS * kFail l) := by
    have hfpos : 0 < (kFail l).factorial := Nat.factorial_pos _
    have hmul := Nat.mul_le_mul_right (2 ^ 172) hch
    have h2 : (prLeaves l).choose (kFail l) * (kFail l).factorial * 2 ^ 172 ≤
        (kFail l).factorial * 2 ^ (PR_BITS * kFail l) :=
      hmul.trans (conc_nat_bound l)
    have h3 : (kFail l).factorial * ((prLeaves l).choose (kFail l) * 2 ^ 172) ≤
        (kFail l).factorial * 2 ^ (PR_BITS * kFail l) := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm] using h2
    exact Nat.le_of_mul_le_mul_left h3 hfpos
  have hR : (((prLeaves l).choose (kFail l) * 2 ^ 172 : ℕ) : ℝ) ≤
      ((2 ^ (PR_BITS * kFail l) : ℕ) : ℝ) := by exact_mod_cast hnat
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
  rw [inv_pow, ← pow_mul]
  have hp1 : (0 : ℝ) < (2 : ℝ) ^ (PR_BITS * kFail l) := by positivity
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ 172 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp1]
  calc ((prLeaves l).choose (kFail l) : ℝ)
      = (((prLeaves l).choose (kFail l) : ℝ) * (2 : ℝ) ^ 172) * ((2 : ℝ) ^ 172)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hp2.ne', mul_one]
    _ ≤ (2 : ℝ) ^ (PR_BITS * kFail l) * ((2 : ℝ) ^ 172)⁻¹ :=
        mul_le_mul_of_nonneg_right hR (by positivity)
    _ = ((2 : ℝ) ^ 172)⁻¹ * (2 : ℝ) ^ (PR_BITS * kFail l) := mul_comm _ _

/-- Key-averaged failure probability of `GoodKey`: `Pr[¬ GoodKey] ≤ 4 · 2^-172 = 2^-170`. -/
theorem prob_not_goodKey_le (D : Finset Query) (hD : CoversWots D) :
    Pr[fun ω => ¬ GoodKey (Fω D ω) | keyOracleDraw D] ≤
      ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) := by
  have hsub : ∀ ω, ¬ GoodKey (Fω D ω) → ∃ l : Fin D_LAYERS, kFail l ≤ failCount (Fω D ω) l := by
    intro ω hng
    unfold GoodKey at hng
    push Not at hng
    exact hng
  have hunion : Pr[fun ω => ¬ GoodKey (Fω D ω) | keyOracleDraw D] ≤
      ∑ l : Fin D_LAYERS, Pr[fun ω => kFail l ≤ failCount (Fω D ω) l | keyOracleDraw D] := by
    calc Pr[fun ω => ¬ GoodKey (Fω D ω) | keyOracleDraw D]
        ≤ Pr[fun ω => ∃ l : Fin D_LAYERS, kFail l ≤ failCount (Fω D ω) l | keyOracleDraw D] :=
          probEvent_mono fun ω _ h => hsub ω h
      _ ≤ ∑ l : Fin D_LAYERS, Pr[fun ω => kFail l ≤ failCount (Fω D ω) l | keyOracleDraw D] := by
          rw [probEvent_eq_tsum_ite, Finset.sum_congr rfl fun l _ => probEvent_eq_tsum_ite _ _]
          rw [tsum_fintype, Finset.sum_congr rfl fun l _ => tsum_fintype _, Finset.sum_comm]
          refine Finset.sum_le_sum fun ω _ => ?_
          split_ifs with h
          · rcases h with ⟨l, hl⟩
            calc Pr[= ω | keyOracleDraw D]
                = if kFail l ≤ failCount (Fω D ω) l then Pr[= ω | keyOracleDraw D] else 0 := by
                  rw [if_pos hl]
              _ ≤ ∑ l' : Fin D_LAYERS,
                    if kFail l' ≤ failCount (Fω D ω) l' then Pr[= ω | keyOracleDraw D] else 0 :=
                  Finset.single_le_sum
                    (f := fun l' : Fin D_LAYERS =>
                      if kFail l' ≤ failCount (Fω D ω) l' then Pr[= ω | keyOracleDraw D] else 0)
                    (fun _ _ => zero_le) (Finset.mem_univ l)
          · exact zero_le
  calc Pr[fun ω => ¬ GoodKey (Fω D ω) | keyOracleDraw D]
      ≤ ∑ l : Fin D_LAYERS, Pr[fun ω => kFail l ≤ failCount (Fω D ω) l | keyOracleDraw D] := hunion
    _ ≤ ∑ l : Fin D_LAYERS, ENNReal.ofReal (((2 : ℝ) ^ 172)⁻¹) :=
        Finset.sum_le_sum fun l _ =>
          (prTailHyp_cubic3S D hD l (kFail l)).trans (ENNReal.ofReal_le_ofReal (conc_layer_bound l))
    _ = ENNReal.ofReal (4 * ((2 : ℝ) ^ 172)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by norm_num)]
        simp [D_LAYERS]

/-- Exact minimum survivor count under `GoodKey`: `127,502,639,566 / 128,849,018,880 ≈ 0.989550721`. -/
def MIN_SURVIVORS : ℕ := 127502639566

theorem card_prefix_class_fin (l : Fin D_LAYERS) (x : ℕ) :
    (Finset.univ.filter fun pos : Fin HT_INST => pos.val / 2 ^ htBitOffset l.val = x).card ≤
      2 ^ htBitOffset l.val := by
  let f : {pos : Fin HT_INST // pos.val / 2 ^ htBitOffset l.val = x} → Fin (2 ^ htBitOffset l.val) :=
    fun p => ⟨p.1.val % 2 ^ htBitOffset l.val, Nat.mod_lt _ (by positivity)⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hmod : a.1.val % 2 ^ htBitOffset l.val = b.1.val % 2 ^ htBitOffset l.val :=
      congrArg Fin.val hab
    have hdiv : a.1.val / 2 ^ htBitOffset l.val = b.1.val / 2 ^ htBitOffset l.val :=
      a.2.trans b.2.symm
    apply Subtype.ext; apply Fin.ext
    rw [← Nat.div_add_mod a.1.val (2 ^ htBitOffset l.val),
        ← Nat.div_add_mod b.1.val (2 ^ htBitOffset l.val), hdiv, hmod]
  calc (Finset.univ.filter fun pos : Fin HT_INST => pos.val / 2 ^ htBitOffset l.val = x).card
      = Fintype.card {pos : Fin HT_INST // pos.val / 2 ^ htBitOffset l.val = x} :=
        (Fintype.card_subtype _).symm
    _ ≤ Fintype.card (Fin (2 ^ htBitOffset l.val)) := Fintype.card_le_of_injective f hinj
    _ = 2 ^ htBitOffset l.val := Fintype.card_fin _

/-- Under `GoodKey F`, at least `MIN_SURVIVORS = 127,502,639,566` (`≥ 0.989550721 · HT_INST`) positions survive. -/
theorem card_survivors_of_goodKey {F : Fin D_LAYERS → ℕ → Bool} (hG : GoodKey F) :
    MIN_SURVIVORS ≤ (survivors F).card := by
  classical
  have hbad_layer : ∀ l : Fin D_LAYERS,
      (Finset.univ.filter fun pos : Fin HT_INST => F l (pos.val / 2 ^ htBitOffset l.val) = true).card ≤
        (kFail l - 1) * 2 ^ htBitOffset l.val := by
    intro l
    have hsub : (Finset.univ.filter fun pos : Fin HT_INST => F l (pos.val / 2 ^ htBitOffset l.val) = true) ⊆
        ((Finset.range (prLeaves l)).filter fun x => F l x = true).biUnion
          (fun x => Finset.univ.filter fun pos : Fin HT_INST => pos.val / 2 ^ htBitOffset l.val = x) := by
      intro pos hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpos
      rw [Finset.mem_biUnion]
      refine ⟨pos.val / 2 ^ htBitOffset l.val, ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (div_htBitOffset_lt_prLeaves l pos.isLt), hpos⟩
    have hc1 := (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le_card_mul _ _ _ fun x _ => card_prefix_class_fin l x)
    have hlt : failCount F l ≤ kFail l - 1 := Nat.le_sub_one_of_lt (hG l)
    exact hc1.trans (Nat.mul_le_mul_right _ hlt)
  have hbad_all : (Finset.univ.filter fun pos : Fin HT_INST =>
      ∃ l : Fin D_LAYERS, F l (pos.val / 2 ^ htBitOffset l.val) = true).card ≤
      ∑ l : Fin D_LAYERS, (kFail l - 1) * 2 ^ htBitOffset l.val := by
    have hsub : (Finset.univ.filter fun pos : Fin HT_INST =>
        ∃ l : Fin D_LAYERS, F l (pos.val / 2 ^ htBitOffset l.val) = true) ⊆
        Finset.univ.biUnion fun l : Fin D_LAYERS =>
          Finset.univ.filter fun pos : Fin HT_INST => F l (pos.val / 2 ^ htBitOffset l.val) = true := by
      intro pos hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpos
      obtain ⟨l, hl⟩ := hpos
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, by simp [hl]⟩
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun l _ => hbad_layer l))
  have hsum_val : (∑ l : Fin D_LAYERS, (kFail l - 1) * 2 ^ htBitOffset l.val) = 1346379314 := by decide
  rw [hsum_val] at hbad_all
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin HT_INST)))
    (fun pos => ∀ l : Fin D_LAYERS, F l (pos.val / 2 ^ htBitOffset l.val) = false)
  have hnot_eq : (Finset.univ.filter fun pos : Fin HT_INST =>
      ¬ ∀ l : Fin D_LAYERS, F l (pos.val / 2 ^ htBitOffset l.val) = false) =
      Finset.univ.filter fun pos : Fin HT_INST =>
        ∃ l : Fin D_LAYERS, F l (pos.val / 2 ^ htBitOffset l.val) = true := by
    ext pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, Bool.eq_false_iff, not_not]
  rw [hnot_eq, Finset.card_univ, Fintype.card_fin] at hsplit
  have hsum_le : HT_INST ≤ (survivors F).card + 1346379314 := by
    refine hsplit.symm.le.trans ?_
    apply Nat.add_le_add
    · refine Finset.card_le_card fun pos hpos => ?_
      unfold survivors
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hpos
    · refine le_trans (Finset.card_le_card fun pos hpos => ?_) hbad_all
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hpos
  unfold HT_INST at hsum_le
  unfold MIN_SURVIVORS
  omega

/-! ### 4. Exact 4-Word `H_msg` Constant-Fiber Law (`prDigest`, `trialPR_law`, `trialLoop_law`) -/

/-- The position-independent body of an `HMsgOut` digest. -/
abbrev FtsBody := BitVec PATH_BITS × (Fin R_MID → Fin N_MID) × Fin N_TERM

def hmsgBodyCard : ℕ := 2 ^ PATH_BITS * N_MID ^ R_MID * N_TERM

def hmsgMult : ℕ := T_GATE * Q2_HMSG * Q3_HMSG

theorem card_ftsBody : Fintype.card FtsBody = hmsgBodyCard := by
  simp only [FtsBody, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bitVec,
    hmsgBodyCard]
  ring

theorem card_hmsgFiber : Fintype.card HMsgFiber = hmsgMult := by
  simp only [HMsgFiber, Fintype.card_prod, Fintype.card_fin, hmsgMult]
  ring

/-- `HMsgOut ≃ Fin HT_INST × FtsBody`. -/
def hmsgSplitEquiv : HMsgOut ≃ Fin HT_INST × FtsBody where
  toFun gd := (gd.pos, (gd.path53, gd.midRanks, gd.termRank))
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

/-- Exact constant-fiber preimage count for `decodeHMsg`:
    `#{a | decodeHMsg a = some gd ∧ P gd} = hmsgMult · #{gd | P gd}`. -/
theorem card_decodeHMsg_filter (P : HMsgOut → Prop) [DecidablePred P] :
    (Finset.univ.filter fun a : BitVec 256 => ∃ gd, decodeHMsg a = some gd ∧ P gd).card =
      hmsgMult * (Finset.univ.filter P).card := by
  classical
  have h1 : (Finset.univ.filter fun a : BitVec 256 => ∃ gd, decodeHMsg a = some gd ∧ P gd).card =
      Fintype.card {a : {x : BitVec 256 // (decodeHMsg x).isSome} // P (hmsgAcceptEquiv a).1} := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun a =>
          ⟨⟨a.1, by
              obtain ⟨gd, hgd, _⟩ := a.2
              rw [hgd]; rfl⟩, by
              obtain ⟨gd, hgd, hP⟩ := a.2
              have hfst : decodeHMsg a.1 = some (hmsgAcceptEquiv ⟨a.1, by rw [hgd]; rfl⟩).1 :=
                hmsgAcceptEquiv_fst ⟨a.1, by rw [hgd]; rfl⟩
              have heq : gd = (hmsgAcceptEquiv ⟨a.1, by rw [hgd]; rfl⟩).1 :=
                Option.some.inj (hgd.symm.trans hfst)
              exact heq ▸ hP⟩
        invFun := fun a =>
          ⟨a.1.1, ⟨(hmsgAcceptEquiv a.1).1, hmsgAcceptEquiv_fst a.1, a.2⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  rw [h1]
  have h2 : Fintype.card {a : {x : BitVec 256 // (decodeHMsg x).isSome} // P (hmsgAcceptEquiv a).1} =
      Fintype.card {p : HMsgOut × HMsgFiber // P p.1} :=
    Fintype.card_congr (hmsgAcceptEquiv.subtypeEquiv fun _ => Iff.rfl)
  rw [h2, Fintype.card_subtype]
  have hprod : (Finset.univ.filter fun p : HMsgOut × HMsgFiber => P p.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset HMsgFiber) := by
    ext p; simp
  rw [hprod, Finset.card_product, Finset.card_univ, card_hmsgFiber, mul_comm]

private instance : Nonempty FtsBody :=
  ⟨(0, fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩)⟩

private instance : Nonempty HMsgOut :=
  ⟨hmsgSplitEquiv.symm (⟨0, by decide⟩, (0, fun _ => ⟨0, by decide⟩, ⟨0, by decide⟩))⟩

/-- Uniform sample over `FtsBody`. -/
noncomputable def sampleFtsBody : ProbComp FtsBody :=
  @uniformSample FtsBody (SampleableType.ofFintype FtsBody)

/-- Uniform sample over `HMsgOut`. -/
noncomputable def sampleHMsgOut : ProbComp HMsgOut :=
  @uniformSample HMsgOut (SampleableType.ofFintype HMsgOut)

/-- Accepted-digest law under path rejection: uniform position on `S`, independent uniform `FtsBody`. -/
noncomputable def prDigest (S : Finset (Fin HT_INST)) : ProbComp HMsgOut :=
  if hS : S.Nonempty then
    have : Nonempty {p // p ∈ S} := hS.elim fun x hx => ⟨⟨x, hx⟩⟩
    (fun x : {p // p ∈ S} × FtsBody => hmsgSplitEquiv.symm (x.1.1, x.2)) <$>
      (do
        let p ← @uniformSample {p // p ∈ S} (SampleableType.ofFintype {p // p ∈ S})
        let b ← sampleFtsBody
        pure (p, b))
  else sampleHMsgOut

attribute [irreducible] prDigest

/-- One `H_msg` trial under path rejection: accepts iff `decodeHMsg` accepts and `gd.pos ∈ survivors`. -/
noncomputable def trialPR (h : Hash) (skSeed : BitVec 128) (a : BitVec 256) : Option HMsgOut :=
  match decodeHMsg a with
  | none => none
  | some gd => if gd.pos ∈ survivors (FX h skSeed) then some gd else none

/-- Per-trial acceptance coin under path rejection. -/
noncomputable def accPR (h : Hash) (skSeed : BitVec 128) : ProbComp Bool :=
  (fun a => (trialPR h skSeed a).isSome) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))

theorem probOutput_prDigest_mem {S : Finset (Fin HT_INST)} {gd : HMsgOut} (hgd : gd.pos ∈ S) :
    Pr[= gd | prDigest S] = ((S.card : ℝ≥0∞))⁻¹ * (hmsgBodyCard : ℝ≥0∞)⁻¹ := by
  have hS : S.Nonempty := ⟨_, hgd⟩
  have : Nonempty {p // p ∈ S} := ⟨⟨_, hgd⟩⟩
  unfold prDigest
  rw [dif_pos hS]
  have hinj : Function.Injective (fun x : {p // p ∈ S} × FtsBody => hmsgSplitEquiv.symm (x.1.1, x.2)) := by
    intro x y hxy
    have h1 := hmsgSplitEquiv.symm.injective hxy
    rcases Prod.mk.inj h1 with ⟨hp, hb⟩
    exact Prod.ext (Subtype.ext hp) hb
  have hgd' : gd = (fun x : {p // p ∈ S} × FtsBody => hmsgSplitEquiv.symm (x.1.1, x.2))
      (⟨gd.pos, hgd⟩, (hmsgSplitEquiv gd).2) := by
    show gd = hmsgSplitEquiv.symm (hmsgSplitEquiv gd)
    exact (hmsgSplitEquiv.symm_apply_apply gd).symm
  rw [hgd', probOutput_map_injective _ hinj]
  have hmul : Pr[= (⟨gd.pos, hgd⟩, (hmsgSplitEquiv gd).2) |
      (do let p ← @uniformSample {p // p ∈ S} (SampleableType.ofFintype {p // p ∈ S})
          let b ← sampleFtsBody
          pure (p, b))] =
      Pr[= (⟨gd.pos, hgd⟩ : {p // p ∈ S}) | @uniformSample {p // p ∈ S} (SampleableType.ofFintype {p // p ∈ S})] *
        Pr[= (hmsgSplitEquiv gd).2 | sampleFtsBody] := by
    simp
  rw [hmul, @probOutput_uniformSample {p // p ∈ S} (SampleableType.ofFintype {p // p ∈ S}) _,
      Fintype.card_coe, sampleFtsBody,
      @probOutput_uniformSample FtsBody (SampleableType.ofFintype FtsBody) _, card_ftsBody]

theorem probOutput_prDigest_not_mem {S : Finset (Fin HT_INST)} (hS : S.Nonempty) {gd : HMsgOut}
    (hgd : gd.pos ∉ S) : Pr[= gd | prDigest S] = 0 := by
  classical
  unfold prDigest
  rw [dif_pos hS, probOutput_map_eq_tsum_ite]
  refine ENNReal.tsum_eq_zero.mpr fun x => ?_
  rw [if_neg]
  intro hx
  apply hgd
  rw [hx]
  exact x.1.2

theorem card_surviving_hmsgOut (S : Finset (Fin HT_INST)) :
    (Finset.univ.filter fun gd : HMsgOut => gd.pos ∈ S).card = S.card * hmsgBodyCard := by
  have heq : Fintype.card {x : HMsgOut // x.pos ∈ S} =
      Fintype.card {x : Fin HT_INST × FtsBody // x.1 ∈ S} :=
    Fintype.card_congr (hmsgSplitEquiv.subtypeEquiv fun _ => Iff.rfl)
  rw [← Fintype.card_subtype, heq, Fintype.card_subtype]
  have hp : (Finset.univ.filter fun x : Fin HT_INST × FtsBody => x.1 ∈ S) =
      S ×ˢ (Finset.univ : Finset FtsBody) := by ext x; simp
  rw [hp, Finset.card_product, Finset.card_univ, card_ftsBody]

theorem probOutput_trialPR (h : Hash) (skSeed : BitVec 128) (gd : HMsgOut) :
    Pr[= some gd | trialPR h skSeed <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((hmsgMult * (if gd.pos ∈ survivors (FX h skSeed) then 1 else 0) : ℕ) : ℝ≥0∞) /
        ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
  classical
  rw [← probEvent_eq_eq_probOutput, probEvent_map, probEvent_uniformSample, card_bitVec_any]
  have hf : (Finset.univ.filter ((fun o => o = some gd) ∘ trialPR h skSeed)) =
      Finset.univ.filter fun a : BitVec 256 =>
        ∃ gd', decodeHMsg a = some gd' ∧ (gd' = gd ∧ gd'.pos ∈ survivors (FX h skSeed)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, trialPR]
    cases hd : decodeHMsg a with
    | none => simp
    | some g0 =>
      dsimp only
      split_ifs with hp
      · constructor
        · intro heq; cases heq; exact ⟨gd, rfl, rfl, hp⟩
        · rintro ⟨_, h1, rfl, _⟩; cases h1; rfl
      · constructor
        · intro h1; cases h1
        · rintro ⟨_, h1, _, hp'⟩; cases h1; exact hp hp'
  have hc : (Finset.univ.filter fun gd' : HMsgOut => gd' = gd ∧ gd'.pos ∈ survivors (FX h skSeed)).card =
      if gd.pos ∈ survivors (FX h skSeed) then 1 else 0 := by
    by_cases hp : gd.pos ∈ survivors (FX h skSeed)
    · rw [if_pos hp]
      have hs : (Finset.univ.filter fun gd' : HMsgOut => gd' = gd ∧ gd'.pos ∈ survivors (FX h skSeed)) = {gd} := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h1 => h1.1, fun h1 => by subst h1; exact ⟨rfl, hp⟩⟩
      rw [hs, Finset.card_singleton]
    · rw [if_neg hp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _ hg; exact hp (hg.1 ▸ hg.2)
  rw [hf, card_decodeHMsg_filter, hc]

theorem probOutput_accPR (h : Hash) (skSeed : BitVec 128) :
    Pr[= true | accPR h skSeed] =
      ((hmsgMult * ((survivors (FX h skSeed)).card * hmsgBodyCard) : ℕ) : ℝ≥0∞) /
        ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
  classical
  unfold accPR
  rw [← probEvent_eq_eq_probOutput, probEvent_map, probEvent_uniformSample, card_bitVec_any]
  have hf : (Finset.univ.filter ((fun o => o = true) ∘ fun a => (trialPR h skSeed a).isSome)) =
      Finset.univ.filter fun a : BitVec 256 =>
        ∃ gd, decodeHMsg a = some gd ∧ gd.pos ∈ survivors (FX h skSeed) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, trialPR]
    cases hd : decodeHMsg a with
    | none => simp
    | some g0 =>
      dsimp only
      split_ifs with hp
      · exact ⟨fun _ => ⟨g0, rfl, hp⟩, fun _ => rfl⟩
      · constructor
        · intro h1; simp at h1
        · rintro ⟨_, h1, hp'⟩; cases h1; exact absurd hp' hp
  rw [hf, card_decodeHMsg_filter, card_surviving_hmsgOut]

/-- **Per-trial law under path rejection**: conditioned on acceptance, the digest has law `prDigest S`. -/
theorem trialPR_law (h : Hash) (skSeed : BitVec 128) (gd : HMsgOut) :
    Pr[= some gd | trialPR h skSeed <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      Pr[= true | accPR h skSeed] * Pr[= gd | prDigest (survivors (FX h skSeed))] := by
  rw [probOutput_trialPR, probOutput_accPR]
  set S := survivors (FX h skSeed)
  by_cases hp : gd.pos ∈ S
  · rw [if_pos hp, probOutput_prDigest_mem hp]
    have hs0 : (S.card : ℝ≥0∞) ≠ 0 := by
      have : 0 < S.card := Finset.card_pos.mpr ⟨_, hp⟩
      exact_mod_cast this.ne'
    have hb0 : (hmsgBodyCard : ℝ≥0∞) ≠ 0 := by unfold hmsgBodyCard N_MID N_TERM; positivity
    have e1 : (S.card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel hs0 (ENNReal.natCast_ne_top _)
    have e2 : (hmsgBodyCard : ℝ≥0∞) * (hmsgBodyCard : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel hb0 (ENNReal.natCast_ne_top _)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_one, mul_one, div_eq_mul_inv, div_eq_mul_inv]
    calc (hmsgMult : ℝ≥0∞) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹
        = (hmsgMult : ℝ≥0∞) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ *
            (((S.card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹) * ((hmsgBodyCard : ℝ≥0∞) * (hmsgBodyCard : ℝ≥0∞)⁻¹)) := by
          rw [e1, e2, mul_one, mul_one]
      _ = (hmsgMult : ℝ≥0∞) * ((S.card : ℝ≥0∞) * (hmsgBodyCard : ℝ≥0∞)) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ *
            ((S.card : ℝ≥0∞)⁻¹ * (hmsgBodyCard : ℝ≥0∞)⁻¹) := by ring
  · rw [if_neg hp, Nat.mul_zero, Nat.cast_zero, ENNReal.zero_div]
    by_cases hS : S.Nonempty
    · rw [probOutput_prDigest_not_mem hS hp, mul_zero]
    · have hS0 : S.card = 0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hS]; rfl
      rw [hS0, Nat.zero_mul, Nat.mul_zero, Nat.cast_zero, ENNReal.zero_div, zero_mul]

/-- `base` with the path-rejection acceptance coin and digest law of `(h, skSeed)`. -/
noncomputable def prmPR {G : Type} (base : Lib.R97.Prm G HMsgOut) (h : Hash) (skSeed : BitVec 128) :
    Lib.R97.Prm G HMsgOut :=
  { base with acc := accPR h skSeed, dist := prDigest (survivors (FX h skSeed)) }

/-! ### 5. Loop-Shape-Invariant First-Acceptance Law (`trialLoop_law`, `prLoop_law`) -/

def trialStep {A X : Type} (dec : A → Option X) (rest : A → ProbComp (Option X)) (a : A) :
    ProbComp (Option X) :=
  match dec a with
  | some x => pure (some x)
  | none => rest a

def trialLoop {A X : Type} (trial : ProbComp A) (dec : A → Option X) (cont : List A → Bool) :
    ℕ → List A → ProbComp (Option X)
  | 0, _ => pure none
  | n + 1, hist => trial >>= trialStep dec (fun a =>
      if cont (a :: hist) then trialLoop trial dec cont n (a :: hist) else pure none)

theorem trialLoop_law {A X : Type} [DecidableEq X] (trial : ProbComp A) (dec : A → Option X)
    (cont : List A → Bool) (α : ℝ≥0∞) (d : X → ℝ≥0∞)
    (hfac : ∀ x, Pr[= some x | dec <$> trial] = α * d x)
    (hacc : Pr[fun o => o.isSome = true | dec <$> trial] = α) :
    ∀ n hist x, Pr[= some x | trialLoop trial dec cont n hist] =
      Pr[fun o => o.isSome = true | trialLoop trial dec cont n hist] * d x := by
  intro n
  induction n with
  | zero => intro hist x; simp [trialLoop]
  | succ n ih =>
    intro hist x
    set rest : A → ProbComp (Option X) := fun a =>
      if cont (a :: hist) then trialLoop trial dec cont n (a :: hist) else pure none with hrest
    have hrestLaw : ∀ a, Pr[= some x | rest a] = Pr[fun o => o.isSome = true | rest a] * d x := by
      intro a
      simp only [hrest]
      split_ifs
      · exact ih _ x
      · simp
    have hk1 : ∀ a, Pr[= some x | trialStep dec rest a] =
        (if dec a = some x then 1 else 0) +
          (if dec a = none then Pr[fun o => o.isSome = true | rest a] else 0) * d x := by
      intro a
      unfold trialStep
      cases hd : dec a with
      | none => simp only [reduceCtorEq, if_false, if_true, zero_add]; exact hrestLaw a
      | some y =>
        by_cases hy : y = x
        · subst hy; simp
        · simp [hy, Ne.symm hy]
    have hk2 : ∀ a, Pr[fun o => o.isSome = true | trialStep dec rest a] =
        (if (dec a).isSome = true then 1 else 0) +
          (if dec a = none then Pr[fun o => o.isSome = true | rest a] else 0) := by
      intro a
      unfold trialStep
      cases hd : dec a with
      | none => simp
      | some y => simp
    have hloop : trialLoop trial dec cont (n + 1) hist = trial >>= trialStep dec rest := rfl
    rw [hloop, probOutput_bind_eq_tsum, probEvent_bind_eq_tsum]
    simp_rw [hk1, hk2, mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_add, add_mul]
    congr 1
    · have e1 : ∑' a, Pr[= a | trial] * (if dec a = some x then 1 else 0) = Pr[= some x | dec <$> trial] := by
        rw [probOutput_map_eq_tsum_ite]
        refine tsum_congr fun a => ?_
        by_cases hd : dec a = some x
        · rw [if_pos hd, if_pos hd.symm, mul_one]
        · rw [if_neg hd, if_neg (Ne.symm hd), mul_zero]
      have e2 : ∑' a, Pr[= a | trial] * (if (dec a).isSome = true then 1 else 0) =
          Pr[fun o => o.isSome = true | dec <$> trial] := by
        rw [probEvent_map, probEvent_eq_tsum_indicator]
        refine tsum_congr fun a => ?_
        simp only [Set.indicator, Set.mem_ofPred_eq, Function.comp_apply]
        split_ifs <;> simp
      rw [e1, e2, hfac, hacc]
    · rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun a => ?_
      ring

theorem prLoop_law (h : Hash) (skSeed : BitVec 128) (cont : List (BitVec 256) → Bool) (n : ℕ)
    (hist : List (BitVec 256)) (gd : HMsgOut) :
    Pr[= some gd | trialLoop ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (trialPR h skSeed) cont n hist] =
      Pr[fun o => o.isSome = true | trialLoop ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (trialPR h skSeed) cont n hist] *
        Pr[= gd | prDigest (survivors (FX h skSeed))] := by
  refine trialLoop_law _ _ cont (Pr[= true | accPR h skSeed]) _ (fun g => trialPR_law h skSeed g) ?_ n hist gd
  unfold accPR
  rw [← probEvent_eq_eq_probOutput, probEvent_map, probEvent_map]
  rfl

end ShrincsGolfCandidate.Cubic3S.Security.Sim
