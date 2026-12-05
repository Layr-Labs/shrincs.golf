import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b.PRScheme2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b.PRLayerBound2899
import ShrincsGolfCandidate.Bgs4.Ext2899.Ext12.MaxForm2899Closure
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable

/-!
# EXT-16B · `PRTail2899`: the scheme-side hypotheses of EXT-12's `ideal_secure_2899_keyavg`

EXT-12 proved `ideal_secure_2899_keyavg σ F hPR P adv …` assuming, for the key/oracle law `σ`:

* `hPR : PRTailHyp σ F` — per layer, `Pr[k ≤ #failed leaves] ≤ C(n_l, k) · 2^{-30k}`;
* `hdist : ∀ ω, UnifDigest (P ω).dist (survivors (F ω)).card` — the signer's digest law is uniform on the surviving
  positions × an independent uniform body;
* `hacc : ∀ ω, aOf (P ω) ≤ ofReal aAcc`.

This file discharges them for the oracle distribution of the real game (EXT-13 / EXT-15B, `FiniteTable`):

  `σ = keyOracleDraw D = do sk ← $ᵗ SecretKey; g ← tableDraw D; pure (sk, g)`,  oracle `extend D ∅ g`,

for any finite domain `D` that contains every HT counter-search query (`CoversWots D`; e.g. `D ∪ wotsDom`).

**`PRTailHyp`** (`prTailHyp_2899`).  `F ω l x = FX (extend D ∅ g) (skSeedOf sk) l x` is "leaf `x` of layer `l`
exhausts its counter range" (`leafFail`, = EXT-11's `layerFails`, = the signer's own `searchLoop` returning `none`).
The proof is exact counting on the uniform table (§2):
1. split the table `g` into its `H_wots` part `gW` (tag 4) and the rest `gN` (`splitFn`);
2. **conditional on `gN`** (all non-`H_wots` answers), the merged inputs `curX` are fixed (`PRScheme2899.curX_congr`:
   they read only tag-0/1 answers), so the `k·R_l` search queries of any `k` leaves form a fixed set of `H_wots`
   inputs of size exactly `k·R_l` (`wQ_inj`: injective in `(x, c)` whatever the node values);
3. `gW` is uniform on that set, so `#{g | all k leaves fail} · 2^{256 kR} = |table| · rej_l^{kR}`
   (`card_allFail`, exact), i.e. `Pr = ((1 - p_l)^{R_l})^k ≤ 2^{-30k}` (`PRLayerBound2899.rej_ratio_pow_le`);
4. integrate out `gN` (the sum over `gN`), take the union bound over `k`-subsets, and average over `sk`.

**Survivors** (`mem_survivors_iff`): `posIdx gd ∈ survivors (FX h skSeed) ↔ PosOnly.pathOK h skSeed gd = true`, for
every `h` (EXT-6 `Scheme`, `signHtLoop`).

**`UnifDigest` / `hacc`** (§4).  `trialPR h skSeed a` is one `H_msg` trial under path rejection.  `trialPR_law`:
`Pr[trial accepts with digest gd] = Pr[accPR] · Pr[= gd | prDigest S]` where `prDigest S` is the `UnifDigest`-shaped
law on `S = survivors` (`unifDigest_prDigest`), from EXT-6's exact `sum_decodeHMsg_eq` (every digest has `HMSG_MULT`
preimages) and the survivor identification.  `trialLoop_law` shows that for **any** trial loop that draws fresh
uniform answers and stops at the first acceptance or by any history-dependent rule (the `M_FTS` cap, an
expensive-attempt cap, …) the accepted digest is distributed as `prDigest S` given success: the law does not depend on
the loop's shape and survives a loop that may fail.  `aOf_prmPR_le`: `Pr[accPR] = HMSG_MULT·|S|·2^51·5352^8/2^256
≤ aAcc`.  `prmPR base h skSeed` is `base` with `acc := accPR`, `dist := prDigest S`.

No `sorry`, `admit`, `native_decide` or `bv_decide`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (tableDraw extend tableSampler)
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899 (toGD posIdx bodyOf toGD_bodyOf toGD_inj sampleGoodDigest posEquiv)
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ2899 (BgsBody sampleBgsBody probOutput_sampleBgsBody)
open ShrincsGolfCandidate.Ext2899.RhoB3.VarDecomp (digestD)
open scoped ENNReal BigOperators

/- `survivors` filters `Finset.univ : Finset (Fin HT_INST)` (`1.1·10^11` elements): never let a defeq check unfold it. -/
attribute [local irreducible] Ext12.survivors

/-! ### 1. Generic counting on a uniform table split into two parts -/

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

/-- Functions `W → V` constrained to coordinate-dependent sets `B a` of uniform cardinality `r` on `A0`. -/
theorem card_filter_forall_mem_dep {W : Type} [Fintype W] [DecidableEq W] (A0 : Finset W)
    (B : W → Finset V) (r : ℕ) (hB : ∀ a ∈ A0, (B a).card = r) :
    (Finset.univ.filter fun f : W → V => ∀ a ∈ A0, f a ∈ B a).card * Fintype.card V ^ A0.card =
      r ^ A0.card * Fintype.card V ^ Fintype.card W := by
  have hpi : (Finset.univ.filter fun f : W → V => ∀ a ∈ A0, f a ∈ B a) =
      Fintype.piFinset fun a => if a ∈ A0 then B a else Finset.univ := by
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
  have hcardA : (Finset.univ.filter fun a : W => a ∈ A0) = A0 := by ext a; simp
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W)) (fun a => a ∈ A0)
  rw [hcardA, Finset.card_univ] at hsplit
  have hfun : (fun a : W => (if a ∈ A0 then B a else (Finset.univ : Finset V)).card) =
      fun a => if a ∈ A0 then (B a).card else Fintype.card V := by
    funext a; split_ifs <;> simp
  rw [hpi, Fintype.card_piFinset, hfun, Finset.prod_ite, hcardA,
    Finset.prod_congr rfl hB, Finset.prod_const, Finset.prod_const]
  rw [mul_assoc, ← pow_add]
  congr 2
  omega

/-- Dependent conditional count where the allowed value set `B g a` depends on `¬π` coordinates and has fixed size `r`. -/
theorem card_split_count_dep (π : I → Prop) [DecidablePred π] [Inhabited V]
    (A : (I → V) → Finset {i // π i}) (B : (I → V) → {i // π i} → Finset V) (m r : ℕ)
    (hA : ∀ g g' : I → V, (∀ i, ¬ π i → g i = g' i) → A g = A g')
    (hB : ∀ g g' : I → V, (∀ i, ¬ π i → g i = g' i) → B g = B g')
    (hm : ∀ g, (A g).card = m)
    (hr : ∀ g a, a ∈ A g → (B g a).card = r) :
    (Finset.univ.filter fun g : I → V => ∀ a ∈ A g, g a.1 ∈ B g a).card * Fintype.card V ^ m =
      Fintype.card (I → V) * r ^ m := by
  set e := splitFn (V := V) π with he
  have h1 : (Finset.univ.filter fun g : I → V => ∀ a ∈ A g, g a.1 ∈ B g a).card =
      (Finset.univ.filter fun p : ({i // π i} → V) × ({i // ¬ π i} → V) =>
        ∀ a ∈ A (e.symm p), (e.symm p) a.1 ∈ B (e.symm p) a).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv fun g => by simp)
  have h2 : (Finset.univ.filter fun p : ({i // π i} → V) × ({i // ¬ π i} → V) =>
        ∀ a ∈ A (e.symm p), (e.symm p) a.1 ∈ B (e.symm p) a).card =
      ∑ gN : {i // ¬ π i} → V, (Finset.univ.filter fun gW : {i // π i} → V =>
        ∀ a ∈ A (e.symm (gW, gN)), (e.symm (gW, gN)) a.1 ∈ B (e.symm (gW, gN)) a).card := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun gN _ => ?_
    rw [Finset.card_filter]
  have h3 : ∀ (gN : {i // ¬ π i} → V) (gW : {i // π i} → V),
      (∀ a ∈ A (e.symm (gW, gN)), (e.symm (gW, gN)) a.1 ∈ B (e.symm (gW, gN)) a) ↔
        (∀ a ∈ A (e.symm (default, gN)), gW a ∈ B (e.symm (default, gN)) a) := by
    intro gN gW
    have hneg : ∀ i, ¬ π i → (e.symm (gW, gN)) i = (e.symm (default, gN)) i := by
      intro i hi
      show (if h : π i then gW ⟨i, h⟩ else gN ⟨i, h⟩) = (if h : π i then (default : {i // π i} → V) ⟨i, h⟩ else gN ⟨i, h⟩)
      rw [dif_neg hi, dif_neg hi]
    rw [hA _ _ hneg, hB _ _ hneg]
    refine forall₂_congr fun a _ => ?_
    show (if h : π a.1 then gW ⟨a.1, h⟩ else gN ⟨a.1, h⟩) ∈ _ ↔ gW a ∈ _
    rw [dif_pos a.2]
  have h4 : ∀ gN : {i // ¬ π i} → V,
      (Finset.univ.filter fun gW : {i // π i} → V =>
        ∀ a ∈ A (e.symm (gW, gN)), (e.symm (gW, gN)) a.1 ∈ B (e.symm (gW, gN)) a).card * Fintype.card V ^ m =
      r ^ m * Fintype.card V ^ Fintype.card {i // π i} := by
    intro gN
    have hf : (Finset.univ.filter fun gW : {i // π i} → V =>
        ∀ a ∈ A (e.symm (gW, gN)), (e.symm (gW, gN)) a.1 ∈ B (e.symm (gW, gN)) a) =
        Finset.univ.filter fun gW : {i // π i} → V => ∀ a ∈ A (e.symm (default, gN)), gW a ∈ B (e.symm (default, gN)) a :=
      Finset.filter_congr fun gW _ => h3 gN gW
    rw [hf, ← hm (e.symm (default, gN))]
    exact card_filter_forall_mem_dep _ _ r (hr (e.symm (default, gN)))
  rw [h1, h2, Finset.sum_mul, Finset.sum_congr rfl fun gN _ => h4 gN, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Fintype.card_fun, Fintype.card_fun]
  have hIW : Fintype.card {i // π i} + Fintype.card {i // ¬ π i} = Fintype.card I := by
    rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl π)
  rw [← hIW, pow_add]
  ring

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

/-- **Conditional count.**  If the constrained coordinate set `A g ⊆ {π}` depends on `g` only through its `¬π`
coordinates and always has `m` elements, then `#{g | ∀ a ∈ A g, g a ∈ B} · |V|^m = |I → V| · |B|^m`. -/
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
      show (if h : π i then gW ⟨i, h⟩ else gN ⟨i, h⟩) = (if h : π i then (default : {i // π i} → V) ⟨i, h⟩ else gN ⟨i, h⟩)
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

/-! ### 2. The real game's key/oracle law and the failure indicators -/

/-- The key/oracle law of the real game (EXT-13 `sampleFullSecrets` / EXT-15B `tableDraw` form). -/
noncomputable def keyOracleDraw (D : Finset Query) : ProbComp (SecretKey × (D → BitVec 256)) := do
  let sk ← ($ᵗ SecretKey : ProbComp SecretKey)
  let g ← tableDraw D
  pure (sk, g)

/-- EXT-12's per-leaf failure indicators for a fixed oracle `h` and key seed. -/
noncomputable def FX (h : Hash) (skSeed : BitVec 128) : Fin 4 → ℕ → Bool := fun l x => by
  classical exact decide (leafFail h skSeed l.val x)

theorem FX_eq_true (h : Hash) (skSeed : BitVec 128) (l : Fin 4) (x : ℕ) :
    FX h skSeed l x = true ↔ leafFail h skSeed l.val x := by
  unfold FX; simp only [decide_eq_true_eq]

theorem FX_eq_false (h : Hash) (skSeed : BitVec 128) (l : Fin 4) (x : ℕ) :
    FX h skSeed l x = false ↔ ¬ leafFail h skSeed l.val x := by
  unfold FX; simp only [decide_eq_false_iff_not]

/-- `F ω` for `ω = (sk, g)`: the oracle is the eager table `extend D ∅ g`. -/
noncomputable def Fω (D : Finset Query) (ω : SecretKey × (D → BitVec 256)) : Fin 4 → ℕ → Bool :=
  FX (extend D ∅ ω.2) (skSeedOf ω.1)

/-- `D` contains every HT counter-search query the signer can ever make (any node values). -/
def CoversWots (D : Finset Query) : Prop :=
  ∀ (l : Fin 4) (x c : ℕ) (lt rt : Node), x < Ext12.prLeaves l → c < HT_RES_SPACE →
    wireHWots l.val (x / 2 ^ htHeight l.val) (x % 2 ^ htHeight l.val) c lt rt ∈ D

/-- All HT counter-search queries (finite: `Node = BitVec 129`). -/
noncomputable def wotsDom : Finset Query := by
  classical
  exact Finset.univ.biUnion fun l : Fin 4 =>
    (Finset.range (Ext12.prLeaves l) ×ˢ Finset.range HT_RES_SPACE).biUnion fun xc =>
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

theorem prLeaves_lt (l : Fin 4) : Ext12.prLeaves l < 2 ^ 60 := by fin_cases l <;> decide

theorem htRadix_lt (l : Fin 4) : htRadix l.val < 2 ^ 24 := by fin_cases l <;> decide

/-- The tag-4 coordinates of the table. -/
abbrev WotsCoord (D : Finset Query) := {a : D // queryTag a.1 = TAG_H_WOTS}

theorem wQ_mem {D : Finset Query} (hD : CoversWots D) (h : Hash) (s : BitVec 128) (l : Fin 4) {x c : ℕ}
    (hx : x < Ext12.prLeaves l) (hc : c < HT_RES_SPACE) : wQ h s l.val x c ∈ D :=
  hD l x c _ _ hx hc

/-- Per-subset failure count via `Budgets.card_forall_resSearchFails_le` conditional on non-`H_wots` answers. -/
theorem card_allFail_le (D : Finset Query) (hD : CoversWots D) (s : BitVec 128) (l : Fin 4) (S : Finset ℕ)
    (hS : S ⊆ Finset.range (Ext12.prLeaves l)) :
    ((Finset.univ.filter fun g : D → BitVec 256 => ∀ x ∈ S, FX (extend D ∅ g) s l x = true).card : ℝ≥0∞) ≤
      Budgets.resFailBound l.val ^ S.card * (Fintype.card (D → BitVec 256) : ℝ≥0∞) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp only [Finset.card_empty, pow_zero, one_mul]
    exact_mod_cast (Finset.card_filter_le _ _)
  set π : D → Prop := fun a => queryTag a.1 = TAG_H_WOTS
  set e := splitFn (V := BitVec 256) π
  have h1 : (Finset.univ.filter fun g : D → BitVec 256 => ∀ x ∈ S, FX (extend D ∅ g) s l x = true).card =
      ∑ gN : {a : D // ¬ π a} → BitVec 256,
        (Finset.univ.filter fun gW : WotsCoord D → BitVec 256 =>
          ∀ x ∈ S, FX (extend D ∅ (e.symm (gW, gN))) s l x = true).card := by
    have hcongr : (Finset.univ.filter fun g : D → BitVec 256 => ∀ x ∈ S, FX (extend D ∅ g) s l x = true).card =
        (Finset.univ.filter fun p : (WotsCoord D → BitVec 256) × ({a : D // ¬ π a} → BitVec 256) =>
          ∀ x ∈ S, FX (extend D ∅ (e.symm p)) s l x = true).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (e.subtypeEquiv fun g => by simp)
    rw [hcongr, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun gN _ => by rw [Finset.card_filter]
  have hfiber : ∀ gN : {a : D // ¬ π a} → BitVec 256,
      ((Finset.univ.filter fun gW : WotsCoord D → BitVec 256 =>
          ∀ x ∈ S, FX (extend D ∅ (e.symm (gW, gN))) s l x = true).card : ℝ≥0∞) ≤
        Budgets.resFailBound l.val ^ S.card * (Fintype.card (WotsCoord D → BitVec 256) : ℝ≥0∞) := by
    intro gN
    let g0 : D → BitVec 256 := e.symm (default, gN)
    let h0 : Hash := extend D ∅ g0
    have hdummy : WotsCoord D :=
      ⟨⟨wQ h0 s l.val x0 0, wQ_mem hD h0 s l (Finset.mem_range.mp (hS hx0)) (by decide)⟩, queryTag_wQ _ _ _ _ _⟩
    let qOf : ℕ → ℕ → WotsCoord D := fun x c =>
      if h : x < Ext12.prLeaves l ∧ c < HT_RES_SPACE then
        ⟨⟨wQ h0 s l.val x c, wQ_mem hD h0 s l h.1 h.2⟩, queryTag_wQ _ _ _ _ _⟩
      else hdummy
    have heqPred : ∀ gW : WotsCoord D → BitVec 256,
        (∀ x ∈ S, FX (extend D ∅ (e.symm (gW, gN))) s l x = true) ↔
        (∀ x ∈ S, Budgets.resSearchFails l.val (carryX h0 s l.val x) (htWireRadix l.val) HT_CANDS
          (htMaxCtr l.val) 0 0 (fun c => gW (qOf x c)) = true) := by
      intro gW
      have hneg : ∀ a : D, ¬ π a → e.symm (gW, gN) a = g0 a := by
        intro a ha
        show (if h : π a then gW ⟨a, h⟩ else gN ⟨a, h⟩) = (if h : π a then (default : WotsCoord D → BitVec 256) ⟨a, h⟩ else gN ⟨a, h⟩)
        rw [dif_neg ha, dif_neg ha]
      have ht01 := extend_agree_t01 D hneg
      refine forall₂_congr fun x hx => ?_
      rw [FX_eq_true]; unfold leafFail
      rw [carryX_congr ht01 s l.val x]
      have hfeq : ∀ r' j', r' < htWireRadix l.val → j' < HT_CANDS → (0 < r' ∨ (r' = 0 ∧ 0 ≤ j')) →
          extend D ∅ (e.symm (gW, gN)) (wQ (extend D ∅ (e.symm (gW, gN))) s l.val x (r' + j' * htWireRadix l.val)) =
          gW (qOf x (r' + j' * htWireRadix l.val)) := by
        intro r' j' hr' hj' _
        have hc : r' + j' * htWireRadix l.val < HT_RES_SPACE := by
          rw [htWireRadix_eq l.val] at hr' ⊢; unfold HT_RES_SPACE
          have : j' * 278528 + 278528 ≤ HT_CANDS * 278528 := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj'
          omega
        have hxlt : x < Ext12.prLeaves l := Finset.mem_range.mp (hS hx)
        rw [wQ_congr ht01 s l.val x (r' + j' * htWireRadix l.val)]
        have hmem : wQ h0 s l.val x (r' + j' * htWireRadix l.val) ∈ D := wQ_mem hD h0 s l hxlt hc
        rw [extend_empty_apply, dif_pos hmem]
        have hsym : ∀ (a : D) (ha : π a), e.symm (gW, gN) a = gW ⟨a, ha⟩ := by
          intro a ha
          show (if h : π a then gW ⟨a, h⟩ else gN ⟨a, h⟩) = gW ⟨a, ha⟩
          rw [dif_pos ha]
        rw [hsym ⟨wQ h0 s l.val x (r' + j' * htWireRadix l.val), hmem⟩ (queryTag_wQ _ _ _ _ _)]
        simp only [qOf]
        rw [dif_pos (And.intro hxlt hc)]
      rw [Budgets.resSearchFails_congr l.val _ (htWireRadix l.val) HT_CANDS (htMaxCtr l.val) 0 0 _
        (fun c => gW (qOf x c)) hfeq (by unfold HT_CANDS; omega)]
    rw [Finset.filter_congr (fun gW _ => heqPred gW), ← Fintype.card_subtype]
    have hb := Budgets.card_forall_resSearchFails_le (α := WotsCoord D) S (fun _ => l.val)
      (fun x => carryX h0 s l.val x) qOf
      (fun x _ => carryX_lt h0 s l.val x)
      (fun x hx c1 c2 hc1 hc2 heq => by
        have hc1' : c1 < HT_RES_SPACE := hc1
        have hc2' : c2 < HT_RES_SPACE := hc2
        have hR : HT_RES_SPACE < 2 ^ 24 := by unfold HT_RES_SPACE HT_CANDS; norm_num
        have hxlt := Finset.mem_range.mp (hS hx)
        simp only [qOf] at heq
        rw [dif_pos (And.intro hxlt hc1'), dif_pos (And.intro hxlt hc2')] at heq
        have hq := congrArg (fun a : WotsCoord D => a.1.1) heq
        exact (wQ_inj l.isLt (lt_trans hxlt (prLeaves_lt l)) (lt_trans hxlt (prLeaves_lt l))
          (lt_trans hc1' hR) (lt_trans hc2' hR) hq).2)
      (fun x1 hx1 x2 hx2 hne c1 c2 hc1 hc2 heq => by
        have hc1' : c1 < HT_RES_SPACE := hc1
        have hc2' : c2 < HT_RES_SPACE := hc2
        have hR : HT_RES_SPACE < 2 ^ 24 := by unfold HT_RES_SPACE HT_CANDS; norm_num
        have hx1lt := Finset.mem_range.mp (hS hx1)
        have hx2lt := Finset.mem_range.mp (hS hx2)
        simp only [qOf] at heq
        rw [dif_pos (And.intro hx1lt hc1'), dif_pos (And.intro hx2lt hc2')] at heq
        have hq := congrArg (fun a : WotsCoord D => a.1.1) heq
        exact hne (wQ_inj l.isLt (lt_trans hx1lt (prLeaves_lt l)) (lt_trans hx2lt (prLeaves_lt l))
          (lt_trans hc1' hR) (lt_trans hc2' hR) hq).1)
    rw [Finset.prod_const] at hb
    have hcardInst : ∀ {γ : Type} (i₁ i₂ : Fintype γ), @Fintype.card γ i₁ = @Fintype.card γ i₂ :=
      fun i₁ i₂ => @Fintype.card_congr _ _ i₁ i₂ (Equiv.refl _)
    exact le_trans (by exact_mod_cast le_of_eq (hcardInst _ _)) hb
  rw [h1, Nat.cast_sum]
  refine (Finset.sum_le_sum fun gN _ => hfiber gN).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardProd : (Fintype.card ({a : D // ¬ π a} → BitVec 256) : ℝ≥0∞) *
      (Fintype.card (WotsCoord D → BitVec 256) : ℝ≥0∞) = (Fintype.card (D → BitVec 256) : ℝ≥0∞) := by
    rw [← Nat.cast_mul, mul_comm, ← Fintype.card_prod]
    exact_mod_cast (Fintype.card_congr e).symm
  rw [show (Fintype.card ({a : D // ¬ π a} → BitVec 256) : ℝ≥0∞) *
      (Budgets.resFailBound l.val ^ S.card * (Fintype.card (WotsCoord D → BitVec 256) : ℝ≥0∞)) =
      Budgets.resFailBound l.val ^ S.card *
        ((Fintype.card ({a : D // ¬ π a} → BitVec 256) : ℝ≥0∞) * (Fintype.card (WotsCoord D → BitVec 256) : ℝ≥0∞)) by ring,
    hcardProd]

/-- Union bound over `k`-sets of leaves. -/
theorem card_failCount_le (D : Finset Query) (s : BitVec 128) (l : Fin 4) (k : ℕ) :
    (Finset.univ.filter fun g : D → BitVec 256 => k ≤ Ext12.failCount (FX (extend D ∅ g) s) l).card ≤
      ∑ S ∈ (Finset.range (Ext12.prLeaves l)).powersetCard k,
        (Finset.univ.filter fun g : D → BitVec 256 => ∀ x ∈ S, FX (extend D ∅ g) s l x = true).card := by
  classical
  refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
  intro g hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
  unfold Ext12.failCount at hg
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

/-- **Per-layer tail for a fixed key.** -/
theorem prob_failCount_fixedKey (D : Finset Query) (hD : CoversWots D) (s : BitVec 128) (l : Fin 4) (k : ℕ) :
    Pr[fun g => k ≤ Ext12.failCount (FX (extend D ∅ g) s) l | tableDraw D] ≤
      ENNReal.ofReal (((Ext12.prLeaves l).choose k : ℝ) * (((2 : ℝ) ^ 30)⁻¹) ^ k) := by
  unfold tableDraw
  rw [probEvent_uniformSample]
  set N : ℕ := Fintype.card (D → BitVec 256) with hNdef
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum : ((Finset.univ.filter fun g : D → BitVec 256 => k ≤ Ext12.failCount (FX (extend D ∅ g) s) l).card : ℝ≥0∞) ≤
      ∑ S ∈ (Finset.range (Ext12.prLeaves l)).powersetCard k,
        ((Finset.univ.filter fun g : D → BitVec 256 => ∀ x ∈ S, FX (extend D ∅ g) s l x = true).card : ℝ≥0∞) := by
    rw [← Nat.cast_sum]; exact_mod_cast card_failCount_le D s l k
  have hfb : Budgets.resFailBound l.val ≤ ENNReal.ofReal (((2 : ℝ) ^ 30)⁻¹) := by
    rw [Budgets.resFailBound_eq_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := Budgets.ht_range_fail l.val l.isLt
    unfold PR_BITS at h
    simpa [one_div, inv_pow] using h
  have hbound : ((Finset.univ.filter fun g : D → BitVec 256 => k ≤ Ext12.failCount (FX (extend D ∅ g) s) l).card : ℝ≥0∞) ≤
      (((Ext12.prLeaves l).choose k : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (((2 : ℝ) ^ 30)⁻¹)) ^ k * (N : ℝ≥0∞) := by
    refine hsum.trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (ENNReal.ofReal (((2 : ℝ) ^ 30)⁻¹)) ^ k * (N : ℝ≥0∞))
      fun S hSm => ?_).trans ?_
    · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hSm
      have hc := card_allFail_le D hD s l S hsub
      rw [hcard] at hc
      exact hc.trans (mul_le_mul' (pow_le_pow_left' hfb k) le_rfl)
    · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul, mul_assoc]
  rw [ENNReal.div_le_iff_le_mul (Or.inl hN0) (Or.inl hNt)]
  refine hbound.trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity)]

/-- **`PRTailHyp` discharged** for the real game's key/oracle law (any `D` covering the counter searches). -/
theorem prTailHyp_2899 (D : Finset Query) (hD : CoversWots D) : Ext12.PRTailHyp (keyOracleDraw D) (Fω D) := by
  intro l k
  unfold keyOracleDraw
  rw [probEvent_bind_eq_tsum]
  set B := ENNReal.ofReal (((Ext12.prLeaves l).choose k : ℝ) * (((2 : ℝ) ^ 30)⁻¹) ^ k)
  have hinner : ∀ sk : SecretKey,
      Pr[fun ω => k ≤ Ext12.failCount (Fω D ω) l | tableDraw D >>= fun g => pure (sk, g)] ≤ B := by
    intro sk
    rw [bind_pure_comp, probEvent_map]
    exact prob_failCount_fixedKey D hD (skSeedOf sk) l k
  calc _ ≤ ∑' sk, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)] * B :=
        ENNReal.tsum_le_tsum fun sk => by gcongr; exact hinner sk
    _ = (∑' sk, Pr[= sk | ($ᵗ SecretKey : ProbComp SecretKey)]) * B := ENNReal.tsum_mul_right
    _ ≤ 1 * B := by gcongr; exact tsum_probOutput_le_one
    _ = B := one_mul _

/-! ### 3. Survivor identification: `survivors F = {pos | pathOK}` -/

theorem prW_eq (l : Fin 4) : Ext12.prW l = 2 ^ htBitOffset l.val := by fin_cases l <;> rfl

theorem posIdx_val (gd : GoodDigest) : (posIdx gd).val = gd.pos.toNat := rfl

theorem posIdx_toGD (p : Fin HT_INST) (b : BgsBody) : posIdx (toGD p b) = p :=
  (toGD_inj (toGD_bodyOf (toGD p b))).1

theorem bodyOf_toGD (p : Fin HT_INST) (b : BgsBody) : bodyOf (toGD p b) = b :=
  (toGD_inj (toGD_bodyOf (toGD p b))).2

/-- **Survivor identification.**  For every oracle `h`, a decoded digest's position survives iff EXT-12's
path-rejection verdict (EXT-6 `signHtLoop`) accepts it. -/
theorem mem_survivors_iff (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    posIdx gd ∈ Ext12.survivors (FX h skSeed) ↔ Ext12.PosOnly.pathOK h skSeed gd = true := by
  rw [pathOK_iff_leafFail]
  unfold Ext12.survivors
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, posIdx_val, prW_eq, FX_eq_false]
  constructor
  · intro H l hl; exact H ⟨l, hl⟩
  · intro H l; exact H l.val l.isLt

/-- `survivors F = {p | pathOK (toGD p b)}` (for every body `b`, equivalently some body: `pathOK_pos_only`). -/
theorem mem_survivors_iff_toGD (h : Hash) (skSeed : BitVec 128) (p : Fin HT_INST) (b : BgsBody) :
    p ∈ Ext12.survivors (FX h skSeed) ↔ Ext12.PosOnly.pathOK h skSeed (toGD p b) = true := by
  rw [← mem_survivors_iff, posIdx_toGD]

theorem survivors_eq (h : Hash) (skSeed : BitVec 128) (b : BgsBody) :
    Ext12.survivors (FX h skSeed) =
      Finset.univ.filter fun p : Fin HT_INST => Ext12.PosOnly.pathOK h skSeed (toGD p b) = true := by
  ext p
  rw [mem_survivors_iff_toGD h skSeed p b]
  simp

/-! ### 4. The signer's digest law: `UnifDigest`, the per-trial law, `hacc` -/

/-- The signer's accepted-digest law under path rejection: uniform position on `S`, independent uniform body
(EXT-12's `UnifDigest` shape).  If nothing survives (no trial is ever accepted) it is `sampleGoodDigest`. -/
noncomputable def prDigest (S : Finset (Fin HT_INST)) : ProbComp GoodDigest :=
  if hS : S.Nonempty then
    haveI : Nonempty {p // p ∈ S} := hS.elim fun x hx => ⟨⟨x, hx⟩⟩
    (fun x : {p // p ∈ S} × BgsBody => toGD (Subtype.val x.1) x.2) <$>
      digestD (@uniformSample {p // p ∈ S} (SampleableType.ofFintype {p // p ∈ S})) sampleBgsBody
  else sampleGoodDigest

/- `prDigest`'s `if S.Nonempty` would force a decision over `Fin HT_INST`: keep it opaque to defeq checks. -/
attribute [irreducible] prDigest

/-- **`UnifDigest` for the path-rejection law**, at `m = |S|`. -/
theorem unifDigest_prDigest (S : Finset (Fin HT_INST)) : Ext12.UnifDigest (prDigest S) S.card := by
  unfold prDigest
  split_ifs with hS
  · have : Nonempty {p // p ∈ S} := hS.elim fun x hx => ⟨⟨x, hx⟩⟩
    refine ⟨{p // p ∈ S}, inferInstance, inferInstance,
      @uniformSample {p // p ∈ S} (SampleableType.ofFintype {p // p ∈ S}), Subtype.val,
      Subtype.val_injective, fun p => ?_, ?_, rfl⟩
    · exact @probOutput_uniformSample {p // p ∈ S} (SampleableType.ofFintype {p // p ∈ S}) _ p
    · rw [Fintype.card_coe]
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hS0, Finset.card_empty]
    exact Ext12.unifDigest_sampleGoodDigest.mono (Nat.zero_le _)

/-- One `H_msg` trial under path rejection: the decoded digest if `decodeHMsg` accepts and the path passes. -/
def trialPR (h : Hash) (skSeed : BitVec 128) (a : BitVec 256) : Option GoodDigest :=
  match decodeHMsg a with
  | none => none
  | some gd => if Ext12.PosOnly.pathOK h skSeed gd = true then some gd else none

/-- The per-trial acceptance coin under path rejection. -/
noncomputable def accPR (h : Hash) (skSeed : BitVec 128) : ProbComp Bool :=
  (fun a => (trialPR h skSeed a).isSome) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))

/-- `#{a | decodeHMsg a = some gd ∧ P gd} = HMSG_MULT · #{gd | P gd}` (EXT-6 `sum_decodeHMsg_eq`). -/
theorem card_decodeHMsg_filter (P : GoodDigest → Prop) [DecidablePred P] :
    (Finset.univ.filter fun a : BitVec 256 => ∃ gd, decodeHMsg a = some gd ∧ P gd).card =
      HMSG_MULT * (Finset.univ.filter P).card := by
  have h := sum_decodeHMsg_eq (fun gd => if P gd then (1 : ℕ) else 0)
  rw [Finset.card_filter, Finset.card_filter, ← smul_eq_mul, ← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases hd : decodeHMsg a with
  | none => simp
  | some gd => simp

theorem trialPR_eq_some_iff (h : Hash) (skSeed : BitVec 128) (a : BitVec 256) (gd : GoodDigest) :
    trialPR h skSeed a = some gd ↔
      ∃ gd', decodeHMsg a = some gd' ∧ (gd' = gd ∧ Ext12.PosOnly.pathOK h skSeed gd' = true) := by
  constructor
  · intro H
    unfold trialPR at H
    rcases hd : decodeHMsg a with _ | g0
    · rw [hd] at H; exact absurd H (by simp)
    · rw [hd] at H
      by_cases hp : Ext12.PosOnly.pathOK h skSeed g0 = true
      · have H' : g0 = gd := by simpa [hp] using H
        exact ⟨g0, rfl, H', hp⟩
      · exact absurd H (by simp [hp])
  · rintro ⟨gd', hd, rfl, hp⟩
    unfold trialPR
    rw [hd]
    simp [hp]

theorem trialPR_isSome_iff (h : Hash) (skSeed : BitVec 128) (a : BitVec 256) :
    (trialPR h skSeed a).isSome = true ↔
      ∃ gd, decodeHMsg a = some gd ∧ Ext12.PosOnly.pathOK h skSeed gd = true := by
  constructor
  · intro H
    unfold trialPR at H
    rcases hd : decodeHMsg a with _ | g0
    · rw [hd] at H; exact absurd H (by simp)
    · rw [hd] at H
      by_cases hp : Ext12.PosOnly.pathOK h skSeed g0 = true
      · exact ⟨g0, rfl, hp⟩
      · exact absurd H (by simp [hp])
  · rintro ⟨gd, hd, hp⟩
    unfold trialPR
    rw [hd]
    simp [hp]

/-- `GoodDigest ≃ position × body`. -/
noncomputable def gdEquiv : GoodDigest ≃ Fin HT_INST × BgsBody where
  toFun gd := (posIdx gd, bodyOf gd)
  invFun x := toGD x.1 x.2
  left_inv gd := toGD_bodyOf gd
  right_inv x := by
    obtain ⟨p, b⟩ := x
    exact Prod.ext (posIdx_toGD p b) (bodyOf_toGD p b)

/-- `|BgsBody| = 8 · 64^8 · 5352^8 = 2^51 · 5352^8`. -/
def bodyCard : ℕ := 2 ^ 51 * 5352 ^ 8

theorem card_bgsBody : Fintype.card BgsBody = bodyCard := by
  simp only [BgsBody, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  unfold bodyCard
  norm_num [BGS_O, BGS_T, BGS_R, ShrincsGolfCandidate.Bgs4.Ext2899.D180.BGS_NK, ShrincsGolfCandidate.Bgs4.BGS_NK,
    BGS_NP]

theorem probOutput_sampleBgsBody' (b : BgsBody) : Pr[= b | sampleBgsBody] = (bodyCard : ℝ≥0∞)⁻¹ := by
  rw [probOutput_sampleBgsBody]
  congr 1
  unfold bodyCard
  norm_num [ShrincsGolfCandidate.Bgs4.Ext2899.D180.BGS_NK, ShrincsGolfCandidate.Bgs4.BGS_NK, BGS_NP]

/-- `#{gd | pathOK gd} = |S| · |Body|`. -/
theorem card_pathOK (h : Hash) (skSeed : BitVec 128) :
    (Finset.univ.filter fun gd : GoodDigest => Ext12.PosOnly.pathOK h skSeed gd = true).card =
      (Ext12.survivors (FX h skSeed)).card * bodyCard := by
  have hf : (Finset.univ.filter fun gd : GoodDigest => Ext12.PosOnly.pathOK h skSeed gd = true) =
      Finset.univ.filter fun gd : GoodDigest => posIdx gd ∈ Ext12.survivors (FX h skSeed) :=
    Finset.filter_congr fun gd _ => (mem_survivors_iff h skSeed gd).symm
  rw [hf, ← Fintype.card_subtype,
    Fintype.card_congr (gdEquiv.subtypeEquiv (p := fun gd => posIdx gd ∈ Ext12.survivors (FX h skSeed))
      (q := fun x : Fin HT_INST × BgsBody => x.1 ∈ Ext12.survivors (FX h skSeed)) fun gd => Iff.rfl),
    Fintype.card_subtype, ← card_bgsBody]
  have hp : (Finset.univ.filter fun x : Fin HT_INST × BgsBody => x.1 ∈ Ext12.survivors (FX h skSeed)) =
      Ext12.survivors (FX h skSeed) ×ˢ (Finset.univ : Finset BgsBody) := by
    ext x; simp
  rw [hp, Finset.card_product, Finset.card_univ]

/-- Exact single-trial output law: `Pr[trial = some gd] = HMSG_MULT · [pathOK gd] / 2^256`. -/
theorem probOutput_trialPR (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    Pr[= some gd | trialPR h skSeed <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      ((HMSG_MULT * (if Ext12.PosOnly.pathOK h skSeed gd = true then 1 else 0) : ℕ) : ℝ≥0∞) /
        ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
  rw [← probEvent_eq_eq_probOutput, probEvent_map, probEvent_uniformSample, card_bitVec_any]
  have hf : (Finset.univ.filter ((fun o => o = some gd) ∘ trialPR h skSeed)) =
      Finset.univ.filter fun a : BitVec 256 =>
        ∃ gd', decodeHMsg a = some gd' ∧ (gd' = gd ∧ Ext12.PosOnly.pathOK h skSeed gd' = true) :=
    Finset.filter_congr fun a _ => trialPR_eq_some_iff h skSeed a gd
  have hc : (Finset.univ.filter fun gd' : GoodDigest =>
      gd' = gd ∧ Ext12.PosOnly.pathOK h skSeed gd' = true).card =
      if Ext12.PosOnly.pathOK h skSeed gd = true then 1 else 0 := by
    by_cases hp : Ext12.PosOnly.pathOK h skSeed gd = true
    · rw [if_pos hp]
      have hs : (Finset.univ.filter fun gd' : GoodDigest =>
          gd' = gd ∧ Ext12.PosOnly.pathOK h skSeed gd' = true) = {gd} := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h1; exact h1.1
        · intro h1; subst h1; exact ⟨rfl, hp⟩
      rw [hs, Finset.card_singleton]
    · rw [if_neg hp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _ hg
      exact hp (hg.1 ▸ hg.2)
  rw [hf, card_decodeHMsg_filter, hc]

/-- Exact per-trial acceptance probability: `Pr[accPR] = HMSG_MULT · |S| · |Body| / 2^256`. -/
theorem probOutput_accPR (h : Hash) (skSeed : BitVec 128) :
    Pr[= true | accPR h skSeed] =
      ((HMSG_MULT * ((Ext12.survivors (FX h skSeed)).card * bodyCard) : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
  unfold accPR
  rw [← probEvent_eq_eq_probOutput, probEvent_map, probEvent_uniformSample, card_bitVec_any]
  have hf : (Finset.univ.filter ((fun o => o = true) ∘ fun a => (trialPR h skSeed a).isSome)) =
      Finset.univ.filter fun a : BitVec 256 =>
        ∃ gd, decodeHMsg a = some gd ∧ Ext12.PosOnly.pathOK h skSeed gd = true :=
    Finset.filter_congr fun a _ => trialPR_isSome_iff h skSeed a
  rw [hf, card_decodeHMsg_filter, card_pathOK]

theorem probOutput_prDigest_mem {S : Finset (Fin HT_INST)} {gd : GoodDigest} (hgd : posIdx gd ∈ S) :
    Pr[= gd | prDigest S] = ((S.card : ℝ≥0∞))⁻¹ * (bodyCard : ℝ≥0∞)⁻¹ := by
  have hS : S.Nonempty := ⟨_, hgd⟩
  haveI : Nonempty {p // p ∈ S} := ⟨⟨_, hgd⟩⟩
  unfold prDigest
  rw [dif_pos hS]
  have hinj : Function.Injective (fun x : {p // p ∈ S} × BgsBody => toGD (Subtype.val x.1) x.2) := by
    intro x y hxy
    obtain ⟨h1, h2⟩ := toGD_inj hxy
    exact Prod.ext (Subtype.ext h1) h2
  have hgd' : gd = (fun x : {p // p ∈ S} × BgsBody => toGD (Subtype.val x.1) x.2) (⟨posIdx gd, hgd⟩, bodyOf gd) :=
    (toGD_bodyOf gd).symm
  rw [hgd', probOutput_map_injective _ hinj]
  have hd : Pr[= ((⟨posIdx gd, hgd⟩ : {p // p ∈ S}), bodyOf gd) |
      digestD (@uniformSample {p // p ∈ S} (SampleableType.ofFintype {p // p ∈ S})) sampleBgsBody] =
      Pr[= (⟨posIdx gd, hgd⟩ : {p // p ∈ S}) | @uniformSample {p // p ∈ S} (SampleableType.ofFintype {p // p ∈ S})] *
        Pr[= bodyOf gd | sampleBgsBody] := by
    have := probOutput_bind_bind_prod_mk_eq_mul'
      (@uniformSample {p // p ∈ S} (SampleableType.ofFintype {p // p ∈ S})) sampleBgsBody id id
      (⟨posIdx gd, hgd⟩ : {p // p ∈ S}) (bodyOf gd)
    simpa [digestD] using this
  rw [hd, @probOutput_uniformSample {p // p ∈ S} (SampleableType.ofFintype {p // p ∈ S}) _,
    Fintype.card_coe, probOutput_sampleBgsBody']

theorem probOutput_prDigest_not_mem {S : Finset (Fin HT_INST)} (hS : S.Nonempty) {gd : GoodDigest}
    (hgd : posIdx gd ∉ S) : Pr[= gd | prDigest S] = 0 := by
  classical
  unfold prDigest
  rw [dif_pos hS, probOutput_map_eq_tsum_ite]
  refine ENNReal.tsum_eq_zero.mpr fun x => ?_
  rw [if_neg]
  intro hx
  apply hgd
  rw [hx, posIdx_toGD]
  exact x.1.2

/-- **Per-trial law under path rejection.**  One `H_msg` trial (uniform 256-bit answer) accepts with digest `gd`
with probability `Pr[accPR] · Pr[= gd | prDigest S]`: given acceptance, the digest is distributed as
`prDigest S` (uniform position on the survivors, independent uniform body). -/
theorem trialPR_law (h : Hash) (skSeed : BitVec 128) (gd : GoodDigest) :
    Pr[= some gd | trialPR h skSeed <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))] =
      Pr[= true | accPR h skSeed] * Pr[= gd | prDigest (Ext12.survivors (FX h skSeed))] := by
  rw [probOutput_trialPR, probOutput_accPR]
  set S := Ext12.survivors (FX h skSeed) with hSdef
  by_cases hp : Ext12.PosOnly.pathOK h skSeed gd = true
  · have hmem : posIdx gd ∈ S := (mem_survivors_iff h skSeed gd).mpr hp
    rw [if_pos hp, probOutput_prDigest_mem hmem]
    have hs0 : (S.card : ℝ≥0∞) ≠ 0 := by
      have : 0 < S.card := Finset.card_pos.mpr ⟨_, hmem⟩
      exact_mod_cast this.ne'
    have hb0 : (bodyCard : ℝ≥0∞) ≠ 0 := by unfold bodyCard; positivity
    have e1 : (S.card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel hs0 (ENNReal.natCast_ne_top _)
    have e2 : (bodyCard : ℝ≥0∞) * (bodyCard : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel hb0 (ENNReal.natCast_ne_top _)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_one, mul_one, div_eq_mul_inv, div_eq_mul_inv]
    calc (HMSG_MULT : ℝ≥0∞) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹
        = (HMSG_MULT : ℝ≥0∞) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ *
            (((S.card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹) * ((bodyCard : ℝ≥0∞) * (bodyCard : ℝ≥0∞)⁻¹)) := by
          rw [e1, e2, mul_one, mul_one]
      _ = (HMSG_MULT : ℝ≥0∞) * ((S.card : ℝ≥0∞) * (bodyCard : ℝ≥0∞)) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ *
            ((S.card : ℝ≥0∞)⁻¹ * (bodyCard : ℝ≥0∞)⁻¹) := by ring
  · rw [if_neg hp, Nat.mul_zero, Nat.cast_zero, ENNReal.zero_div]
    by_cases hS : S.Nonempty
    · have hnm : posIdx gd ∉ S := fun hm => hp ((mem_survivors_iff h skSeed gd).mp hm)
      rw [probOutput_prDigest_not_mem hS hnm, mul_zero]
    · have hS0 : S.card = 0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hS]; rfl
      rw [hS0, Nat.zero_mul, Nat.mul_zero, Nat.cast_zero, ENNReal.zero_div, zero_mul]

/-- `aOf` of a coin is its `true` probability. -/
theorem aOf_eq {G D : Type} (P : R97.Prm G D) : Ext12.aOf P = Pr[= true | P.acc] := by
  unfold Ext12.aOf expectedValue
  rw [tsum_fintype, Fintype.sum_bool]
  simp

/-- `base` with the path-rejection acceptance coin and digest law of key seed `skSeed` under oracle `h`. -/
noncomputable def prmPR {G : Type} (base : R97.Prm G GoodDigest) (h : Hash) (skSeed : BitVec 128) :
    R97.Prm G GoodDigest :=
  { base with acc := accPR h skSeed, dist := prDigest (Ext12.survivors (FX h skSeed)) }

theorem prmPR_dist {G : Type} (base : R97.Prm G GoodDigest) (h : Hash) (skSeed : BitVec 128) :
    (prmPR base h skSeed).dist = prDigest (Ext12.survivors (FX h skSeed)) := rfl

theorem prmPR_acc {G : Type} (base : R97.Prm G GoodDigest) (h : Hash) (skSeed : BitVec 128) :
    (prmPR base h skSeed).acc = accPR h skSeed := rfl

theorem prmPR_oth {G : Type} (base : R97.Prm G GoodDigest) (h : Hash) (skSeed : BitVec 128) :
    (prmPR base h skSeed).oth = base.oth := rfl

/-- **`hdist` discharged**: the path-rejection digest law is `UnifDigest` on the survivors. -/
theorem unifDigest_prmPR {G : Type} (base : R97.Prm G GoodDigest) (h : Hash) (skSeed : BitVec 128) :
    Ext12.UnifDigest (prmPR base h skSeed).dist (Ext12.survivors (FX h skSeed)).card := by
  rw [prmPR_dist]
  exact unifDigest_prDigest (Ext12.survivors (FX h skSeed))

theorem HMSG_aAcc_nat : HMSG_MULT * (HT_INST * bodyCard) =
    1321293281159537191118510360642411416672077656477592325296699145136898048 := by
  unfold HMSG_MULT T_GATE BGS_Q4 HT_INST bodyCard
  norm_num

theorem HMSG_aAcc_num : ((HMSG_MULT * (HT_INST * bodyCard) : ℕ) : ℝ) =
    1321293281159537191118510360642411416672077656477592325296699145136898048 := by
  rw [HMSG_aAcc_nat]; norm_num

/-- **`hacc` discharged**: `aOf (prmPR …) = HMSG_MULT·|S|·|Body| / 2^256 ≤ aAcc`. -/
theorem aOf_prmPR_le {G : Type} (base : R97.Prm G GoodDigest) (h : Hash) (skSeed : BitVec 128) :
    Ext12.aOf (prmPR base h skSeed) ≤ ENNReal.ofReal Ext12.aAcc := by
  rw [aOf_eq, prmPR_acc, probOutput_accPR]
  have hS : (Ext12.survivors (FX h skSeed)).card ≤ HT_INST := by
    have := Finset.card_le_univ (Ext12.survivors (FX h skSeed))
    rwa [Fintype.card_fin] at this
  have hnum : HMSG_MULT * ((Ext12.survivors (FX h skSeed)).card * bodyCard) ≤
      HMSG_MULT * (HT_INST * bodyCard) := by gcongr
  have h256 : (0 : ℝ) < ((2 ^ 256 : ℕ) : ℝ) := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast ((2 ^ 256 : ℕ)), ← ENNReal.ofReal_div_of_pos h256]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold Ext12.aAcc
  rw [show ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ) ^ 256 by norm_num]
  rw [div_le_div_iff_of_pos_right (by positivity), ← HMSG_aAcc_num]
  exact_mod_cast hnum

/-! ### 5. The law survives any trial-loop shape (capped loops that may fail included) -/

/-- One step of a trial loop: accept on `dec a = some x`, otherwise run `rest a`. -/
def trialStep {A X : Type} (dec : A → Option X) (rest : A → ProbComp (Option X)) (a : A) : ProbComp (Option X) :=
  match dec a with
  | some x => pure (some x)
  | none => rest a

/-- A generic `H_msg` trial loop: draw a fresh trial; accept on `dec a = some x`; otherwise continue or stop by an
arbitrary history-dependent rule `cont` (EXT-6's `M_FTS` cap, SIGNPROOF's expensive-attempt cap, …). -/
def trialLoop {A X : Type} (trial : ProbComp A) (dec : A → Option X) (cont : List A → Bool) :
    ℕ → List A → ProbComp (Option X)
  | 0, _ => pure none
  | n + 1, hist => trial >>= trialStep dec (fun a =>
      if cont (a :: hist) then trialLoop trial dec cont n (a :: hist) else pure none)

/-- **First-acceptance law.**  If one trial accepts with output `x` with probability `α · d x` and accepts at all
with probability `α`, then every trial loop (any fuel, any stopping rule) outputs `x` with probability
`Pr[loop succeeds] · d x`: conditioned on success its output has law `d`, whatever the loop's shape. -/
theorem trialLoop_law {A X : Type} [DecidableEq X] (trial : ProbComp A) (dec : A → Option X) (cont : List A → Bool)
    (α : ℝ≥0∞) (d : X → ℝ≥0∞)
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

/-- **The path-rejection signer's digest law, for every loop shape.**  For any trial loop over uniform `H_msg`
answers with path rejection (any fuel, any stopping rule, e.g. a capped loop that may fail), the accepted digest
is distributed as `prDigest (survivors …)` given success. -/
theorem prLoop_law (h : Hash) (skSeed : BitVec 128) (cont : List (BitVec 256) → Bool) (n : ℕ)
    (hist : List (BitVec 256)) (gd : GoodDigest) :
    Pr[= some gd | trialLoop ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (trialPR h skSeed) cont n hist] =
      Pr[fun o => o.isSome = true | trialLoop ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (trialPR h skSeed) cont n hist] *
        Pr[= gd | prDigest (Ext12.survivors (FX h skSeed))] := by
  refine trialLoop_law _ _ cont (Pr[= true | accPR h skSeed]) _ (fun g => trialPR_law h skSeed g) ?_ n hist gd
  unfold accPR
  rw [← probEvent_eq_eq_probOutput, probEvent_map, probEvent_map]
  rfl

/-- An oracle answer at the plain type `BitVec 256` (non-dependent).  Stating answer equalities through `ans` keeps
the unifier from comparing the dependent types `Id (HashSpec.Range (wQ h …))` and `Id (HashSpec.Range (wQ h' …))`,
which would make it unfold both canonical forests. -/
def ans (h : Hash) (q : Query) : BitVec 256 := h q

/-- The per-leaf failure event reads no `H_msg` answer. -/
theorem leafFail_congr_notHMsg {h h' : Hash} (hh : ∀ q, queryTag q ≠ TAG_H_MSG → h q = h' q)
    (skSeed : BitVec 128) (l x : ℕ) : leafFail h skSeed l x ↔ leafFail h' skSeed l x := by
  have h01 : ∀ q, T01 q → h q = h' q := fun q hq => hh q (t01_ne_hmsg hq)
  have hw : ∀ c, ans h (wQ h skSeed l x c) = ans h' (wQ h' skSeed l x c) := by
    intro c
    have hq : wQ h skSeed l x c = wQ h' skSeed l x c := wQ_congr h01 skSeed l x c
    have htag : queryTag (wQ h skSeed l x c) ≠ TAG_H_MSG := fun heq =>
      absurd ((queryTag_wQ h skSeed l x c).symm.trans heq) (by decide)
    have e1 : ans h (wQ h skSeed l x c) = ans h' (wQ h skSeed l x c) := hh _ htag
    have e2 : ans h' (wQ h skSeed l x c) = ans h' (wQ h' skSeed l x c) := congrArg (ans h') hq
    exact e1.trans e2
  have hcar : carryX h skSeed l x = carryX h' skSeed l x := carryX_congr h01 skSeed l x
  unfold leafFail
  rw [hcar]
  rw [Budgets.resSearchFails_congr l _ (htWireRadix l) HT_CANDS (htMaxCtr l) 0 0 _
    (fun c => h' (wQ h' skSeed l x c))
    (fun r' j' _ _ _ => hw (r' + j' * htWireRadix l)) (by unfold HT_CANDS; omega)]

/-- **Independence of the trials from the path verdict.**  `pathOK` reads no `H_msg` answer: two oracles that agree
on every non-`H_msg` query give the same verdict (so the `H_msg` trial answers, at distinct inputs, are independent of
the surviving set). -/
theorem pathOK_congr_notHMsg {h h' : Hash} (hh : ∀ q, queryTag q ≠ TAG_H_MSG → h q = h' q)
    (skSeed : BitVec 128) (gd : GoodDigest) :
    Ext12.PosOnly.pathOK h skSeed gd = Ext12.PosOnly.pathOK h' skSeed gd := by
  refine Bool.eq_iff_iff.mpr ((pathOK_iff_leafFail h skSeed gd).trans
    (Iff.trans ?_ (pathOK_iff_leafFail h' skSeed gd).symm))
  exact forall₂_congr fun l _ => not_congr (leafFail_congr_notHMsg hh skSeed l _)

/-! ### 6. EXT-12's key-averaged `2,899 B` bound with `PRTailHyp`, `hdist`, `hacc` discharged -/

section Final

open ShrincsGolfCandidate.Ext2899.RhoB3
open ShrincsGolfCandidate.Fable.T1.PairDP (tkD180)
open ShrincsGolfCandidate.Bgs4.Ext2899.Occ2899 (bgsDigestCovered)
open ShrincsGolfCandidate.Bgs4.Ext2899.Ext12

/-- **`ideal_secure_2899_keyavg` for the real game's key/oracle law, with the three scheme-side hypotheses
discharged.**  The signer's per-trial law is `prmPR (base ω) …` (`acc := accPR`, `dist := prDigest survivors`); what
remains is exactly EXT-12's non-scheme hypotheses: `hoth`, `hFM` (EXT-10 / O2) and `hT` (RHO-B1). -/
theorem ideal_secure_2899_keyavg_PR {G Msg : Type} [DecidableEq G] [DecidableEq Msg] (D : Finset Query)
    (hD : CoversWots D) (base : SecretKey × (D → BitVec 256) → R97.Prm G GoodDigest)
    (adv : SecretKey × (D → BitVec 256) → R97.Adv G Msg GoodDigest) (Q : ℕ) (hQ : 1 ≤ Q) {q : ℝ≥0∞}
    (hq0 : q ≤ ((2 : ℝ≥0∞) ^ 93)⁻¹) (hQq : (Q : ℝ≥0∞) * q ≤ 2 ^ 34)
    (hoth : ∀ ω, expectedValue (base ω).oth (fun b => R97.ind (b = true)) ≤ ENNReal.ofReal c2899)
    (hFM : ∀ ω, R97.DetFMHyp (prmPR (base ω) (extend D ∅ ω.2) (skSeedOf ω.1)) (adv ω) Q (2 ^ 40) q)
    (hT : RhoB2.TKSound dig9 tkD180) :
    expectedValue (keyOracleDraw D) (fun ω => Pr[R97.detBad bgsDigestCovered |
        R97.detGame (prmPR (base ω) (extend D ∅ ω.2) (skSeedOf ω.1)) (adv ω) Q (2 ^ 40)]) ≤
      (Q : ℝ≥0∞) / 2 ^ 127 :=
  ideal_secure_2899_keyavg (keyOracleDraw D) (Fω D) (prTailHyp_2899 D hD)
    (fun ω => prmPR (base ω) (extend D ∅ ω.2) (skSeedOf ω.1)) adv Q hQ hq0 hQq
    (fun ω => unifDigest_prmPR (base ω) (extend D ∅ ω.2) (skSeedOf ω.1))
    (fun ω => aOf_prmPR_le (base ω) (extend D ∅ ω.2) (skSeedOf ω.1))
    hoth hFM hT

end Final

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b
