import ShrincsGolfCandidate.SpecCounts

/-!
# Finite Eager Random Oracle Tables

Bridges VCVio's lazy `withRandomOracle` (over the infinite domain `Query`) to uniform sampling
of a finite answer table `g : D → BitVec 256` on any `D : Finset Query` covering the program's
query footprint, and proves elementary `Finset`-sum conditioning lemmas (`avgTable_split`,
`avgTable_peel_one`, `avgTable_allFail_le`, `avgTable_grindSteps_mgf_le`).
-/

namespace ShrincsGolfCandidate.FiniteTable

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.SpecCounts

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536

theorem card_bitvec (n : Nat) : Fintype.card (BitVec n) = 2 ^ n := by
  have heq : BitVec n ≃ Fin (2 ^ n) :=
    { toFun := fun v => ⟨v.toNat, v.isLt⟩
      invFun := fun k => BitVec.ofNat n k.val
      left_inv := fun v => BitVec.eq_of_toNat_eq (by simp)
      right_inv := fun k => Fin.ext (by simp) }
  rw [Fintype.card_congr heq, Fintype.card_fin]

/-- All `HashSpec` queries reachable on any branch of `oa`. -/
noncomputable def footprintH {α : Type} (oa : OracleComp HashSpec α) : Finset Query :=
  OracleComp.construct (fun _ => ∅)
    (fun q _ tails => insert q (Finset.univ.biUnion tails)) oa

private theorem footprintH_query_bind {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    footprintH ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
      insert q (Finset.univ.biUnion fun v => footprintH (k v)) := by
  unfold footprintH
  rfl

attribute [local irreducible] footprintH

private theorem footprintH_head {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    q ∈ footprintH ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) := by
  rw [footprintH_query_bind]
  simp only [Finset.mem_insert, true_or]

private theorem footprintH_tail {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α)
    (v : BitVec 256) :
    footprintH (k v) ⊆ footprintH ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) := by
  rw [footprintH_query_bind]
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨v, Finset.mem_univ _, hr⟩

/-- Extend a cache `c` and a finite table `g : D → BitVec 256` to a total `Hash` function. -/
def extend (D : Finset Query) (c : QueryCache HashSpec) (g : D → BitVec 256) : Hash :=
  fun q => (c q).getD (if h : q ∈ D then g ⟨q, h⟩ else 0)

theorem extend_empty_mem (D : Finset Query) (g : D → BitVec 256) {q : Query} (hq : q ∈ D) :
    extend D ∅ g q = g ⟨q, hq⟩ := by
  simp [extend, hq]

private theorem extend_cacheQuery (D : Finset Query) (c : QueryCache HashSpec) (g : D → BitVec 256)
    (q : Query) (hq : q ∈ D) (hc : c q = none) (v : BitVec 256) :
    extend D (c.cacheQuery q v) g = extend D c (Function.update g ⟨q, hq⟩ v) := by
  funext r
  by_cases he : q = r
  · subst r; simp [extend, QueryCache.cacheQuery, hc, hq]
  · by_cases hr : r ∈ D
    · have hn : (⟨r, hr⟩ : D) ≠ ⟨q, hq⟩ := fun h => he (congrArg Subtype.val h).symm
      simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm he), hr, Function.update_of_ne hn]
    · simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm he), hr]

private theorem absorb {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D → BitVec 256)]
    {α : Type} (q : D) (f : (D → BitVec 256) → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let g ← $ᵗ (D → BitVec 256); f (Function.update g q v)] =
      𝒮[($ᵗ (D → BitVec 256)) >>= f] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) q
  have he := congrArg (fun m => m >>= fun t => 𝒮[f t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

@[instance_reducible] noncomputable def tableSampler (D : Finset Query) : SampleableType (D → BitVec 256) := inferInstance
noncomputable def tableDraw (D : Finset Query) : ProbComp (D → BitVec 256) := @uniformSample _ (tableSampler D)

/-- Lazy random oracle simulation equals uniform sampling on any finite table `D ⊇ footprintH oa`. -/
theorem randomOracle_run'_eq_tableDraw {α : Type} (oa : OracleComp HashSpec α) (D : Finset Query)
    (hD : footprintH oa ⊆ D) (c : QueryCache HashSpec) :
    𝒮[(simulateQ HashSpec.randomOracle oa).run' c] =
      𝒮[do let g ← tableDraw D; pure (evalWithAnswerFn (extend D c g) oa)] := by
  classical
  let : DecidableEq α := Classical.decEq α
  let : SampleableType (D → BitVec 256) := tableSampler D
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a =>
    apply evalSPMF_ext
    intro y
    simp [simulateQ_pure, StateT.run'_eq, evalWithAnswerFn_pure, tableDraw]
  | query_bind q k ih =>
    have hq : q ∈ D := hD (footprintH_head q k)
    have htail : ∀ v, footprintH (k v) ⊆ D := fun v => (footprintH_tail q k v).trans hD
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    change 𝒮[(HashSpec.randomOracle q).run c >>= fun u => (simulateQ HashSpec.randomOracle (k u.1)).run' u.2] = _
    rw [randomOracle.run_eq]
    have heval : ∀ (h : Hash),
        evalWithAnswerFn h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        evalWithAnswerFn h (k (h q)) := fun h => by
      rw [evalWithAnswerFn_bind]; rfl
    simp_rw [heval]
    cases hc : c q with
    | some v =>
      simp only [pure_bind]
      have hval : ∀ g : D → BitVec 256, extend D c g q = v := fun g => by simp [extend, hc]
      simp_rw [hval]
      exact ih v (htail v) c
    | none =>
      simp only [bind_assoc, pure_bind]
      let f : (D → BitVec 256) → ProbComp α := fun g => pure (evalWithAnswerFn (extend D c g) (k (extend D c g q)))
      trans 𝒮[do let v ← $ᵗ BitVec 256; let g ← tableDraw D; f (Function.update g ⟨q, hq⟩ v)]
      · apply evalSPMF_bind_congr' _
        intro v
        rw [ih v (htail v) (c.cacheQuery q v)]
        apply evalSPMF_bind_congr' _
        intro g
        have hval : extend D c (Function.update g ⟨q, hq⟩ v) q = v := by simp [extend, hc, hq]
        simp only [f, hval, extend_cacheQuery D c g q hq hc v]
      · unfold tableDraw
        exact @absorb D _ _ (tableSampler D) α ⟨q, hq⟩ f

theorem withRandomOracle_eq_tableDraw {α : Type} (oa : OracleComp HashSpec α) (D : Finset Query)
    (hD : footprintH oa ⊆ D) :
    𝒮[withRandomOracle oa] =
      𝒮[do let g ← tableDraw D; pure (evalWithAnswerFn (extend D ∅ g) oa)] :=
  randomOracle_run'_eq_tableDraw oa D hD ∅

/-! ### Uniform table averages (`avgTable`) and finite-sum conversion -/

/-- Exact uniform expectation of `w : (D → BitVec 256) → ENNReal` over `D → BitVec 256`. -/
noncomputable def avgTable (D : Finset Query) (w : (D → BitVec 256) → ENNReal) : ENNReal :=
  (∑ g : D → BitVec 256, w g) / (Fintype.card (D → BitVec 256) : ENNReal)

theorem card_table_ne_zero (D : Finset Query) :
    (Fintype.card (D → BitVec 256) : ENNReal) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem card_table_ne_top (D : Finset Query) :
    (Fintype.card (D → BitVec 256) : ENNReal) ≠ ⊤ :=
  ENNReal.natCast_ne_top _

theorem avgTable_const (D : Finset Query) (c : ENNReal) :
    avgTable D (fun _ => c) = c := by
  unfold avgTable
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, div_eq_mul_inv, mul_assoc,
    ENNReal.mul_inv_cancel (card_table_ne_zero D) (card_table_ne_top D), mul_one]

theorem avgTable_mono (D : Finset Query) {w1 w2 : (D → BitVec 256) → ENNReal}
    (h : ∀ g, w1 g ≤ w2 g) : avgTable D w1 ≤ avgTable D w2 := by
  unfold avgTable
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun g _ => h g) _

theorem avgTable_add (D : Finset Query) (w1 w2 : (D → BitVec 256) → ENNReal) :
    avgTable D (fun g => w1 g + w2 g) = avgTable D w1 + avgTable D w2 := by
  unfold avgTable
  rw [Finset.sum_add_distrib, ENNReal.add_div]

theorem avgTable_mul_left (D : Finset Query) (c : ENNReal) (w : (D → BitVec 256) → ENNReal) :
    avgTable D (fun g => c * w g) = c * avgTable D w := by
  unfold avgTable
  rw [← Finset.mul_sum, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

theorem avgTable_finset_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (D : Finset Query)
    (w : ι → (D → BitVec 256) → ENNReal) :
    avgTable D (fun g => ∑ i ∈ s, w i g) = ∑ i ∈ s, avgTable D (w i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold avgTable
    simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [avgTable_add, ih]

theorem expectedValue_tableDraw {α : Type} (D : Finset Query)
    (f : (D → BitVec 256) → α) (w : α → ENNReal) :
    expectedValue (do let g ← tableDraw D; pure (f g)) w = avgTable D (fun g => w (f g)) := by
  let : DecidableEq α := Classical.decEq α
  let : SampleableType (D → BitVec 256) := tableSampler D
  unfold expectedValue tableDraw avgTable
  have hprob : ∀ x : α,
      Pr[= x | do let g ← ($ᵗ (D → BitVec 256)); pure (f g)] =
        ∑ g : D → BitVec 256, (if f g = x then (1 : ENNReal) else 0) /
          (Fintype.card (D → BitVec 256) : ENNReal) := by
    intro x
    rw [probOutput_bind_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [probOutput_uniformSample, probOutput_pure]
    by_cases hfx : f g = x
    · simp [hfx, div_eq_mul_inv]
    · simp [hfx, Ne.symm hfx]
  simp_rw [hprob]
  calc
    (∑' x : α, (∑ g : D → BitVec 256, (if f g = x then (1 : ENNReal) else 0) /
        (Fintype.card (D → BitVec 256) : ENNReal)) * w x)
      = ∑' x : α, ∑ g : D → BitVec 256,
          ((if f g = x then (1 : ENNReal) else 0) / (Fintype.card (D → BitVec 256) : ENNReal)) * w x := by
        refine tsum_congr fun x => Finset.sum_mul ..
    _ = ∑ g : D → BitVec 256, ∑' x : α,
          ((if f g = x then (1 : ENNReal) else 0) / (Fintype.card (D → BitVec 256) : ENNReal)) * w x := by
        calc (∑' x : α, ∑ g : D → BitVec 256,
                ((if f g = x then (1 : ENNReal) else 0) / (Fintype.card (D → BitVec 256) : ENNReal)) * w x)
            = ∑' x : α, ∑' g : D → BitVec 256,
                ((if f g = x then (1 : ENNReal) else 0) / (Fintype.card (D → BitVec 256) : ENNReal)) * w x :=
              tsum_congr fun x => (tsum_fintype _).symm
          _ = ∑' g : D → BitVec 256, ∑' x : α,
                ((if f g = x then (1 : ENNReal) else 0) / (Fintype.card (D → BitVec 256) : ENNReal)) * w x :=
              ENNReal.tsum_comm
          _ = _ := tsum_fintype _
    _ = ∑ g : D → BitVec 256, w (f g) / (Fintype.card (D → BitVec 256) : ENNReal) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [tsum_eq_single (f g)]
        · simp [div_eq_mul_inv, mul_comm]
        · intro x hne
          rw [if_neg (Ne.symm hne)]
          simp
    _ = (∑ g : D → BitVec 256, w (f g)) / (Fintype.card (D → BitVec 256) : ENNReal) := by
        simp only [div_eq_mul_inv, Finset.sum_mul]

theorem expectedValue_withRandomOracle_eq_avgTable {α : Type} (oa : OracleComp HashSpec α)
    (D : Finset Query) (hD : footprintH oa ⊆ D) (w : α → ENNReal) :
    expectedValue (withRandomOracle oa) w =
      avgTable D (fun g => w (evalWithAnswerFn (extend D ∅ g) oa)) := by
  have heq := withRandomOracle_eq_tableDraw oa D hD
  have hprob : ∀ x, Pr[= x | withRandomOracle oa] =
      Pr[= x | do let g ← tableDraw D; pure (evalWithAnswerFn (extend D ∅ g) oa)] := by
    intro x
    change (𝒮[withRandomOracle oa] x) = _
    rw [heq]; rfl
  unfold expectedValue
  simp_rw [hprob]
  exact expectedValue_tableDraw D (fun g => evalWithAnswerFn (extend D ∅ g) oa) w

theorem probEvent_withRandomOracle_eq_avgTable {α : Type} (oa : OracleComp HashSpec α)
    (D : Finset Query) (hD : footprintH oa ⊆ D) (p : α → Prop) [DecidablePred p] :
    Pr[p | withRandomOracle oa] =
      avgTable D (fun g => if p (evalWithAnswerFn (extend D ∅ g) oa) then 1 else 0) := by
  have h1 : Pr[p | withRandomOracle oa] =
      expectedValue (withRandomOracle oa) (fun x => if p x then 1 else 0) := by
    rw [probEvent_eq_tsum_indicator, expectedValue]
    refine tsum_congr fun x => ?_
    by_cases hx : p x <;> simp [Set.indicator, hx]
  rw [h1]
  exact expectedValue_withRandomOracle_eq_avgTable oa D hD _

/-! ### Splitting a finite table along a predicate `P` and peeling one coordinate -/

/-- Combine tables on `D.filter P` and `D.filter (¬ P)` into a table on `D`. -/
def mergeTable (D : Finset Query) (P : Query → Prop) [DecidablePred P]
    (g1 : {q // q ∈ D.filter P} → BitVec 256)
    (g2 : {q // q ∈ D.filter (fun q => ¬ P q)} → BitVec 256) : D → BitVec 256 :=
  fun q =>
    if h : P q.1 then g1 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    else g2 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩

/-- Equivalence between `(D → R)` and `(D.filter P → R) × (D.filter (¬ P) → R)`. -/
def splitTableEquiv (D : Finset Query) (P : Query → Prop) [DecidablePred P] :
    (({q // q ∈ D.filter P} → BitVec 256) × ({q // q ∈ D.filter (fun q => ¬ P q)} → BitVec 256)) ≃
      (D → BitVec 256) where
  toFun p := mergeTable D P p.1 p.2
  invFun g :=
    (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩,
     fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
  left_inv p := by
    rcases p with ⟨g1, g2⟩
    apply Prod.ext
    · funext ⟨q, hq⟩
      have hP := (Finset.mem_filter.mp hq).2
      simp [mergeTable, hP]
    · funext ⟨q, hq⟩
      have hP := (Finset.mem_filter.mp hq).2
      simp [mergeTable, hP]
  right_inv g := by
    funext ⟨q, hq⟩
    by_cases hP : P q <;> simp [mergeTable, hP]

theorem avgTable_split (D : Finset Query) (P : Query → Prop) [DecidablePred P]
    (w : (D → BitVec 256) → ENNReal) :
    avgTable D w =
      avgTable (D.filter (fun q => ¬ P q)) (fun g2 =>
        avgTable (D.filter P) (fun g1 => w (mergeTable D P g1 g2))) := by
  unfold avgTable
  have hcard : Fintype.card (D → BitVec 256) =
      Fintype.card ({q // q ∈ D.filter P} → BitVec 256) *
      Fintype.card ({q // q ∈ D.filter (fun q => ¬ P q)} → BitVec 256) := by
    rw [← Fintype.card_prod]
    exact (Fintype.card_congr (splitTableEquiv D P)).symm
  have hsum : (∑ g : D → BitVec 256, w g) =
      ∑ g2 : {q // q ∈ D.filter (fun q => ¬ P q)} → BitVec 256,
        ∑ g1 : {q // q ∈ D.filter P} → BitVec 256, w (mergeTable D P g1 g2) := by
    rw [← (splitTableEquiv D P).sum_comp, Fintype.sum_prod_type_right]
    rfl
  rw [hsum, hcard, Nat.cast_mul, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (card_table_ne_zero _)) (Or.inl (card_table_ne_top _))]
  simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]

/-- Insert a value `v` at coordinate `q0 ∈ D` on top of a table `g'` on `D.erase q0`. -/
def insertCoord (D : Finset Query) (q0 : Query)
    (v : BitVec 256) (g' : {q // q ∈ D.erase q0} → BitVec 256) : D → BitVec 256 :=
  fun q => if h : q.1 = q0 then v else g' ⟨q.1, Finset.mem_erase.mpr ⟨h, q.2⟩⟩

def peelCoordEquiv (D : Finset Query) (q0 : Query) (hq0 : q0 ∈ D) :
    (BitVec 256 × ({q // q ∈ D.erase q0} → BitVec 256)) ≃ (D → BitVec 256) where
  toFun p := insertCoord D q0 p.1 p.2
  invFun g := (g ⟨q0, hq0⟩, fun q => g ⟨q.1, Finset.mem_of_mem_erase q.2⟩)
  left_inv p := by
    rcases p with ⟨v, g'⟩
    apply Prod.ext
    · simp [insertCoord]
    · funext ⟨q, hq⟩
      have hne : q ≠ q0 := (Finset.mem_erase.mp hq).1
      simp [insertCoord, hne]
  right_inv g := by
    funext ⟨q, hq⟩
    by_cases he : q = q0
    · subst he; simp [insertCoord]
    · simp [insertCoord, he]

theorem avgTable_peel_one (D : Finset Query) (q0 : Query) (hq0 : q0 ∈ D)
    (w : (D → BitVec 256) → ENNReal) :
    avgTable D w =
      (∑ v : BitVec 256, avgTable (D.erase q0) (fun g' => w (insertCoord D q0 v g'))) /
        (2 ^ 256 : ENNReal) := by
  unfold avgTable
  have hcard256 : (Fintype.card (BitVec 256) : ENNReal) = (2 : ENNReal) ^ 256 := by
    rw [card_bitvec, Nat.cast_pow, Nat.cast_ofNat]
  have hcard : Fintype.card (D → BitVec 256) =
      Fintype.card (BitVec 256) * Fintype.card ({q // q ∈ D.erase q0} → BitVec 256) := by
    rw [← Fintype.card_prod]
    exact (Fintype.card_congr (peelCoordEquiv D q0 hq0)).symm
  have hsum : (∑ g : D → BitVec 256, w g) =
      ∑ v : BitVec 256, ∑ g' : {q // q ∈ D.erase q0} → BitVec 256, w (insertCoord D q0 v g') := by
    rw [← (peelCoordEquiv D q0 hq0).sum_comp, Fintype.sum_prod_type]
    rfl
  rw [hsum, hcard, Nat.cast_mul, hcard256, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (pow_ne_zero 256 (by norm_num))) (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Finset.sum_congr rfl fun g' _ => by ring

/-! ### Reusable i.i.d. trial bounds over a finite table -/

private theorem card_bool_partition (good : BitVec 256 → Bool) :
    (Finset.univ.filter fun v : BitVec 256 => good v = true).card +
    (Finset.univ.filter fun v : BitVec 256 => good v = false).card = 2 ^ 256 := by
  have hd : Disjoint (Finset.univ.filter fun v : BitVec 256 => good v = true)
      (Finset.univ.filter fun v : BitVec 256 => good v = false) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2
  have hu : (Finset.univ.filter fun v : BitVec 256 => good v = true) ∪
      (Finset.univ.filter fun v : BitVec 256 => good v = false) = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases good v <;> simp
  rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, card_bitvec]

private theorem prob_bool_partition (good : BitVec 256 → Bool) :
    ((Finset.univ.filter fun v : BitVec 256 => good v = true).card : ENNReal) / 2 ^ 256 +
    ((Finset.univ.filter fun v : BitVec 256 => good v = false).card : ENNReal) / 2 ^ 256 = 1 := by
  rw [← ENNReal.add_div, ← Nat.cast_add, card_bool_partition good, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_self (pow_ne_zero 256 (by norm_num)) (ENNReal.pow_ne_top (by norm_num))

/-- Probability that `M` distinct queries in `D` all fail `good` is at most `(1 - p)^M`
whenever `p ≤ Pr[good]`. -/
theorem avgTable_allFail_le
    (good : BitVec 256 → Bool) (p : ENNReal) (hp1 : p ≤ 1)
    (hp : p ≤ ((Finset.univ.filter fun v : BitVec 256 => good v = true).card : ENNReal) / 2 ^ 256) :
    ∀ (M : Nat) (D : Finset Query) (qs : Nat → Query) (start : Nat),
      (∀ i < M, qs (start + i) ∈ D) →
      (∀ i < M, ∀ j < M, qs (start + i) = qs (start + j) → i = j) →
      avgTable D (fun g => if ∀ i < M, good (extend D ∅ g (qs (start + i))) = false then 1 else 0) ≤
        (1 - p) ^ M := by
  intro M
  induction M with
  | zero =>
    intro D qs start _ _
    simp [avgTable_const]
  | succ M ih =>
    intro D qs start hmem hinj
    have hq0 : qs start ∈ D := by simpa using hmem 0 (Nat.zero_lt_succ M)
    rw [avgTable_peel_one D (qs start) hq0]
    have hfail_prob :
        ((Finset.univ.filter fun v : BitVec 256 => good v = false).card : ENNReal) / 2 ^ 256 ≤ 1 - p := by
      have hle : p + ((Finset.univ.filter fun v : BitVec 256 => good v = false).card : ENNReal) / 2 ^ 256 ≤ 1 := by
        have h1 := add_le_add_left hp (((Finset.univ.filter fun v : BitVec 256 => good v = false).card : ENNReal) / 2 ^ 256)
        rwa [prob_bool_partition good] at h1
      exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top hp1) hle
    have hterm : ∀ v : BitVec 256,
        avgTable (D.erase (qs start)) (fun g' =>
          if ∀ i < M + 1, good (extend D ∅ (insertCoord D (qs start) v g') (qs (start + i))) = false
          then 1 else 0) ≤
        if good v = false then (1 - p) ^ M else 0 := by
      intro v
      by_cases hv : good v = false
      · rw [if_pos hv]
        have hmem' : ∀ i < M, qs (start + 1 + i) ∈ D.erase (qs start) := by
          intro i hi
          apply Finset.mem_erase.mpr
          refine ⟨?_, by rw [show start + 1 + i = start + (i + 1) by omega]; exact hmem (i + 1) (by omega)⟩
          intro he
          have he' : qs (start + (i + 1)) = qs (start + 0) := by
            rw [show start + (i + 1) = start + 1 + i by omega, Nat.add_zero]; exact he
          have := hinj (i + 1) (by omega) 0 (Nat.zero_lt_succ M) he'
          omega
        have hinj' : ∀ i < M, ∀ j < M, qs (start + 1 + i) = qs (start + 1 + j) → i = j := by
          intro i hi j hj he
          have he' : qs (start + (i + 1)) = qs (start + (j + 1)) := by
            rw [show start + (i + 1) = start + 1 + i by omega, show start + (j + 1) = start + 1 + j by omega]
            exact he
          have := hinj (i + 1) (by omega) (j + 1) (by omega) he'
          omega
        have hle := ih (D.erase (qs start)) qs (start + 1) hmem' hinj'
        refine le_trans (avgTable_mono _ fun g' => ?_) hle
        by_cases hall : ∀ i < M + 1, good (extend D ∅ (insertCoord D (qs start) v g') (qs (start + i))) = false
        · have hall' : ∀ i < M, good (extend (D.erase (qs start)) ∅ g' (qs (start + 1 + i))) = false := by
            intro i hi
            have h1 := hall (i + 1) (by omega)
            have hmemi := hmem' i hi
            have hne : qs (start + 1 + i) ≠ qs start := (Finset.mem_erase.mp hmemi).1
            have hmD : qs (start + 1 + i) ∈ D := Finset.mem_of_mem_erase hmemi
            have heq_ext : extend D ∅ (insertCoord D (qs start) v g') (qs (start + (i + 1))) =
                extend (D.erase (qs start)) ∅ g' (qs (start + 1 + i)) := by
              rw [show start + (i + 1) = start + 1 + i by omega,
                extend_empty_mem D _ hmD, extend_empty_mem (D.erase (qs start)) _ hmemi]
              simp [insertCoord, hne]
            rw [← heq_ext]; exact h1
          rw [if_pos hall, if_pos hall']
        · rw [if_neg hall]; exact zero_le
      · rw [if_neg hv]
        have hzero : ∀ g',
            (if ∀ i < M + 1, good (extend D ∅ (insertCoord D (qs start) v g') (qs (start + i))) = false
             then (1 : ENNReal) else 0) = 0 := by
          intro g'
          have hnot : ¬ ∀ i < M + 1, good (extend D ∅ (insertCoord D (qs start) v g') (qs (start + i))) = false := by
            intro hall
            have h0 := hall 0 (Nat.zero_lt_succ M)
            rw [Nat.add_zero, extend_empty_mem D _ hq0] at h0
            simp only [insertCoord, ↓reduceDIte] at h0
            exact hv h0
          rw [if_neg hnot]
        simp_rw [hzero]
        unfold avgTable; simp
    calc
      (∑ v : BitVec 256, avgTable (D.erase (qs start)) _) / 2 ^ 256
        ≤ (∑ v : BitVec 256, if good v = false then (1 - p) ^ M else 0) / 2 ^ 256 := by
          gcongr with v; exact hterm v
      _ = (((Finset.univ.filter fun v : BitVec 256 => good v = false).card : ENNReal) * (1 - p) ^ M) / 2 ^ 256 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = (((Finset.univ.filter fun v : BitVec 256 => good v = false).card : ENNReal) / 2 ^ 256) * (1 - p) ^ M := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
      _ ≤ (1 - p) * (1 - p) ^ M := by gcongr
      _ = (1 - p) ^ (M + 1) := by rw [pow_succ']

/-- Truncated-geometric MGF bound over a finite table `D`:
if `1 ≤ A`, `p ≤ Pr[good]`, and `c * (p + (1 - p) * A) ≤ A`, then for any `M` distinct queries in `D`,
`E[c ^ grindStepsGo ... M start] ≤ A`. -/
theorem avgTable_grindSteps_mgf_le
    (good : BitVec 256 → Bool) (p c A : ENNReal)
    (hp1 : p ≤ 1) (hA1 : 1 ≤ A)
    (hp : p ≤ ((Finset.univ.filter fun v : BitVec 256 => good v = true).card : ENNReal) / 2 ^ 256)
    (hfix : c * (p + (1 - p) * A) ≤ A) :
    ∀ (M : Nat) (D : Finset Query) (qs : Nat → Query) (start : Nat),
      (∀ i < M, qs (start + i) ∈ D) →
      (∀ i < M, ∀ j < M, qs (start + i) = qs (start + j) → i = j) →
      avgTable D (fun g => c ^ grindStepsGo (fun k => good (extend D ∅ g (qs k))) M start) ≤ A := by
  intro M
  induction M with
  | zero =>
    intro D qs start _ _
    simp [grindStepsGo, avgTable_const, hA1]
  | succ M ih =>
    intro D qs start hmem hinj
    have hq0 : qs start ∈ D := by simpa using hmem 0 (Nat.zero_lt_succ M)
    rw [avgTable_peel_one D (qs start) hq0]
    have hterm : ∀ v : BitVec 256,
        avgTable (D.erase (qs start)) (fun g' =>
          c ^ grindStepsGo (fun k => good (extend D ∅ (insertCoord D (qs start) v g') (qs k))) (M + 1) start) ≤
        if good v = true then c else c * A := by
      intro v
      have h0eq : ∀ g', extend D ∅ (insertCoord D (qs start) v g') (qs start) = v := fun g' => by
        rw [extend_empty_mem D _ hq0]; simp [insertCoord]
      by_cases hv : good v = true
      · rw [if_pos hv]
        have h1 : ∀ g',
            c ^ grindStepsGo (fun k => good (extend D ∅ (insertCoord D (qs start) v g') (qs k))) (M + 1) start = c := by
          intro g'; simp [grindStepsGo, h0eq, hv]
        simp_rw [h1, avgTable_const]; exact le_rfl
      · rw [if_neg hv]
        have hmem' : ∀ i < M, qs (start + 1 + i) ∈ D.erase (qs start) := by
          intro i hi
          apply Finset.mem_erase.mpr
          refine ⟨?_, by rw [show start + 1 + i = start + (i + 1) by omega]; exact hmem (i + 1) (by omega)⟩
          intro he
          have he' : qs (start + (i + 1)) = qs (start + 0) := by
            rw [show start + (i + 1) = start + 1 + i by omega, Nat.add_zero]; exact he
          have := hinj (i + 1) (by omega) 0 (Nat.zero_lt_succ M) he'
          omega
        have hinj' : ∀ i < M, ∀ j < M, qs (start + 1 + i) = qs (start + 1 + j) → i = j := by
          intro i hi j hj he
          have he' : qs (start + (i + 1)) = qs (start + (j + 1)) := by
            rw [show start + (i + 1) = start + 1 + i by omega, show start + (j + 1) = start + 1 + j by omega]
            exact he
          have := hinj (i + 1) (by omega) (j + 1) (by omega) he'
          omega
        have hstep_eq : ∀ (g' : {q // q ∈ D.erase (qs start)} → BitVec 256) (rem s : Nat),
            (∀ i < rem, qs (s + i) ∈ D.erase (qs start)) →
            grindStepsGo (fun k => good (extend D ∅ (insertCoord D (qs start) v g') (qs k))) rem s =
            grindStepsGo (fun k => good (extend (D.erase (qs start)) ∅ g' (qs k))) rem s := by
          intro g' rem
          induction rem with
          | zero => intro s _; rfl
          | succ rem ihr =>
            intro s hms
            have hs0 : qs s ∈ D.erase (qs start) := by simpa using hms 0 (Nat.zero_lt_succ rem)
            have hne : qs s ≠ qs start := (Finset.mem_erase.mp hs0).1
            have hsD : qs s ∈ D := Finset.mem_of_mem_erase hs0
            have heq : extend D ∅ (insertCoord D (qs start) v g') (qs s) =
                extend (D.erase (qs start)) ∅ g' (qs s) := by
              rw [extend_empty_mem D _ hsD, extend_empty_mem (D.erase (qs start)) _ hs0]
              simp [insertCoord, hne]
            simp only [grindStepsGo, heq]
            split_ifs
            · rfl
            · congr 1
              exact ihr (s + 1) (fun i hi => by
                rw [show s + 1 + i = s + (i + 1) by omega]; exact hms (i + 1) (by omega))
        have hrew : ∀ g',
            c ^ grindStepsGo (fun k => good (extend D ∅ (insertCoord D (qs start) v g') (qs k))) (M + 1) start =
            c * c ^ grindStepsGo (fun k => good (extend (D.erase (qs start)) ∅ g' (qs k))) M (start + 1) := by
          intro g'
          rw [grindStepsGo, h0eq g', if_neg hv, hstep_eq g' M (start + 1) hmem', Nat.add_comm, pow_succ']
        simp_rw [hrew]
        rw [avgTable_mul_left]
        gcongr
        exact ih (D.erase (qs start)) qs (start + 1) hmem' hinj'
    set qGood : ENNReal :=
      ((Finset.univ.filter fun v : BitVec 256 => good v = true).card : ENNReal) / 2 ^ 256
    set qBad : ENNReal :=
      ((Finset.univ.filter fun v : BitVec 256 => good v = false).card : ENNReal) / 2 ^ 256
    have hsum1 : qGood + qBad = 1 := prob_bool_partition good
    have hqG_le1 : qGood ≤ 1 := by rw [← hsum1]; exact le_self_add
    have hqG_top : qGood ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hqG_le1
    have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
    have hqBad_eq : qBad = 1 - qGood :=
      (ENNReal.sub_eq_of_eq_add hqG_top (by rw [add_comm]; exact hsum1.symm)).symm
    have hdiff_eq : 1 - p = (1 - qGood) + (qGood - p) := by
      apply ENNReal.sub_eq_of_eq_add hp_top
      rw [add_assoc, tsub_add_cancel_of_le hp, tsub_add_cancel_of_le hqG_le1]
    have hmono : qGood + qBad * A ≤ p + (1 - p) * A := by
      rw [hqBad_eq, hdiff_eq, add_mul]
      calc qGood + (1 - qGood) * A
          = p + (qGood - p) + (1 - qGood) * A := by rw [add_tsub_cancel_of_le hp]
        _ = p + ((1 - qGood) * A + (qGood - p) * 1) := by
            rw [mul_one, add_assoc, add_comm (qGood - p)]
        _ ≤ p + ((1 - qGood) * A + (qGood - p) * A) := by gcongr
    have hsplit_sum :
        (∑ v : BitVec 256, if good v = true then c else c * A) =
        ∑ v : BitVec 256, ((if good v = true then c else 0) + (if good v = false then c * A else 0)) :=
      Finset.sum_congr rfl fun v _ => by cases good v <;> simp
    calc
      (∑ v : BitVec 256, avgTable (D.erase (qs start)) _) / 2 ^ 256
        ≤ (∑ v : BitVec 256, if good v = true then c else c * A) / 2 ^ 256 :=
          ENNReal.div_le_div_right (Finset.sum_le_sum fun v _ => hterm v) _
      _ = (∑ v : BitVec 256, ((if good v = true then c else 0) + (if good v = false then c * A else 0))) / 2 ^ 256 := by
          rw [hsplit_sum]
      _ = qGood * c + qBad * (c * A) := by
          rw [Finset.sum_add_distrib, ENNReal.add_div, ← Finset.sum_filter, ← Finset.sum_filter,
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          dsimp [qGood, qBad]
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            mul_right_comm, mul_right_comm _ (c * A)]
      _ = c * (qGood + qBad * A) := by ring
      _ ≤ c * (p + (1 - p) * A) := by gcongr
      _ ≤ A := hfix

end ShrincsGolfCandidate.FiniteTable
