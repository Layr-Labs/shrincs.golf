import ShrincsGolfCandidate.Bgs4.CarryScheme
import ShrincsGolfCandidate.Bgs4.BudgetsSign

namespace ShrincsGolfCandidate.Bgs4.CarryBudgetInfra

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire Codebook Budgets TopCacheScheme

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

/-- Prefix queries are a subset of all queries of a bind. -/
theorem onlyQueries_of_bind {α β : Type} {P : Query → Prop}
    {p : OracleComp HashSpec α} {k : α → OracleComp HashSpec β}
    (hp : OnlyQueries P (p >>= k)) : OnlyQueries P p := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q f ih =>
    rw [bind_assoc] at hp
    exact ⟨hp.1, fun a => ih a (hp.2 a)⟩

theorem onlyQueries_buildCacheM (seed : BitVec 128) (l tree height h base : Nat) :
    OnlyQueries (fun q => queryTag q < 2) (buildCacheM seed l tree height h base) := by
  unfold buildCacheM
  apply onlyQueries_bind
  · apply onlyQueries_of_bind (k := fun p => pure p.1)
    rw [TopCache.buildCached_bind_root, ← treehash_bind_root]
    exact onlyQueries_bind (onlyQueries_treehashM seed l tree none none h base) (fun _ => onlyQueries_pure _ _)
  · intro p; exact onlyQueries_pure _ _

theorem onlyQueries_row {P : Query → Prop} (act : Nat → OracleComp HashSpec Node)
    (ha : ∀ i, OnlyQueries P (act i)) (level : Nat) :
    ∀ fuel i cache, OnlyQueries P (TopCacheRows.row act level fuel i cache) := by
  intro fuel
  induction fuel with
  | zero => intros; exact onlyQueries_pure _ _
  | succ fuel ih =>
    intro i cache
    exact onlyQueries_bind (ha i) (fun nd => ih (i+1) (Function.update cache (level,i) nd))

theorem onlyQueries_layers {P : Query → Prop}
    (pair : Nat → Nat → Node → Node → OracleComp HashSpec (BitVec 256))
    (hp : ∀ i level a b, OnlyQueries P (pair i level a b)) (height : Nat) :
    ∀ fuel level cache, OnlyQueries P (TopCacheRows.layers pair height fuel level cache) := by
  intro fuel
  induction fuel with
  | zero => intros; exact onlyQueries_pure _ _
  | succ fuel ih =>
    intro level cache
    apply onlyQueries_bind
    · apply onlyQueries_row
      intro i
      exact onlyQueries_bind (hp i level _ _) (fun _ => onlyQueries_pure _ _)
    · intro next; exact ih (level+1) next

theorem onlyQueries_buildTopM (seed : BitVec 128) :
    OnlyQueries (fun q => queryTag q < 2) (buildTopRowsM seed) := by
  rw [buildTopRowsM_def]
  unfold TopCacheRows.buildRows
  apply onlyQueries_bind
  · apply onlyQueries_row
    intro i
    rw [map_eq_bind_pure_comp]
    apply onlyQueries_bind
    · unfold cacheLeafM
      split_ifs
      · exact onlyQueries_bind (onlyQueries_leafM _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
      · unfold padLeafM
        refine onlyQueries_bind ?_ (fun _ => ?_)
        · rw [onlyQueries_hQuery,queryTag_wirePrfHt]; decide
        · rw [onlyQueries_hQuery,wireWotsLeaf,queryTag_wireCircuit]; decide
    · intro ans; exact onlyQueries_pure _ _
  · intro cache
    apply onlyQueries_layers
    intro i level a b
    change OnlyQueries (fun q => queryTag q < 2) (hQuery (wireH 3 0 i level a b))
    rw [onlyQueries_hQuery,wireH,queryTag_wireCircuit]
    decide

theorem onlyQueries_layerSignM (cache : TopCache.Table) (seed : BitVec 128)
    (l tree leaf : Nat) (vf : Nat → Nat) :
    OnlyQueries (fun q => queryTag q < 2) (CarryScheme.layerSignM cache seed l tree leaf vf) := by
  unfold CarryScheme.layerSignM
  split_ifs
  · unfold cachedLayerM
    exact onlyQueries_bind (onlyQueries_leafSkipM _ _ _ _ _) (fun _ => onlyQueries_pure _ _)
  · exact onlyQueries_htLayerSignM _ _ _ _ _

theorem compBlocks_cachedLayerM_le (h : Hash) (seed : BitVec 128)
    (cache : TopCache.Table) (leaf : Nat) (vf : Nat → Nat) :
    compBlocks h (cachedLayerM seed cache leaf vf) ≤ 941 := by
  unfold cachedLayerM
  rw [compBlocks_return]
  exact compBlocks_leafSkipM_le h seed 3 0 leaf vf

/-- Initial tag-0/1 tree construction is permitted alongside PRF_msg (tag 2).
H_MSG and WOTS searches are still fresh; no prefix rejection is charged. -/
theorem loopInv_init_prefix (r0 : RVal) (msg : Message) (c : RCache)
    (hc : ∀ q, 3 ≤ queryTag q → c q = none) : LoopInv r0 msg c MemoPR.empty 0 0 where
  hmsg k _ _ := hc _ (by rw [queryTag_wireHMsg]; decide)
  hskip pos _ l _ _ q hq hne := absurd (hc q (by rw [queryTag_of_covL hq]; decide)) hne
  hdanger := by
    have he : dangerSet c MemoPR.empty = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun pos hmem => ?_
      obtain ⟨_, _, l, _, q, hq, hne⟩ := mem_dangerSet.mp hmem
      exact hne (hc q (by rw [queryTag_of_covL hq]; decide))
    rw [he]; simp
  hmemo := by simp [MemoPR.empty]

end ShrincsGolfCandidate.Bgs4.CarryBudgetInfra
