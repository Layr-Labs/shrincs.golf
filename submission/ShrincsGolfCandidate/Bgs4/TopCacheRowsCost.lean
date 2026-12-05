import ShrincsGolfCandidate.Bgs4.TopCacheRows

namespace ShrincsGolfCandidate.Bgs4.TopCacheRows
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4 Scheme TopCache
open scoped BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem cost_row (h : Hash) (act : Nat → OracleComp HashSpec Node) (level : Nat) :
    ∀ fuel start cache,
      compBlocks h (row act level fuel start cache) =
        ∑ j ∈ Finset.range fuel, compBlocks h (act (start + j)) := by
  intro fuel
  induction fuel with
  | zero => intros; simp [row, compBlocks_pure]
  | succ fuel ih =>
    intro start cache
    rw [row, compBlocks_bind, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have he : ∀ j, start + 1 + j = start + (j + 1) := by omega
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem cost_layers (h : Hash)
    (pair : Nat → Nat → Node → Node → OracleComp HashSpec (BitVec 256))
    (hp : ∀ i level a b, compBlocks h (pair i level a b) = 1) (height : Nat) :
    ∀ fuel level cache,
      compBlocks h (layers pair height fuel level cache) =
        ∑ j ∈ Finset.range fuel, 2 ^ (height - (level + j + 1)) := by
  intro fuel
  induction fuel with
  | zero => intros; simp [layers, compBlocks_pure]
  | succ fuel ih =>
    intro level cache
    rw [layers, compBlocks_bind, ih, cost_row]
    simp only [parentAction, compBlocks_bind, compBlocks_pure, Nat.add_zero, hp,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have he : ∀ j, level + 1 + j + 1 = level + (j + 1) + 1 := by omega
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

end ShrincsGolfCandidate.Bgs4.TopCacheRows

namespace ShrincsGolfCandidate.Bgs4.TopCacheScheme
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4 Scheme Wire TopCacheRows
open scoped BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

@[irreducible] def buildTopRowsM (seed : BitVec 128) : OracleComp HashSpec TopCache.Table :=
  buildRows (cacheLeafM seed 3 0) (cachePairM 3 0) 9

theorem buildTopRowsM_def (seed : BitVec 128) :
    buildTopRowsM seed = buildRows (cacheLeafM seed 3 0) (cachePairM 3 0) 9 := by
  unfold buildTopRowsM; rfl

theorem buildTopRows_correct (h : Hash) (seed : BitVec 128) :
    Correct h seed (evalWithAnswerFn h (buildTopRowsM seed)) := by
  rw [buildTopRowsM_def]
  intro level index hl hi
  have hc := buildRows_correct h (cacheLeafM seed 3 0) (cachePairM 3 0) 9 level index hl hi
  exact hc.trans (congrArg merkleNodeOf (eval_build_eq_treehash h seed 3 0 level index))

theorem compBlocks_cacheLeafM (h : Hash) (seed : BitVec 128) (l tree i : Nat) :
    compBlocks h (cacheLeafM seed l tree i) = if i < htN l then htLeafBlocks l else htPadBlocks l := by
  unfold cacheLeafM
  split_ifs
  · rw [compBlocks_bind, compBlocks_leafM _ _ _ _ _ _ (by trivial), compBlocks_pure, Nat.add_zero]
  · exact compBlocks_padLeafM _ _ _ _ _

theorem compBlocks_buildTopRowsM (h : Hash) (seed : BitVec 128) :
    compBlocks h (buildTopRowsM seed) = KEYGEN_PAD_BLOCKS := by
  rw [buildTopRowsM_def, buildRows, compBlocks_bind, cost_row, cost_layers]
  · simp only [map_eq_bind_pure_comp, compBlocks_bind, Function.comp_apply, compBlocks_pure, compBlocks_cacheLeafM, Nat.zero_add, htN, htLeafBlocks, htPadBlocks,
      htWotsLeafBlocks]
    decide +kernel
  · intro i level a b
    rw [cachePairM, compBlocks_hQuery, blocks_wireH]

end ShrincsGolfCandidate.Bgs4.TopCacheScheme
