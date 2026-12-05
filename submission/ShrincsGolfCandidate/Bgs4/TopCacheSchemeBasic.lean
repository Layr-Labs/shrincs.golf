import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.TopCacheProof

/-! Full top-tree cache, including the 96 secret pad leaves. -/
namespace ShrincsGolfCandidate.Bgs4.TopCacheScheme

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire

/-- The precomputation uses full leaf chains, with no saved signing position. -/
def cacheLeafM (seed : BitVec 128) (l tree base : Nat) : OracleComp HashSpec (BitVec 256) := do
  if base < htN l then
    let p ← leafM seed l tree base none
    pure p.1
  else padLeafM seed l tree base

def cachePairM (l tree base h : Nat) (left right : Node) : OracleComp HashSpec (BitVec 256) :=
  hQuery (wireH l tree base h left right)

theorem treehash_bind_root {α : Type} (seed : BitVec 128) (l tree : Nat) :
    ∀ h base (k : BitVec 256 → OracleComp HashSpec α),
      (treehashM seed l tree none none h base >>= fun p => k p.1) =
        (TopCache.build (cacheLeafM seed l tree) (cachePairM l tree) h base >>= k) := by
  intro h
  induction h with
  | zero =>
    intro base k
    simp only [treehashM, TopCache.build, cacheLeafM]
    split_ifs <;> simp only [bind_assoc, pure_bind]
  | succ h ih =>
    intro base k
    simp only [treehashM, TopCache.build, cachePairM, bind_assoc, pure_bind]
    trans treehashM seed l tree none none h (2 * base) >>= fun p =>
      TopCache.build (cacheLeafM seed l tree) (cachePairM l tree) h (2 * base + 1) >>= fun right =>
        hQuery (wireH l tree base h (merkleNodeOf p.1) (merkleNodeOf right)) >>= k
    · apply bind_congr
      rintro ⟨left, auth, saved⟩
      simpa only [bind_assoc, pure_bind] using ih (2 * base + 1)
        (fun right => hQuery (wireH l tree base h (merkleNodeOf left) (merkleNodeOf right)) >>= k)
    · exact ih (2 * base) (fun left =>
        TopCache.build (cacheLeafM seed l tree) (cachePairM l tree) h (2 * base + 1) >>= fun right =>
          hQuery (wireH l tree base h (merkleNodeOf left) (merkleNodeOf right)) >>= k)

theorem eval_build_eq_treehash (oracle : Hash) (seed : BitVec 128) (l tree h base : Nat) :
    evalWithAnswerFn oracle (TopCache.build (cacheLeafM seed l tree) (cachePairM l tree) h base) =
      (evalWithAnswerFn oracle (treehashM seed l tree none none h base)).1 := by
  have he := congrArg (evalWithAnswerFn oracle)
    (treehash_bind_root seed l tree h base (fun x => pure x))
  simpa only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] using he.symm

theorem compBlocks_return {α β : Type} (oracle : Hash) (p : OracleComp HashSpec α) (f : α → β) :
    compBlocks oracle (p >>= fun x => pure (f x)) = compBlocks oracle p := by
  rw [compBlocks_bind, compBlocks_pure, Nat.add_zero]

theorem compBlocks_cached_eq_treehash (oracle : Hash) (seed : BitVec 128)
    (l tree height h base : Nat) (cache : TopCache.Table) :
    compBlocks oracle (TopCache.buildCached (cacheLeafM seed l tree) (cachePairM l tree) height h base cache) =
      compBlocks oracle (treehashM seed l tree none none h base) := by
  have hcache := congrArg (compBlocks oracle)
    (TopCache.buildCached_bind_root (cacheLeafM seed l tree) (cachePairM l tree) height h base
      cache (fun x => pure x))
  have htree := congrArg (compBlocks oracle)
    (treehash_bind_root seed l tree h base (fun x => pure x))
  simp only [compBlocks_return] at hcache htree
  exact hcache.trans htree.symm

/-- Cache projection without reducing a concrete full tree during kernel checking. -/
def buildCacheM (seed : BitVec 128) (l tree height h base : Nat) : OracleComp HashSpec TopCache.Table := do
  let res ← TopCache.buildCached (cacheLeafM seed l tree) (cachePairM l tree) height h base (fun _ => 0)
  pure res.2

theorem eval_buildCacheM_lookup (oracle : Hash) (seed : BitVec 128)
    (l tree height h base level index : Nat)
    (hk : TopCache.InSubtree h base (level, index)) :
    evalWithAnswerFn oracle (buildCacheM seed l tree height h base) (level, index) =
      merkleNodeOf (evalWithAnswerFn oracle (treehashM seed l tree none none level index)).1 := by
  unfold buildCacheM
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [TopCache.eval_buildCached_correct oracle _ _ _ _ _ _ _ hk, eval_build_eq_treehash]

theorem compBlocks_buildCacheM (oracle : Hash) (seed : BitVec 128)
    (l tree height h base : Nat) :
    compBlocks oracle (buildCacheM seed l tree height h base) =
      compBlocks oracle (treehashM seed l tree none none h base) := by
  unfold buildCacheM
  rw [compBlocks_return, compBlocks_cached_eq_treehash]

end ShrincsGolfCandidate.Bgs4.TopCacheScheme
