import ShrincsGolfCandidate.F139_2846.Machine.SignGluePrelude
import ShrincsGolfCandidate.F139_2846.Machine.SignGluePreludeSpec

namespace ShrincsGolfCandidate.F139_2846.Machine.SignGlue

open ShrincsGolf OracleComp
open BgsCode DigitsCarry Requests Spec Base

set_option maxRecDepth 2200
set_option maxHeartbeats 150000

private theorem eval_query (h : Hash) (q : Query) :
    evalWithAnswerFn h (qQuery q) = h q := rfl

private theorem prf_blocks (sk : Node) (msg : Message) : (reqPrfMsg sk msg).blocks = 1 := rfl

private theorem message_bill (h : Hash) (sk : SecretKey) (msg : Message) :
    (signSearchCostsF h sk msg).1 = searchCalls SignMessageLoop.limit (messageCounter h sk msg) := rfl

private theorem baseSalt_eq (h : Hash) (sk : SecretKey) (msg : Message) :
    baseSalt h sk msg = saltOf (h (reqPrfMsg (skPrfOf sk) msg)) := rfl

private theorem prf_bounded (sk : Node) (msg : Message) :
    AllQueriesBounded (qQuery (reqPrfMsg sk msg)) :=
  ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩

attribute [local irreducible] reqPrfMsg topHalfF findFtsCtrF findCtrAux findCtrSteps
  SignTreeCache.build WotsSignIdeal.search evalWithAnswerFn qBlocks Spec.hashCalls signSearchCostsF

private theorem eval_cache (h : Hash) (seed : Node) :
    CacheRefines h seed (evalWithAnswerFn h (SignTreeCache.build seed 3 0#64 8 0)) := by
  intro j hj i hi
  exact (SignTreeCache.eval_node h seed 3 0#64 8 0 j i hj hi).trans
    (congrArg (xmssNodeMF h seed 3 0#64 j) (by simp only [Nat.zero_mul, Nat.zero_add]))

private theorem cache_halves {h : Hash} {seed : Node} {cache : SignTreeCache.Tree}
    (hc : CacheRefines h seed cache) :
    cache.node 7 0 = topHalfF h seed 0 ∧ cache.node 7 1 = topHalfF h seed 1 := by
  unfold topHalfF
  exact ⟨hc 7 (by decide) 0 (by decide), hc 7 (by decide) 1 (by decide)⟩

private theorem eval_search (h : Hash) (salt : Salt) (msg : Message) (cache : SignTreeCache.Tree) :
    evalWithAnswerFn h (cachedSearch salt msg cache) =
      (findFtsCtrF h salt msg (topTarget (cache.node 7 1))
        (topTarget (cache.node 7 0))).map (fun i =>
          let folded := foldSalt salt i
          ⟨folded, h (reqHMsgFolded folded msg), cache⟩) := by
  simp only [cachedSearch, findFtsCtrF, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    WotsSignIdeal.eval_search, Option.map_map, Function.comp_def]

private theorem cache_output (h : Hash) (sk : SecretKey) (msg : Message)
    (cache : SignTreeCache.Tree) (hc : CacheRefines h (skSeedOf sk) cache) :
    AcceptedRefines h sk msg (messageCounter h sk msg)
      (evalWithAnswerFn h (cachedSearch (baseSalt h sk msg) msg cache)) := by
  obtain ⟨hleft, hright⟩ := cache_halves hc
  have he := eval_search h (baseSalt h sk msg) msg cache
  rw [hleft, hright] at he
  change _ = (messageCounter h sk msg).map _ at he
  rw [he]
  cases messageCounter h sk msg
  · trivial
  · exact ⟨rfl, rfl, hc⟩

private theorem prelude_output (h : Hash) (sk : SecretKey) (msg : Message) :
    AcceptedRefines h sk msg (messageCounter h sk msg)
      (evalWithAnswerFn h (preludeWithCache sk msg)) := by
  simp only [preludeWithCache, afterSalt, evalWithAnswerFn_bind, eval_query]
  exact cache_output h sk msg _ (eval_cache h (skSeedOf sk))

private theorem cache_cost (h : Hash) (sk : SecretKey) (msg : Message)
    (cache : SignTreeCache.Tree) (hc : CacheRefines h (skSeedOf sk) cache) :
    qBlocks h (cachedSearch (baseSalt h sk msg) msg cache) = (signSearchCostsF h sk msg).1 ∧
      Spec.hashCalls h (cachedSearch (baseSalt h sk msg) msg cache) = (signSearchCostsF h sk msg).1 := by
  obtain ⟨hleft, hright⟩ := cache_halves hc
  have hCost := WotsSignIdeal.search_cost h (baseSalt h sk msg) msg
    (topTarget (cache.node 7 1)) (topTarget (cache.node 7 0)) SignMessageLoop.limit 0
  rw [findCtrSteps_zero] at hCost
  simp only [cachedSearch, qBlocks_bind, Base.hashCalls_bind, qBlocks_pure, Base.hashCalls_pure,
    Nat.add_zero, hleft, hright, message_bill, messageCounter, findFtsCtrF] at hCost ⊢
  exact hCost

private theorem prelude_cost (h : Hash) (sk : SecretKey) (msg : Message) :
    qBlocks h (preludeWithCache sk msg) = 1 + KEYGEN_COMPS + (signSearchCostsF h sk msg).1 ∧
      Spec.hashCalls h (preludeWithCache sk msg) = 1 + KEYGEN_CALLS + (signSearchCostsF h sk msg).1 := by
  have htree := SignTreeCache.top_cost h (skSeedOf sk)
  have hsearch := cache_cost h sk msg _ (eval_cache h (skSeedOf sk))
  simp only [preludeWithCache, afterSalt, qBlocks_bind, Base.hashCalls_bind, eval_query,
    qBlocks_qQuery, Base.hashCalls_qQuery, prf_blocks, htree.1, htree.2, ← baseSalt_eq,
    hsearch.1, hsearch.2, Nat.add_assoc, and_self]

private theorem prelude_bounded (sk : SecretKey) (msg : Message) :
    AllQueriesBounded (preludeWithCache sk msg) := by
  unfold preludeWithCache
  refine allQueriesBounded_bind (prf_bounded (skPrfOf sk) msg) fun r => ?_
  unfold afterSalt
  refine allQueriesBounded_bind (SignTreeCache.build_bounded (skSeedOf sk) 3 0#64 8 0) fun cache => ?_
  unfold cachedSearch
  exact allQueriesBounded_bind (WotsSignIdeal.search_bounded (saltOf r) msg
    (topTarget (cache.node 7 1)) (topTarget (cache.node 7 0)) _ _) fun _ => trivial

/-- The prelude's oracle facts, in the same result type as the machine
simulation that retains the answer pointer. -/
def preludeComputation : PreludeComputation :=
  ⟨preludeWithCache, prelude_output, prelude_cost, prelude_bounded⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignGlue
