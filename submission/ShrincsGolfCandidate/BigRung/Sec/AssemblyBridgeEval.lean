import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.AssemblyBridgeSources

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

open ShrincsGolf OracleComp OracleSpec
open Sites BlindRates AssemblyGame PrivateEncoding PrivateCoupling
open LayerDigest (LState)
open TapeDigest (DState)

set_option backward.isDefEq.respectTransparency false

private theorem publicCache_update (cache : Cache) (q : Query) (answer : BitVec 256) :
    publicCache (cache.cacheQuery (.inl q) answer) = (publicCache cache).cacheQuery q answer := by
  funext other
  by_cases eq : other = q
  · subst other
    simp [publicCache, QueryCache.cacheQuery_self]
  · change cache.cacheQuery (.inl q) answer (.inl other) = _
    rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using eq), QueryCache.cacheQuery_of_ne _ _ eq]
    rfl

theorem public_random (cache : Cache) (q : Query) :
    Prod.map id publicCache <$> (SplitSpec.randomOracle (.inl q)).run cache =
      (HashSpec.randomOracle q).run (publicCache cache) := by
  rw [randomOracle.run_eq, randomOracle.run_eq, show publicCache cache q = cache (.inl q) from rfl]
  cases cache (.inl q) <;> simp only [map_bind, map_pure, Prod.map, id_eq, publicCache_update]

private theorem wire_no_key (sk : SecretKey) (v : Site) (acc : Table sites.Site) (hv : sites.kind v ≠ .source) :
    guessesKey sk (.inl (sites.wire v acc)) = false := by
  apply guessesKey_eq_false_of_keyRate
  rw [keyRate, classOf_wire v acc hv]
  cases v <;> first | rfl | exact False.elim (hv rfl)

private theorem wire_step (sk : SecretKey) (q : Query) (cache : Cache) (bad : Bool) (ls : LState) (ds : DState) :
    (simulateQ (splitHandler sk) (publicR q)).run (((cache, bad), ls), ds) =
      (fun z : BitVec 256 × Cache => (z.1, (((z.2, bad || guessesKey sk (.inl q)), ls), ds))) <$>
        (SplitSpec.randomOracle (.inl q)).run cache := by
  rw [publicR, simulateQ_spec_query]
  simp only [splitHandler, QueryImpl.parallelStateT, StateT.run_mk, monitored_run, ordinary_public,
    flag, Functor.map_map]
  rfl

theorem eval_public (sk : SecretKey) (todo : List sites.Site) (hn : ∀ v ∈ todo, sites.kind v ≠ .source)
    (acc : Table sites.Site) (cache : Cache) (bad : Bool) (ls : LState) (ds : DState) :
    Prod.map id visible <$> (simulateQ (splitHandler sk) (simulateQ worldR (Circuit.eval sites todo acc))).run
      (((cache, bad), ls), ds) =
      (fun z : Table sites.Site × QueryCache HashSpec => (z.1, (((z.2, bad), ls), ds))) <$>
        (simulateQ Circuit.lazyWorld (Circuit.eval sites todo acc)).run (publicCache cache) := by
  induction todo generalizing acc cache with
  | nil => simp [Circuit.eval, visible]
  | cons v tail ih =>
    have hv := wire_no_key sk v acc (hn v (List.mem_cons_self ..))
    simp only [Circuit.eval, map_bind, simulateQ_bind, StateT.run_bind,
      Circuit.hashCall, simulateQ_spec_query, worldR, wire_step, hv, Bool.or_false, bind_map_left]
    rw [show Circuit.lazyWorld (.inr (sites.wire v acc)) = HashSpec.randomOracle (sites.wire v acc) from rfl,
      ← public_random cache (sites.wire v acc), bind_map_left]
    exact bind_congr fun z => ih (fun w hw => hn w (List.mem_cons_of_mem _ hw)) _ z.2

end ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge.eval_public
