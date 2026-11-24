import ShrincsGolfCandidate.ShrincsSecurityOracleExt
/-! Eliminate an initial, possibly infinite lazy-oracle cache before evaluating an adaptive program against a fixed residual table. -/
namespace ShrincsGolfCandidate.ShrincsSecuritySeededOracle
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityOracleEmbedding ShrincsSecurityOracleExt
open ShrincsSecurityPlantedTable (Cache Spec)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
variable {D : Type} [DecidableEq D]

def intercept (seed : Cache D) : QueryImpl (Model D) (OracleComp (Model D))
  | .inl n => query (spec := Model D) (.inl n)
  | .inr u => match seed u with
    | some y => pure y
    | none => query (spec := Model D) (.inr u)

def overlay (seed c : Cache D) : Cache D := fun u => (seed u).or (c u)

private theorem store (seed c : Cache D) (u : D) (y : BitVec 256) (h : seed u = none) :
    (overlay seed c).cacheQuery u y = overlay seed (c.cacheQuery u y) := by
  funext w
  by_cases hw : w = u
  · subst w; simp [overlay,h]
  · simp only [QueryCache.cacheQuery_of_ne _ _ hw,overlay]

theorem joint {α : Type} (seed c : Cache D) (p : OracleComp (Model D) α) :
    (simulateQ (shared D) p).run (overlay seed c) =
    (fun z => (z.1,overlay seed z.2)) <$> (simulateQ (shared D) (simulateQ (intercept seed) p)).run c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind q k ih =>
    rw [simulateQ_query_bind,StateT.run_bind,simulateQ_query_bind,simulateQ_bind,StateT.run_bind,map_bind]
    cases q with
    | inl n =>
      change ((query (spec := unifSpec) n >>= fun y => pure (y,overlay seed c)) >>= _) =
        ((simulateQ (shared D) (query (spec := Model D) (.inl n))).run c >>= _)
      rw [simulateQ_HasQuery_query]
      change _ = ((query (spec := unifSpec) n >>= fun y => pure (y,c)) >>= _)
      simp only [bind_assoc,pure_bind]; apply bind_congr; exact fun y => ih y c
    | inr u =>
      change (((Spec D).randomOracle u).run (overlay seed c) >>= _) =
        ((simulateQ (shared D) (intercept seed (.inr u))).run c >>= _)
      rw [randomOracle.run_eq]
      cases hs : seed u with
      | some y =>
        simp only [overlay,hs,Option.or,intercept,simulateQ_pure,StateT.run_pure,pure_bind]
        exact ih y c
      | none =>
        simp only [intercept,hs,simulateQ_HasQuery_query]
        change _ = (((Spec D).randomOracle u).run c >>= _)
        rw [randomOracle.run_eq]
        simp only [overlay,hs,Option.or]
        cases hc : c u with
        | some y => simp only [pure_bind]; exact ih y c
        | none =>
          simp only [bind_assoc,pure_bind]
          apply bind_congr; intro y
          exact (store seed c u y hs).symm ▸ ih y (c.cacheQuery u y)

theorem eliminate {α : Type} (seed : Cache D) (p : OracleComp (Model D) α) :
    (simulateQ (shared D) p).run' seed =
    (simulateQ (shared D) (simulateQ (intercept seed) p)).run' ∅ := by
  have empty : overlay seed ∅ = seed := by funext u; cases h : seed u <;> simp [overlay,h]
  conv_lhs => rw [StateT.run'_eq,← empty,joint]
  rw [Functor.map_map,StateT.run'_eq]

theorem against {α : Type} (seed : Cache D) (f : D → BitVec 256) (p : OracleComp (Model D) α) :
    simulateQ (fixed f) (simulateQ (intercept seed) p) =
    simulateQ (fixed fun u => (seed u).getD (f u)) p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [simulateQ_query_bind,simulateQ_bind,simulateQ_query_bind]
    cases q with
    | inl n =>
      change (simulateQ (fixed f) (query (spec := Model D) (.inl n)) >>= _) = (query (spec := unifSpec) n >>= _)
      rw [simulateQ_HasQuery_query]; exact bind_congr ih
    | inr u => cases h : seed u <;> simp [intercept,h,fixed,ih]

theorem ext {α : Type} [Countable D] (seed : Cache D) (p q : OracleComp (Model D) α)
    (he : ∀ f : D → BitVec 256, 𝒮[simulateQ (fixed fun u => (seed u).getD (f u)) p] = 𝒮[simulateQ (fixed f) q]) :
    𝒮[(simulateQ (shared D) p).run' seed] = 𝒮[(simulateQ (shared D) q).run' ∅] := by
  rw [eliminate]
  apply shared_ext
  intro f; rw [against]; exact he f

end ShrincsGolfCandidate.ShrincsSecuritySeededOracle
#print axioms ShrincsGolfCandidate.ShrincsSecuritySeededOracle.ext
