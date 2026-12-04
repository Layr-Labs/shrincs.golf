import ShrincsGolfCandidate.BigRung.Sec.LayerSplitCache

namespace ShrincsGolfCandidate.BigRung.Sec.LayerSplit

open ShrincsGolf OracleComp OracleSpec TapeSearch TapeDigest TapeSplit LayerDigest LayerPlain LayerStatements
open PrivateCoupling (SplitWorld Cache)

set_option backward.isDefEq.respectTransparency false

section Steps

variable {A : Type} (sk : SecretKey) (upd : SplitWorld.Domain → A → A)
variable (hl : ∀ i, layerInput i = true → ∀ a, upd (.inr i) a = a)
include hl

private theorem search_layer3 (accept : BitVec 256 → Prop) [DecidablePred accept] (points : ℕ → Query)
    (hpoints : ∀ ctr, Spec.classOf (points ctr) = some .odig) (n : ℕ) (cb : Cache) (rs : RState)
    (tl : QueryCache HashSpec) (rec : A) :
    (simulateQ (recorded sk upd) (splitSearch accept points n)).run (merge3 (cb, rs, tl), rec) =
      (fun z : Transcript × QueryCache HashSpec => (z.1, merge3 (cb, rs, z.2), rec)) <$>
        (lazySearch accept points n).run tl := by
  induction n generalizing points tl with
  | zero => rw [splitSearch, lazySearch_zero, simulateQ_pure, StateT.run_pure, StateT.run_pure, map_pure]
  | succ n ih =>
    rw [splitSearch, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, recorded_layer3 sk upd hl (hpoints 0),
      lazySearch_succ, StateT.run_bind, bind_map_left, map_bind]
    refine bind_congr fun result => ?_
    by_cases hy : accept result.1
    · simp only [hy, if_true, simulateQ_pure, StateT.run_pure, map_pure]
    · simp only [hy, if_false, simulateQ_map, StateT.run_map, Functor.map_map]
      rw [ih (fun ctr => points (ctr + 1)) (fun ctr => hpoints (ctr + 1)) result.2, Functor.map_map]

private theorem layer_early3 (n : ℕ) (op : LOp) (hop : Routed3 (.inl (.inr op))) (cb : Cache)
    (rs : RState) (tl : QueryCache HashSpec) (rec : A) :
    (simulateQ (recorded sk upd) (realizeLayerEarly n op)).run (merge3 (cb, rs, tl), rec) =
      (fun z : LayerSpec.Range op × QueryCache HashSpec => (z.1, merge3 (cb, rs, z.2), rec)) <$>
        (plain n op).run tl := by
  cases op with
  | request key =>
    exact search_layer3 sk upd hl (LAccept key) (lpts key) (fun _ => Spec.classOf_odig ..) n cb rs tl rec
  | probe query supplied =>
    change _ = _ <$> plainProbe n query supplied tl
    cases ht : target query supplied with
    | none =>
      simp only [realizeLayerEarly, plainProbe, ht]
      rw [simulateQ_spec_query, recorded_layer3 sk upd hl hop]
      rfl
    | some key =>
      simp only [realizeLayerEarly, plainProbe, ht]
      rw [simulateQ_bind, StateT.run_bind,
        search_layer3 sk upd hl (LAccept key) (lpts key) (fun _ => Spec.classOf_odig ..), bind_map_left, map_bind]
      refine bind_congr fun result => ?_
      rw [simulateQ_spec_query, recorded_layer3 sk upd hl hop]
      rfl

private theorem split_step3 (hd : ∀ i, digestInput i = true → ∀ a, upd (.inr i) a = a)
    (nD nL : ℕ) (query : ((SplitWorld + LayerSpec) + DigestSpec).Domain) (hq : Routed3 query)
    (cb : Cache) (rec : A) (tl : QueryCache HashSpec) (rs : RState) :
    Prod.map id merge3R <$>
      ((((recorded sk upd).parallelStateT (plain nL)).parallelStateT (real nD)) query).run (((cb, rec), tl), rs) =
      (simulateQ (recorded sk upd) (compile3 nD (realizeLayerEarly nL) query)).run (merge3 (cb, rs, tl), rec) := by
  rcases query with (base | lop) | dop
  · simp only [compile3, simulateQ_spec_query, QueryImpl.parallelStateT, StateT.run_mk, recorded_run, Functor.map_map]
    rw [recorded_run, ordinary_rest3 sk base hq, Functor.map_map]
    rfl
  · simp only [compile3, QueryImpl.parallelStateT, StateT.run_mk, Functor.map_map, layer_early3 sk upd hl nL lop hq]
    rfl
  · have hop : Routed (.inr dop) := by cases dop <;> exact hq
    simp only [compile3, QueryImpl.parallelStateT, StateT.run_mk, Functor.map_map, recorded_digest3 sk upd hd nD dop hop]
    rfl

end Steps

theorem layerSplitRun : LayerSplitRun := by
  intro A sk upd hd hl nD nL α P hP cb rec tl rs
  induction P using OracleComp.inductionOn generalizing cb rec tl rs with
  | pure result =>
    rw [simulateQ_pure, simulateQ_pure, StateT.run_pure, simulateQ_pure, StateT.run_pure, map_pure]
    rfl
  | query_bind query cont ih =>
    obtain ⟨hq, hc⟩ := hP
    rw [run_simulateQ_query_bind, map_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_bind,
      StateT.run_bind, ← split_step3 sk upd hl hd nD nL query hq cb rec tl rs, bind_map_left]
    refine bind_congr fun step => ?_
    exact ih step.1 (hc step.1) step.2.1.1.1 step.2.1.1.2 step.2.1.2 step.2.2

end ShrincsGolfCandidate.BigRung.Sec.LayerSplit

#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerSplit.layerSplitRun
