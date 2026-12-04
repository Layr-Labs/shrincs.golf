import ShrincsGolfCandidate.BigRung.Sec.LayerStatements

namespace ShrincsGolfCandidate.BigRung.Sec.LayerSplit

open ShrincsGolf OracleComp OracleSpec TapeDigest TapeSplit LayerStatements
open PrivateCoupling (SplitSpec SplitWorld Cache ordinary)

set_option backward.isDefEq.respectTransparency false

private def restWithLayer (cb : Cache) (tl : QueryCache HashSpec) : Cache :=
  fun input => if layerInput input then layerPart tl input else cb input

private theorem outsideLayer {input : PrivateEncoding.Input} (hd : digestInput input = true) :
    layerInput input = false := by
  rcases input with query | privateInput
  · have hq : Spec.classOf query = some .mdig := by simpa [digestInput] using hd
    simp [layerInput, hq]
  · rfl

private theorem merge3_digest_outer (cb : Cache) (rs : RState) (tl : QueryCache HashSpec) :
    merge3 (cb, rs, tl) = TapeSplit.merge (restWithLayer cb tl, rs) := by
  funext input
  by_cases hd : digestInput input = true
  · simp [merge3, TapeSplit.merge, hd, outsideLayer hd]
  · simp [merge3, TapeSplit.merge, hd, restWithLayer]

private theorem rest_lookup {input : PrivateEncoding.Input} (hd : digestInput input = false)
    (hl : layerInput input = false) (cb : Cache) (rs : RState) (tl : QueryCache HashSpec) :
    merge3 (cb, rs, tl) input = cb input := by
  simp [merge3, hl, merge_rest hd]

private theorem rest_write {input : PrivateEncoding.Input} (hd : digestInput input = false)
    (hl : layerInput input = false) (cb : Cache) (rs : RState) (tl : QueryCache HashSpec) (value : BitVec 256) :
    merge3 (cb.cacheQuery input value, rs, tl) = (merge3 (cb, rs, tl)).cacheQuery input value := by
  funext other
  by_cases heq : other = input
  · subst other
    simp only [rest_lookup hd hl, QueryCache.cacheQuery_self]
  · simp only [merge3, merge_cache_rest hd, QueryCache.cacheQuery_of_ne _ _ heq]

private theorem oracle_rest3 {input : PrivateEncoding.Input} (hd : digestInput input = false)
    (hl : layerInput input = false) (cb : Cache) (rs : RState) (tl : QueryCache HashSpec) :
    (SplitSpec.randomOracle input).run (merge3 (cb, rs, tl)) =
      (fun z : BitVec 256 × Cache => (z.1, merge3 (z.2, rs, tl))) <$> (SplitSpec.randomOracle input).run cb := by
  rw [randomOracle.run_eq, randomOracle.run_eq, rest_lookup hd hl]
  cases cb input with
  | some value => simp only [map_pure]
  | none =>
    simp only [map_bind, map_pure]
    exact bind_congr fun value => by rw [rest_write hd hl]

theorem ordinary_rest3 (sk : SecretKey) (query : SplitWorld.Domain) (hq : Routed3 (.inl (.inl query)))
    (cb : Cache) (rs : RState) (tl : QueryCache HashSpec) :
    (ordinary false sk query).run (merge3 (cb, rs, tl)) =
      (fun z : SplitWorld.Range query × Cache => (z.1, merge3 (z.2, rs, tl))) <$> (ordinary false sk query).run cb := by
  rcases query with coin | input
  · rw [PrivateCoupling.ordinary_coin, PrivateCoupling.ordinary_coin, map_bind]
    exact bind_congr fun _ => by rw [map_pure]
  · exact oracle_rest3 hq.1 hq.2 cb rs tl

private theorem layer_lookup {query : Query} (hq : Spec.classOf query = some .odig) (cb : Cache)
    (rs : RState) (tl : QueryCache HashSpec) : merge3 (cb, rs, tl) (.inl query) = tl query := by
  simp [merge3, layerInput, layerPart, hq]

private theorem layer_write {query : Query} (hq : Spec.classOf query = some .odig) (cb : Cache)
    (rs : RState) (tl : QueryCache HashSpec) (value : BitVec 256) :
    merge3 (cb, rs, tl.cacheQuery query value) = (merge3 (cb, rs, tl)).cacheQuery (.inl query) value := by
  funext other
  by_cases heq : other = .inl query
  · subst other
    simp only [layer_lookup hq, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ heq]
    rcases other with otherQuery | privateInput
    · have hne : otherQuery ≠ query := fun h => heq (by rw [h])
      simp only [merge3, layerPart, QueryCache.cacheQuery_of_ne _ _ hne]
    · rfl

private theorem oracle_layer3 {query : Query} (hq : Spec.classOf query = some .odig)
    (cb : Cache) (rs : RState) (tl : QueryCache HashSpec) :
    (SplitSpec.randomOracle (.inl query)).run (merge3 (cb, rs, tl)) =
      (fun z : BitVec 256 × QueryCache HashSpec => (z.1, merge3 (cb, rs, z.2))) <$> (HashSpec.randomOracle query).run tl := by
  rw [randomOracle.run_eq, randomOracle.run_eq, layer_lookup hq]
  cases tl query with
  | some value => simp only [map_pure]
  | none =>
    simp only [map_bind, map_pure]
    exact bind_congr fun value => by rw [layer_write hq]

variable {A : Type} (sk : SecretKey) (upd : SplitWorld.Domain → A → A)

theorem recorded_layer3 (hupd : ∀ i, layerInput i = true → ∀ a, upd (.inr i) a = a)
    {query : Query} (hq : Spec.classOf query = some .odig) (cb : Cache) (rs : RState)
    (tl : QueryCache HashSpec) (rec : A) :
    (recorded sk upd (.inr (.inl query))).run (merge3 (cb, rs, tl), rec) =
      (fun z : BitVec 256 × QueryCache HashSpec => (z.1, merge3 (cb, rs, z.2), rec)) <$>
        (HashSpec.randomOracle query).run tl := by
  rw [recorded_run, PrivateCoupling.ordinary_public, oracle_layer3 hq, Functor.map_map,
    hupd (.inl query) (by simp [layerInput, hq]) rec]

theorem recorded_digest3 (hupd : ∀ i, digestInput i = true → ∀ a, upd (.inr i) a = a)
    (n : ℕ) (op : Op) (hop : Routed (.inr op)) (cb : Cache) (rs : RState)
    (tl : QueryCache HashSpec) (rec : A) :
    (simulateQ (recorded sk upd) (realize n op)).run (merge3 (cb, rs, tl), rec) =
      (fun z : DigestSpec.Range op × RState => (z.1, merge3 (cb, z.2, tl), rec)) <$> (real n op).run rs := by
  simp only [merge3_digest_outer]
  rw [recorded_digest_only sk upd hupd _ (realize_only n op hop), realize_run sk n op hop, Functor.map_map]

end ShrincsGolfCandidate.BigRung.Sec.LayerSplit

#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerSplit.ordinary_rest3
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerSplit.recorded_layer3
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerSplit.recorded_digest3
