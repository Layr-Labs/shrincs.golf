/-
GAME stream (blind side), hop H5 of `big/HOPS.md`, abstract over the scheme: the honest structure of
a system of sites as a planted circuit.

`Sec/BlindSitesLazy` compares the blind game with the real game `realLaw`, in which the labels of
the sites are a uniform table `g` drawn before the game and the oracle is "the table at the honest
inputs of the sites, the lazy random oracle elsewhere". This file shows that `realLaw` IS the game
in which every label is computed by a call to ONE lazy random oracle.

* `Order S order`: an evaluation order of the system: the sites that are not sources, each once, no
  site before one of its parents. `rankOrder S rank` is such an order for every rank that falls
  along the parents (`rankOrder_order`).
* `eval S order start`: ONE program over the contract's world. From a table `start` (only its
  entries at the sources are used: the chain starts, independent values once the secret-key calls
  are idealised, hop H2), visit the listed sites in order; at a site `v` ask the oracle at the
  honest input `S.wire v acc` for the labels computed so far and store the full answer as the label
  of `v`.
* Under a fixed hash function `H` the program returns `evalFixed S H order start` (`fixed_eval`),
  the honest table of `H`: its entries at the sources are those of `start`, and at every other site
  the label is `H` of the site's honest input for the table itself (`evalFixed_honest`). Such a
  table is unique if the parent relation is well founded (`Honest.unique`): this is how the honest
  values of a specification are identified with it.
* `eval_planted`: a uniform table of start values, then the evaluation against the lazy random
  oracle from the empty cache, give a pair (table, oracle cache) with the law of `(g, planted S g)`
  for a uniform table `g`. The honest inputs of different sites differ (`addr_wire`), so every
  answer is a fresh uniform sample that can be read off a uniform table (`eval_sampled`, by
  resampling one coordinate at a time); what the evaluation computes from the answers is a function
  of that table (`replay_order`); start values glued into a uniform table give a uniform table
  (`glue_uniform`).
* `seeded`: for every table, the lazy oracle started on the cache `planted S g` (disclosures and
  node-label reads answered by the table) is the game `realLazy S slots g` from the empty cache.
* `honest_eq_real`: `𝒮[honestLaw S slots order a] = 𝒮[realLaw S slots a]`, an exact equality of
  laws for every adversary, where `honestLaw` is the law of `honestGame` (draw the start values,
  evaluate every site by oracle calls, run the adversary: coins and hash calls to the same world,
  disclosures and node-label reads from the computed table) against the lazy oracle.
* `honest_transfer`: the same for ANY program over the world that, for every fixed hash function
  and every table of start values, has the law of the label-reading game on the honest table. This
  is the form in which a game whose honest programs recompute what they need is replaced by the
  planted game: the label-reading forms of key generation and signing are statements for one hash
  function at a time.
* `sites_honest`: `BlindSitesLazy.sites_lazy` for the honest game.

What this file does NOT contain: the scheme instance (`Sec/CircuitScheme`); the label-reading forms
of key generation and signing, i.e. the hypothesis of `honest_transfer` for the scheme
(`Sec/Labels`); the secret-key calls behind the start values (hop H2); the classes ODIG and MDIG.
-/
import ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy
import ShrincsGolfCandidate.BigRung.SecBase.FiniteTable

namespace ShrincsGolfCandidate.BigRung.Sec.Circuit

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.BlindSystem
  ShrincsGolfCandidate.BigRung.Sec.BlindSites ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy

set_option backward.isDefEq.respectTransparency false

/-! ### The contract's world and one hash call -/

/-- The contract's world oracle (`ShrincsGolf/Oracle.lean`, `countedOracle` without the count):
coins are forwarded, the hash is the lazy random oracle. -/
abbrev lazyWorld : QueryImpl World (StateT (QueryCache HashSpec) ProbComp) :=
  unifFwdImpl HashSpec + HashSpec.randomOracle

/-- One hash call of a program over the world. -/
def hashCall (q : Query) : OracleComp World (BitVec 256) := liftM (World.query (.inr q))

/-- A hash call against the world oracle is a call of the lazy random oracle. -/
theorem run_hashCall_bind {α : Type} (q : Query) (k : BitVec 256 → OracleComp World α)
    (c : QueryCache HashSpec) :
    (simulateQ lazyWorld (hashCall q >>= k)).run c =
      (HashSpec.randomOracle q).run c >>= fun z => (simulateQ lazyWorld (k z.1)).run z.2 := by
  unfold hashCall
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rfl

/-- A hash call under a fixed hash function returns the value of the function. -/
theorem fixed_hashCall_bind {α : Type} (H : Hash) (q : Query)
    (k : BitVec 256 → OracleComp World α) :
    simulateQ (SecBase.FiniteTable.fixed H) (hashCall q >>= k) =
      simulateQ (SecBase.FiniteTable.fixed H) (k (H q)) := by
  unfold hashCall
  simp only [simulateQ_bind, simulateQ_spec_query, SecBase.FiniteTable.fixed, pure_bind]

variable {S : SiteSystem} {Disc : Type}

/-! ### Evaluation orders -/

/-- An evaluation order of a system of sites: the sites that are not sources, each exactly once,
such that no listed site is a parent of a site listed before it; no site is its own parent. -/
structure Order (S : SiteSystem) (order : List S.Site) : Prop where
  /-- No site is listed twice. -/
  nodup : order.Nodup
  /-- No source is listed. -/
  not_source : ∀ v ∈ order, S.kind v ≠ .source
  /-- Every site that is not a source is listed. -/
  complete : ∀ v, S.kind v ≠ .source → v ∈ order
  /-- A site listed after another is not one of its parents. -/
  sorted : order.Pairwise fun u v => v ∉ S.parents u
  /-- No site is its own parent. -/
  irrefl : ∀ v, v ∉ S.parents v

/-- The sites that are not sources, sorted by a rank. -/
noncomputable def rankOrder (S : SiteSystem) (rank : S.Site → ℕ) : List S.Site :=
  ((Finset.univ.filter fun v : S.Site => S.kind v ≠ .source).toList).mergeSort
    fun u v => decide (rank u ≤ rank v)

/-- If a rank falls from every site to each of its parents, sorting by the rank gives an evaluation
order. -/
theorem rankOrder_order (rank : S.Site → ℕ)
    (hrank : ∀ u v, u ∈ S.parents v → rank u < rank v) : Order S (rankOrder S rank) where
  nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  not_source v hv := by
    have h := Finset.mem_toList.mp (List.mem_mergeSort.mp hv)
    exact (Finset.mem_filter.mp h).2
  complete v hv :=
    List.mem_mergeSort.mpr (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))
  sorted := by
    have h := List.pairwise_mergeSort (le := fun u v : S.Site => decide (rank u ≤ rank v))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hab hbc)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact Nat.le_total _ _)
      (Finset.univ.filter fun v : S.Site => S.kind v ≠ .source).toList
    refine h.imp fun {u v} huv hv => ?_
    have h1 : rank u ≤ rank v := by simpa only [decide_eq_true_eq] using huv
    exact absurd (hrank v u hv) (not_lt.mpr h1)
  irrefl v hv := lt_irrefl _ (hrank v v hv)

/-! ### The honest evaluation -/

/-- **The honest evaluation.** Visit the listed sites in order: at a site `v` ask the oracle at the
honest input of `v` for the current table, and store the full answer as the label of `v`. -/
def eval (S : SiteSystem) : List S.Site → Table S.Site → OracleComp World (Table S.Site)
  | [], acc => pure acc
  | v :: rest, acc =>
      hashCall (S.wire v acc) >>= fun y => eval S rest (Function.update acc v y)

/-- The table the honest evaluation computes when the oracle is the function `H`. -/
def evalFixed (S : SiteSystem) (H : Hash) : List S.Site → Table S.Site → Table S.Site
  | [], acc => acc
  | v :: rest, acc => evalFixed S H rest (Function.update acc v (H (S.wire v acc)))

/-- Under a fixed hash function the honest evaluation returns `evalFixed`. -/
theorem fixed_eval (H : Hash) (todo : List S.Site) (acc : Table S.Site) :
    simulateQ (SecBase.FiniteTable.fixed H) (eval S todo acc) = pure (evalFixed S H todo acc) := by
  induction todo generalizing acc with
  | nil => simp only [eval, evalFixed, simulateQ_pure]
  | cons v rest ih =>
    rw [eval, fixed_hashCall_bind, ih]
    rfl

/-- The evaluation under a fixed hash function, over a list of different sites in which no site
comes before one of its parents: it writes only at the listed sites, and the label of a listed site
is the hash of the honest input of the site for the final table. -/
theorem evalFixed_spec (hS : S.Laws) (H : Hash) (todo : List S.Site) (hn : todo.Nodup)
    (hs : todo.Pairwise fun u v => v ∉ S.parents u) (hirr : ∀ v, v ∉ S.parents v)
    (acc : Table S.Site) :
    (∀ e, e ∉ todo → evalFixed S H todo acc e = acc e) ∧
      ∀ d ∈ todo, evalFixed S H todo acc d = H (S.wire d (evalFixed S H todo acc)) := by
  induction todo generalizing acc with
  | nil => exact ⟨fun _ _ => rfl, fun d hd => absurd hd List.not_mem_nil⟩
  | cons d rest ih =>
    obtain ⟨ih1, ih2⟩ := ih (List.nodup_cons.mp hn).2 hs.of_cons
      (Function.update acc d (H (S.wire d acc)))
    have hd : d ∉ rest := (List.nodup_cons.mp hn).1
    rw [evalFixed]
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · have he1 : e ≠ d := fun h => he (by simp [h])
      have he2 : e ∉ rest := fun h => he (by simp [h])
      rw [ih1 e he2, Function.update_of_ne he1]
    · rcases List.mem_cons.mp he with he' | he'
      · subst he'
        have hw : S.wire e acc =
            S.wire e (evalFixed S H rest (Function.update acc e (H (S.wire e acc)))) := by
          refine hS.wire_local e _ _ fun u hu => ?_
          have hu1 : u ∉ rest := fun h => List.rel_of_pairwise_cons hs h hu
          have hu2 : u ≠ e := fun h => hirr e (h ▸ hu)
          rw [ih1 u hu1, Function.update_of_ne hu2]
        rw [ih1 e hd, Function.update_self, ← hw]
      · exact ih2 e he'

/-- A table is honest for the hash function `H`: at every site that is not a source, the label is
`H` of the honest input of the site for the table itself. -/
def Honest (S : SiteSystem) (H : Hash) (T : Table S.Site) : Prop :=
  ∀ v, S.kind v ≠ .source → T v = H (S.wire v T)

/-- **The honest evaluation computes the honest table.** Under any fixed hash function `H`, the
table the evaluation over an evaluation order returns is honest for `H`, and its entries at the
sources are the start values. -/
theorem evalFixed_honest (hS : S.Laws) {order : List S.Site} (hO : Order S order) (H : Hash)
    (start : Table S.Site) :
    Honest S H (evalFixed S H order start) ∧
      ∀ v, S.kind v = .source → evalFixed S H order start v = start v := by
  obtain ⟨h1, h2⟩ := evalFixed_spec hS H order hO.nodup hO.sorted hO.irrefl start
  exact ⟨fun v hv => h2 v (hO.complete v hv), fun v hv => h1 v fun hmem => hO.not_source v hmem hv⟩

/-- **The honest table is unique**: if the parent relation is well founded, two tables that are
honest for the same hash function and agree at the sources are equal. -/
theorem Honest.unique (hS : S.Laws) (hwf : WellFounded fun u v : S.Site => u ∈ S.parents v)
    {H : Hash} {T T' : Table S.Site} (h : Honest S H T) (h' : Honest S H T')
    (hsrc : ∀ v, S.kind v = .source → T v = T' v) : T = T' := by
  funext v
  refine hwf.induction (C := fun v => T v = T' v) v fun v ih => ?_
  by_cases hk : S.kind v = .source
  · exact hsrc v hk
  · rw [h v hk, h' v hk, hS.wire_local v T T' fun u hu => by rw [ih u hu]]

/-! ### Every answer of the evaluation is a fresh uniform sample -/

/-- The evaluation with its answers read from a table `g` (the answer of the call at a site is the
entry of `g` at the site): the resulting table and the oracle cache it leaves behind. -/
def replay (S : SiteSystem) (g : Table S.Site) :
    List S.Site → Table S.Site → QueryCache HashSpec → Table S.Site × QueryCache HashSpec
  | [], acc, c => (acc, c)
  | d :: rest, acc, c =>
      replay S g rest (Function.update acc d (g d)) (c.cacheQuery (S.wire d acc) (g d))

/-- The replay reads the table only at the listed sites. -/
theorem replay_congr {g g' : Table S.Site} (todo : List S.Site)
    (h : ∀ d ∈ todo, g d = g' d) (acc : Table S.Site) (c : QueryCache HashSpec) :
    replay S g todo acc c = replay S g' todo acc c := by
  induction todo generalizing acc c with
  | nil => rfl
  | cons d rest ih =>
    simp only [replay]
    rw [h d (by simp)]
    exact ih (fun e he => h e (by simp [he])) _ _

section Sampling

variable [SampleableType (Table S.Site)]

/-- An unused uniform table does not change a law. -/
theorem drop_table {β : Type} (m : ProbComp β) :
    𝒮[($ᵗ Table S.Site) >>= fun _ => m] = 𝒮[m] := by
  apply evalSPMF_ext
  intro y
  simp only [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

/-- **The evaluation against the lazy oracle reads its answers off a uniform table.** Let `todo`
list different sites that are not sources, and let no input of one of them be in the cache
(whatever table it is built from). Then the evaluation over `todo` against the lazy random oracle,
followed by any continuation of the resulting table and cache, has the law of: draw a uniform table
and replay the evaluation on it. Each call is at a new input (the inputs of different sites differ:
`addr_wire`), so its answer is a fresh uniform sample, absorbed as one coordinate of the table
(`BlindRates.resample`). -/
theorem eval_sampled (hS : S.Laws) (todo : List S.Site) (hn : todo.Nodup)
    (hns : ∀ d ∈ todo, S.kind d ≠ .source) (acc : Table S.Site) (c : QueryCache HashSpec)
    (hfresh : ∀ d ∈ todo, ∀ t, c (S.wire d t) = none)
    {β : Type} (k : Table S.Site × QueryCache HashSpec → ProbComp β) :
    𝒮[(simulateQ lazyWorld (eval S todo acc)).run c >>= k] =
      𝒮[($ᵗ Table S.Site) >>= fun g => k (replay S g todo acc c)] := by
  induction todo generalizing acc c with
  | nil =>
    simp only [eval, replay, simulateQ_pure, StateT.run_pure, pure_bind]
    exact (drop_table _).symm
  | cons d rest ih =>
    have hq : c (S.wire d acc) = none := hfresh d (by simp) _
    have hd : d ∉ rest := (List.nodup_cons.mp hn).1
    simp only [eval, replay]
    rw [run_hashCall_bind, randomOracle.run_eq, hq]
    simp only [bind_assoc, pure_bind]
    trans 𝒮[do
      let y ← $ᵗ BitVec 256
      let g ← $ᵗ Table S.Site
      k (replay S g rest (Function.update acc d y) (c.cacheQuery (S.wire d acc) y))]
    · apply evalSPMF_bind_congr' _
      intro y
      refine ih (List.nodup_cons.mp hn).2 (fun e he => hns e (by simp [he])) _ _ ?_
      intro e he t
      have hne : S.wire e t ≠ S.wire d acc := by
        intro heq
        have h1 := hS.addr_wire e t (hns e (by simp [he]))
        rw [heq, hS.addr_wire d acc (hns d (by simp))] at h1
        have hde : d = e := Option.some.inj h1
        exact hd (hde ▸ he)
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hfresh e (by simp [he]) t
    · rw [← resample d (fun g => k (replay S g rest (Function.update acc d (g d))
        (c.cacheQuery (S.wire d acc) (g d))))]
      apply evalSPMF_bind_congr' _
      intro y
      apply evalSPMF_bind_congr' _
      intro g
      simp only [Function.update_self]
      rw [replay_congr rest (g := Function.update g d y) (g' := g)
        (fun e he => Function.update_of_ne (fun (h : e = d) => hd (h ▸ he)) _ _)]

end Sampling

/-! ### What the evaluation computes from its answers -/

/-- The cache that holds, for each listed site, its honest input for the table `G` with the label of
the site as answer. -/
def paint (S : SiteSystem) (G : Table S.Site) :
    List S.Site → QueryCache HashSpec → QueryCache HashSpec
  | [], c => c
  | d :: rest, c => paint S G rest (c.cacheQuery (S.wire d G) (G d))

/-- A replay whose answers agree with `G` at the listed sites, from a table that agrees with `G` at
every site that is not listed, over a list in which no site comes before one of its parents: the
result is `G`, and the cache is painted with the honest inputs for `G`. -/
theorem replay_eq (hS : S.Laws) (g G : Table S.Site) (todo : List S.Site)
    (hg : ∀ d ∈ todo, g d = G d) (hs : todo.Pairwise fun u v => v ∉ S.parents u)
    (hirr : ∀ v, v ∉ S.parents v) (acc : Table S.Site) (hacc : ∀ e, e ∉ todo → acc e = G e)
    (c : QueryCache HashSpec) : replay S g todo acc c = (G, paint S G todo c) := by
  induction todo generalizing acc c with
  | nil =>
    simp only [replay, paint]
    exact Prod.ext (funext fun e => hacc e (by simp)) rfl
  | cons d rest ih =>
    have hw : S.wire d acc = S.wire d G := hS.wire_local d acc G fun u hu => by
      rw [hacc u]
      intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact hirr d (h ▸ hu)
      · exact List.rel_of_pairwise_cons hs h hu
    simp only [replay, paint]
    rw [hw, hg d (by simp)]
    refine ih (fun e he => hg e (by simp [he])) hs.of_cons _ ?_ _
    intro e he
    by_cases hed : e = d
    · subst hed
      simp
    · rw [Function.update_of_ne hed]
      exact hacc e (by simp [hed, he])

/-- An input that is not the honest input of a listed site keeps its cache entry. -/
theorem paint_of_not_mem (G : Table S.Site) (todo : List S.Site) (c : QueryCache HashSpec)
    (q : Query) (h : ∀ d ∈ todo, q ≠ S.wire d G) : paint S G todo c q = c q := by
  induction todo generalizing c with
  | nil => rfl
  | cons d rest ih =>
    simp only [paint]
    rw [ih _ (fun e he => h e (by simp [he])), QueryCache.cacheQuery_of_ne _ _ (h d (by simp))]

/-- The honest input of a listed site that is not a source holds the label of the site. -/
theorem paint_of_mem (hS : S.Laws) (G : Table S.Site) (todo : List S.Site) (hn : todo.Nodup)
    (hns : ∀ d ∈ todo, S.kind d ≠ .source) (c : QueryCache HashSpec) {d : S.Site}
    (hd : d ∈ todo) : paint S G todo c (S.wire d G) = some (G d) := by
  induction todo generalizing c with
  | nil => cases hd
  | cons d' rest ih =>
    simp only [paint]
    rcases List.mem_cons.mp hd with h | h
    · subst h
      rw [paint_of_not_mem]
      · simp
      · intro e he heq
        have h1 := hS.addr_wire e G (hns e (by simp [he]))
        rw [← heq, hS.addr_wire d G (hns d (by simp))] at h1
        have hde : d = e := Option.some.inj h1
        exact (List.nodup_cons.mp hn).1 (hde ▸ he)
    · exact ih (List.nodup_cons.mp hn).2 (fun e he => hns e (by simp [he])) _ h

/-- **The cache of all honest inputs is the planted table read as a cache**:
`BlindSitesLazy.planted S G` holds exactly the honest inputs of the sites that are not sources,
each with the label of its site. -/
theorem paint_order (hS : S.Laws) {order : List S.Site} (hO : Order S order) (G : Table S.Site) :
    paint S G order ∅ = planted S G := by
  funext q
  cases ha : S.addr q with
  | none =>
    rw [planted_none ha, paint_of_not_mem]
    · rfl
    · intro d hd heq
      rw [heq, hS.addr_wire d G (hO.not_source d hd)] at ha
      cases ha
  | some v =>
    by_cases hq : q = S.wire v G
    · rw [planted_hit ha hq, hq]
      exact paint_of_mem hS G order hO.nodup hO.not_source ∅
        (hO.complete v (hS.addr_not_source q v ha))
    · rw [planted_miss ha hq, paint_of_not_mem]
      · rfl
      · intro d hd heq
        have h1 := hS.addr_wire d G (hO.not_source d hd)
        rw [← heq, ha] at h1
        have hvd : v = d := Option.some.inj h1
        exact hq (hvd ▸ heq)

/-! ### Start values glued into a uniform table -/

/-- The table with the entries of `start` at the sources and the entries of `g` elsewhere. -/
def glue (S : SiteSystem) (start g : Table S.Site) : Table S.Site :=
  fun v => if S.kind v = .source then start v else g v

/-- **What the honest evaluation computes.** From the start values `start`, with the answers read
from a table `g`: the table with `start` at the sources and `g` elsewhere, and the cache that holds
exactly the planted inputs for that table. -/
theorem replay_order (hS : S.Laws) {order : List S.Site} (hO : Order S order)
    (start g : Table S.Site) :
    replay S g order start ∅ = (glue S start g, planted S (glue S start g)) := by
  rw [replay_eq hS g (glue S start g) order ?_ hO.sorted hO.irrefl start ?_ ∅, paint_order hS hO]
  · intro d hd
    simp [glue, hO.not_source d hd]
  · intro e he
    have hk : S.kind e = .source := by
      by_contra h
      exact he (hO.complete e h)
    simp [glue, hk]

/-- Exchange the entries of two tables at the sources: an involution of the pairs of tables. -/
def exchange (S : SiteSystem) (z : Table S.Site × Table S.Site) : Table S.Site × Table S.Site :=
  (glue S z.2 z.1, glue S z.1 z.2)

theorem exchange_exchange (z : Table S.Site × Table S.Site) : exchange S (exchange S z) = z := by
  obtain ⟨s, g⟩ := z
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;>
    by_cases h : S.kind v = .source <;> simp [exchange, glue, h]

section Planting

variable [SampleableType (Table S.Site)]

/-- **Uniform start values glued into a uniform table give a uniform table.** -/
theorem glue_uniform {β : Type} (k : Table S.Site → ProbComp β) :
    𝒮[($ᵗ Table S.Site) >>= fun start => ($ᵗ Table S.Site) >>= fun g => k (glue S start g)] =
      𝒮[($ᵗ Table S.Site) >>= k] := by
  have hprod : ($ᵗ (Table S.Site × Table S.Site)) =
      (do let s ← $ᵗ Table S.Site; let g ← $ᵗ Table S.Site; pure (s, g)) := by
    rw [uniformSample]
    change ((·, ·) <$> ($ᵗ Table S.Site) <*> ($ᵗ Table S.Site)) = _
    simp [seq_eq_bind_map, map_eq_bind_pure_comp, bind_assoc]
  have hbij := evalSPMF_map_bijective_uniform_cross
    (α := Table S.Site × Table S.Site) (β := Table S.Site × Table S.Site)
    (exchange S) (Function.Involutive.bijective exchange_exchange)
  calc 𝒮[($ᵗ Table S.Site) >>= fun start => ($ᵗ Table S.Site) >>= fun g =>
        k (glue S start g)]
      = 𝒮[(exchange S <$> ($ᵗ (Table S.Site × Table S.Site))) >>= fun z => k z.2] := by
        rw [hprod]
        simp [exchange, bind_assoc]
    _ = 𝒮[($ᵗ (Table S.Site × Table S.Site)) >>= fun z => k z.2] := by
        rw [evalSPMF_bind, hbij, ← evalSPMF_bind]
    _ = 𝒮[($ᵗ Table S.Site) >>= fun _ => ($ᵗ Table S.Site) >>= k] := by
        rw [hprod]
        simp [bind_assoc]
    _ = _ := by
        apply evalSPMF_ext
        intro y
        simp only [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

/-- **The honest labels are a uniform planted table.** Uniform start values, then the honest
evaluation of every site against the lazy random oracle from the empty cache: the computed table and
the oracle's cache have the joint law of `(g, planted S g)` for a uniform table `g`, whatever is
done with them afterwards. The oracle after the evaluation is "the table at the honest inputs of
the sites, lazy elsewhere". -/
theorem eval_planted (hS : S.Laws) {order : List S.Site} (hO : Order S order) {β : Type}
    (k : Table S.Site × QueryCache HashSpec → ProbComp β) :
    𝒮[($ᵗ Table S.Site) >>= fun start =>
        (simulateQ lazyWorld (eval S order start)).run ∅ >>= k] =
      𝒮[($ᵗ Table S.Site) >>= fun g => k (g, planted S g)] := by
  calc 𝒮[($ᵗ Table S.Site) >>= fun start =>
        (simulateQ lazyWorld (eval S order start)).run ∅ >>= k]
      = 𝒮[($ᵗ Table S.Site) >>= fun start => ($ᵗ Table S.Site) >>= fun g =>
          k (glue S start g, planted S (glue S start g))] := by
        apply evalSPMF_bind_congr' _
        intro start
        rw [eval_sampled hS _ hO.nodup hO.not_source _ _ (fun _ _ _ => rfl)]
        simp only [replay_order hS hO]
    _ = _ := glue_uniform fun g => k (g, planted S g)

end Planting

/-! ### The lazy oracle on the planted cache is the real game -/

/-- The cache `c` behind a seed: the seed's entries take priority. -/
def over (seed c : QueryCache HashSpec) : QueryCache HashSpec := fun q => (seed q).or (c q)

theorem over_empty (seed : QueryCache HashSpec) : over seed ∅ = seed := by
  funext q
  cases h : seed q <;> simp [over, h]

theorem over_cacheQuery (seed c : QueryCache HashSpec) (q : Query) (y : BitVec 256)
    (h : seed q = none) : (over seed c).cacheQuery q y = over seed (c.cacheQuery q y) := by
  funext q'
  by_cases he : q' = q
  · subst he
    simp [over, h]
  · simp [over, QueryCache.cacheQuery_of_ne _ _ he]

/-- The adversary's queries in the honest game: coins and hash calls go to the world; a disclosure
reads the 129 kept bits of the computed labels at the sites it shows; a node-label read returns the
128 kept bits of the computed label (`0` at a site that is not a node label). -/
def honestImpl (S : SiteSystem) (slots : Disc → Finset S.Site) (val : Table S.Site) :
    QueryImpl (AdvSpec S Disc) (OracleComp World)
  | .inl t => liftM (World.query t)
  | .inr (.inl d) => pure (fun u => if u ∈ slots d then some (low .w129 (val u)) else none)
  | .inr (.inr v) => pure (if S.width v = .w128 then low .w128 (val v) else (0 : BitVec 128))

variable {slots : Disc → Finset S.Site}

theorem world_coin (val : Table S.Site) (n : ℕ) (c : QueryCache HashSpec) :
    (simulateQ lazyWorld (honestImpl S slots val (.inl (.inl n)))).run c =
      (query (spec := unifSpec) n : ProbComp _) >>= fun y => pure (y, c) := by
  show (simulateQ lazyWorld (liftM (World.query (.inl n)))).run c = _
  rw [simulateQ_spec_query]
  show (unifFwdImpl HashSpec n).run c = _
  simp [unifFwdImpl, StateT.run_monadLift, bind_pure_comp]

theorem world_hash (val : Table S.Site) (q : Query) (c : QueryCache HashSpec) :
    (simulateQ lazyWorld (honestImpl S slots val (.inl (.inr q)))).run c =
      (HashSpec.randomOracle q).run c := by
  show (simulateQ lazyWorld (liftM (World.query (.inr q)))).run c = _
  rw [simulateQ_spec_query]
  rfl

theorem world_disclose (val : Table S.Site) (d : Disc) (c : QueryCache HashSpec) :
    (simulateQ lazyWorld (honestImpl S slots val (.inr (.inl d)))).run c =
      pure (fun u => if u ∈ slots d then some (low .w129 (val u)) else none, c) := by
  show (simulateQ lazyWorld (pure _)).run c = _
  rw [simulateQ_pure, StateT.run_pure]

theorem world_node (val : Table S.Site) (v : S.Site) (c : QueryCache HashSpec) :
    (simulateQ lazyWorld (honestImpl S slots val (.inr (.inr v)))).run c =
      pure (if S.width v = .w128 then low .w128 (val v) else (0 : BitVec 128), c) := by
  show (simulateQ lazyWorld (pure _)).run c = _
  rw [simulateQ_pure, StateT.run_pure]

/-- The adversary against the lazy oracle on the cache `c` behind the planted cache, step by step:
the game `realLazy` on `c`, with the same results and the planted cache put back in front. -/
theorem seeded_run (g : Table S.Site) {α : Type} (a : OracleComp (AdvSpec S Disc) α)
    (c : QueryCache HashSpec) :
    (simulateQ lazyWorld (simulateQ (honestImpl S slots g) a)).run (over (planted S g) c) =
      (fun z => (z.1, over (planted S g) z.2)) <$> (simulateQ (realLazy S slots g) a).run c := by
  induction a using OracleComp.inductionOn generalizing c with
  | pure x => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind, simulateQ_bind,
      simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with (n | q) | (d | v)
    · rw [world_coin, realLazy_coin]
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun y => ih y c
    · rw [world_hash, randomOracle.run_eq]
      cases hpl : planted S g q with
      | some y =>
        rw [realLazy_planted hpl]
        simp only [over, hpl, Option.or, pure_bind]
        exact ih y c
      | none =>
        cases hc : c q with
        | some y =>
          rw [realLazy_hit hpl hc]
          simp only [over, hpl, hc, Option.or, pure_bind]
          exact ih y c
        | none =>
          rw [realLazy_miss hpl hc]
          have hov : over (planted S g) c q = none := by simp [over, hpl, hc]
          simp only [hov, bind_assoc, pure_bind]
          refine bind_congr fun y => ?_
          rw [over_cacheQuery _ _ _ _ hpl]
          exact ih y _
    · rw [world_disclose, realLazy_disclose]
      simp only [pure_bind]
      exact ih _ c
    · rw [world_node, realLazy_node]
      simp only [pure_bind]
      exact ih _ c

/-- **The lazy oracle started on the planted cache is the real game.** For every table `g`, running
the adversary against the contract's lazy random oracle whose cache holds exactly the planted inputs
with their planted answers (disclosures and node-label reads answered by the table) is the game
`realLazy S slots g` from the empty cache: the same computation, result by result. -/
theorem seeded (g : Table S.Site) {α : Type} (a : OracleComp (AdvSpec S Disc) α) :
    (simulateQ lazyWorld (simulateQ (honestImpl S slots g) a)).run' (planted S g) =
      (simulateQ (realLazy S slots g) a).run' ∅ := by
  have h := seeded_run (slots := slots) g a ∅
  rw [over_empty] at h
  rw [StateT.run'_eq, h, StateT.run'_eq, Functor.map_map]

/-! ### The honest game -/

/-- The honest game from given start values: compute every label by hash calls (`eval` over the
order), then run the adversary with its coins and hash calls answered by the same world and its
disclosures and node-label reads answered by the computed labels. -/
def honestFrom (S : SiteSystem) (slots : Disc → Finset S.Site) (order : List S.Site)
    (start : Table S.Site) {α : Type} (a : OracleComp (AdvSpec S Disc) α) : OracleComp World α :=
  eval S order start >>= fun val => simulateQ (honestImpl S slots val) a

section Game

variable [SampleableType (Table S.Site)]

/-- **The honest game of a system of sites**, one program over the contract's world (coins and the
hash): draw a uniform table of start values (only the entries at the sources are used), then
`honestFrom`. -/
def honestGame (S : SiteSystem) (slots : Disc → Finset S.Site) (order : List S.Site)
    [SampleableType (Table S.Site)] {α : Type} (a : OracleComp (AdvSpec S Disc) α) :
    OracleComp World α :=
  (liftM ($ᵗ Table S.Site : ProbComp _) : OracleComp World _) >>= fun start =>
    honestFrom S slots order start a

/-- The law of the adversary's result in the honest game against ONE lazy random oracle, started on
the empty cache. -/
noncomputable def honestLaw (S : SiteSystem) (slots : Disc → Finset S.Site) (order : List S.Site)
    [SampleableType (Table S.Site)] {α : Type} (a : OracleComp (AdvSpec S Disc) α) : ProbComp α :=
  (simulateQ lazyWorld (honestGame S slots order a)).run' ∅

/-- The honest game from uniform start values has the law of the real game with a planted
table. -/
theorem honestFrom_eq_real (hS : S.Laws) {order : List S.Site} (hO : Order S order) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) :
    𝒮[($ᵗ Table S.Site) >>= fun start =>
        (simulateQ lazyWorld (honestFrom S slots order start a)).run' ∅] =
      𝒮[realLaw S slots a] := by
  have hrun : ∀ start : Table S.Site,
      (simulateQ lazyWorld (honestFrom S slots order start a)).run' ∅ =
      (simulateQ lazyWorld (eval S order start)).run ∅ >>= fun z =>
        (simulateQ lazyWorld (simulateQ (honestImpl S slots z.1) a)).run' z.2 := by
    intro start
    unfold honestFrom
    rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
    rfl
  simp only [hrun]
  rw [eval_planted hS hO fun z =>
    (simulateQ lazyWorld (simulateQ (honestImpl S slots z.1) a)).run' z.2]
  simp only [seeded]
  rfl

/-- **The honest game has the law of the real game with a planted table.** Under the laws of the
system, for an evaluation order and every adversary (coins, hash calls, disclosures, node-label
reads): its result in the honest game against one lazy random oracle (every label computed by an
oracle call) has exactly the law of its result in `realLaw` (a uniform table planted at the honest
inputs of the sites, the lazy random oracle elsewhere). -/
theorem honest_eq_real (hS : S.Laws) {order : List S.Site} (hO : Order S order) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) :
    𝒮[honestLaw S slots order a] = 𝒮[realLaw S slots a] := by
  unfold honestLaw honestGame
  rw [simulateQ_bind, roSim.run'_liftM_bind]
  exact honestFrom_eq_real hS hO a

/-- Every event of the adversary's result has the same probability in the honest game and in the
real game with a planted table. -/
theorem honest_probEvent (hS : S.Laws) {order : List S.Site} (hO : Order S order) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) :
    Pr[E | honestLaw S slots order a] = Pr[E | realLaw S slots a] := by
  rw [probEvent_def, honest_eq_real hS hO, ← probEvent_def]

/-- **Replacing a recomputing game by the planted game.** Let `P start` be any program over the
contract's world, for every table of start values. If for every fixed hash function `H` and every
`start` it has the law of the label-reading game `honestImpl` on the honest table of `H` and
`start` (`evalFixed S H order start`), then against the lazy random oracle, with uniform start
values, it has the law of the real game with a planted table. -/
theorem honest_transfer (hS : S.Laws) {order : List S.Site} (hO : Order S order) {α : Type}
    (P : Table S.Site → OracleComp World α) (a : OracleComp (AdvSpec S Disc) α)
    (h : ∀ (H : Hash) (start : Table S.Site),
      𝒮[simulateQ (SecBase.FiniteTable.fixed H) (P start)] =
        𝒮[simulateQ (SecBase.FiniteTable.fixed H)
          (simulateQ (honestImpl S slots (evalFixed S H order start)) a)]) :
    𝒮[($ᵗ Table S.Site) >>= fun start => (simulateQ lazyWorld (P start)).run' ∅] =
      𝒮[realLaw S slots a] := by
  rw [← honestFrom_eq_real hS hO a]
  apply evalSPMF_bind_congr' _
  intro start
  refine SecBase.FiniteTable.shared_ext (P start) (honestFrom S slots order start a) fun H => ?_
  rw [h H start]
  unfold honestFrom
  rw [simulateQ_bind, fixed_eval, pure_bind]

/-- **A system of sites, honest labels, one lazy random oracle.** Assume the laws of the system,
all-or-nothing of the disclosures and an evaluation order, and let `rate` give every query addressed
to a site `v` at least `fee S v`. For every adversary (coins, hash calls, disclosures, node-label
reads) and every event `E` of its result: the probability of `E` in the honest game (every label
computed by a call to the contract's lazy random oracle, which also answers the adversary) is at
most its probability in the unflagged blind game plus the expected sum of `rate` over the
adversary's hash calls in the blind game, and at least its probability in the unflagged blind
game. -/
theorem sites_honest (hS : S.Laws) (hA : BlindSitesSound.AON S slots) {order : List S.Site}
    (hO : Order S order) (rate : Query → ℝ≥0∞)
    (hrate : ∀ q v, S.addr q = some v → fee S v ≤ rate q) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (E : α → Prop) :
    Pr[E | honestLaw S slots order a] ≤
        Pr[fun z => E z.1.1 ∧ z.2.2 = false | law S slots a] +
          expectedValue (law S slots a) (fun z => (z.1.2.probes.map rate).sum) ∧
      Pr[fun z => E z.1.1 ∧ z.2.2 = false | law S slots a] ≤
        Pr[E | honestLaw S slots order a] := by
  rw [honest_probEvent hS hO]
  exact sites_lazy hS hA rate hrate a E

end Game

end ShrincsGolfCandidate.BigRung.Sec.Circuit

#print axioms ShrincsGolfCandidate.BigRung.Sec.Circuit.rankOrder_order
#print axioms ShrincsGolfCandidate.BigRung.Sec.Circuit.fixed_eval
#print axioms ShrincsGolfCandidate.BigRung.Sec.Circuit.evalFixed_honest
#print axioms ShrincsGolfCandidate.BigRung.Sec.Circuit.Honest.unique
#print axioms ShrincsGolfCandidate.BigRung.Sec.Circuit.eval_sampled
#print axioms ShrincsGolfCandidate.BigRung.Sec.Circuit.eval_planted
#print axioms ShrincsGolfCandidate.BigRung.Sec.Circuit.seeded
#print axioms ShrincsGolfCandidate.BigRung.Sec.Circuit.honest_eq_real
#print axioms ShrincsGolfCandidate.BigRung.Sec.Circuit.honest_transfer
#print axioms ShrincsGolfCandidate.BigRung.Sec.Circuit.sites_honest
