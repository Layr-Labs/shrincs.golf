import ShrincsGolfCandidate.BigRung.Sec.AssemblyInvRouting

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyInv

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung Spec BlindRates Sites AssemblyGame BlindSites
open BlindDisclosure (Disc slots)

set_option backward.isDefEq.respectTransparency false

theorem hashRawStates (q : Query) (s : State sites) (z : BitVec 256 × State sites)
    (hz : z ∈ support (hashStep sites q s)) : z.2 = s ∨ z.2 = s.store q z.1 := by
  let post := fun z : BitVec 256 × State sites => z.2 = s ∨ z.2 = s.store q z.1
  have raw : ∀ z ∈ support (rawStore q s), post z := by
    intro z hz
    simp only [rawStore, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact Or.inr rfl
  have test (v : Site) : ∀ z ∈ support (testStore sites q v s), post z := by
    intro z hz
    simp only [testStore, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact Or.inr rfl
  have compare (v : Site) : ∀ z ∈ support (readCompare sites q v s), post z := by
    intro z hz
    rw [readCompare, mem_support_bind_iff] at hz
    obtain ⟨t, _, hz⟩ := hz
    split at hz
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact Or.inl rfl
    · exact test v _ hz
  unfold hashStep at hz
  split at hz
  · simp only [support_pure, Set.mem_singleton_iff] at hz; subst z; exact Or.inl rfl
  · split at hz
    · exact raw _ hz
    · unfold siteStep at hz
      split at hz
      · exact raw _ hz
      · exact compare _ _ hz
      · split at hz
        · exact compare _ _ hz
        · rw [mem_support_bind_iff] at hz
          obtain ⟨_, _, hz⟩ := hz
          exact test _ _ hz
      · split at hz
        · exact compare _ _ hz
        · exact test _ _ hz
        · rw [mem_support_bind_iff] at hz
          obtain ⟨_, _, hz⟩ := hz
          exact test _ _ hz

theorem handlerEffect (op : SiteOp) (s : State sites) (v : (BlindSites.AdvSpec sites Disc).Range op × State sites)
    (hv : v ∈ support ((handler sites slots op).run s)) :
    v.2.probes = newProbes op ++ s.probes ∧
      ∀ q, v.2.cache q ≠ none → q ∈ newProbes op ∨ s.cache q ≠ none := by
  rcases op with (n | q) | (d | site)
  · change v ∈ support (ask (.coin n) >>= fun y => pure (y, s) : Prog sites _) at hv
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv
    exact ⟨rfl, fun _ h => Or.inr h⟩
  · rcases hashRawStates q { s with probes := q :: s.probes } v hv with he | he <;> rw [he]
    · exact ⟨rfl, fun _ h => Or.inr h⟩
    · refine ⟨rfl, fun other h => ?_⟩
      by_cases eq : other = q
      · exact Or.inl (eq ▸ List.mem_cons_self ..)
      · exact Or.inr (by simpa only [State.store, QueryCache.cacheQuery_of_ne _ _ eq] using h)
  · change v ∈ support (disclose sites slots d s) at hv
    simp only [disclose, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv
    exact ⟨rfl, fun _ h => Or.inr h⟩
  · change v ∈ support (nodeRead sites site s) at hv
    unfold nodeRead at hv
    split at hv
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
      obtain ⟨_, _, rfl⟩ := hv
      exact ⟨rfl, fun _ h => Or.inr h⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hv
      subst v
      exact ⟨rfl, fun _ h => Or.inr h⟩

theorem runSiteInv {α : Type} (g : GTable) (inv : KState → Prop)
    (step : ∀ (op : SiteOp) (ks : KState), inv ks → ∀ v ∈ support ((handler sites slots op).run ks.2.1),
      ∀ rec, inv (newProbes op ++ ks.1, (v.2, rec))) (p : LProg3 α) (s : St7) (hs : inv s.1.1) :
    ∀ z ∈ support ((simulateQ (H7 g) p).run s), inv z.2.1.1 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure val => simpa using hs
  | query_bind op cont ih =>
    intro z hz
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hfin⟩ := hz
    apply ih w.1 w.2 _ z hfin
    rcases op with (op | op) | op
    · obtain ⟨v, hv, rfl⟩ := siteView g op s w hw
      apply step op s.1.1 hs v.1 _ v.2
      apply support_simulateQ_run'_subset (monitor g) _ s.1.1.2.2
      rw [StateT.run'_eq, support_map]
      exact ⟨v, hv, rfl⟩
    · obtain ⟨_, _, rfl⟩ := layerView g op s w hw
      exact hs
    · obtain ⟨_, _, rfl⟩ := digestView g op s w hw
      exact hs

theorem handlerLog : AssemblyStatements.HandlerLog := by
  intro α p t g w hw
  apply runSiteInv g (fun ks => ks.2.1.probes = ks.1) ?_ p (st0 t) rfl w hw
  intro op ks hs v hv rec
  exact (handlerEffect op ks.2.1 v hv).1.trans (congrArg (newProbes op ++ ·) hs)

#print axioms handlerLog

end ShrincsGolfCandidate.BigRung.Sec.AssemblyInv
