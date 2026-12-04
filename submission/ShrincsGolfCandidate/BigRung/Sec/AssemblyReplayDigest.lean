import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay

open ShrincsGolf OracleComp OracleSpec
open AssemblyStatements TapeDigest TapeFirst TapeSearch

set_option backward.isDefEq.respectTransparency false

theorem parallelReplay {ι κ S D : Type} {Base : OracleSpec ι} {Part : OracleSpec κ}
    (hb : QueryImpl Base (StateT S ProbComp)) (hd : QueryImpl Part (StateT D ProbComp))
    (subst : QueryImpl (Base + Part) (OracleComp Base)) (good : D → Prop)
    (forward : ∀ b, subst (.inl b) = liftM (Base.query b))
    (back : ∀ op d (w : Part.Range op × D), w ∈ support ((hd op).run d) → good w.2 →
      good d ∧ subst (.inr op) = pure w.1)
    {α : Type} (p : OracleComp (Base + Part) α) (s : S) (d : D) :
    ∀ z ∈ support ((simulateQ (hb.parallelStateT hd) p).run (s, d)), good z.2.2 →
      good d ∧ (z.1, z.2.1) ∈ support ((simulateQ hb (simulateQ subst p)).run s) := by
  induction p using OracleComp.inductionOn generalizing s d with
  | pure output =>
    intro z hz hgood
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact ⟨hgood, by simp⟩
  | query_bind query cont ih =>
    intro z hz hgood
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at hz
    obtain ⟨step, hstep, htail⟩ := hz
    cases query with
    | inl base =>
      simp only [QueryImpl.parallelStateT, StateT.run_mk, support_map, Set.mem_image] at hstep
      obtain ⟨first, hfirst, rfl⟩ := hstep
      obtain ⟨hstart, hrest⟩ := ih first.1 first.2 d z htail hgood
      refine ⟨hstart, ?_⟩
      rw [simulateQ_bind, simulateQ_spec_query, forward, run_simulateQ_query_bind, mem_support_bind_iff]
      exact ⟨first, hfirst, hrest⟩
    | inr op =>
      simp only [QueryImpl.parallelStateT, StateT.run_mk, support_map, Set.mem_image] at hstep
      obtain ⟨first, hfirst, rfl⟩ := hstep
      obtain ⟨hmid, hrest⟩ := ih first.1 s first.2 z htail hgood
      obtain ⟨hstart, heq⟩ := back op d first hfirst hmid
      refine ⟨hstart, ?_⟩
      rwa [simulateQ_bind, simulateQ_spec_query, heq, pure_bind]

def Agrees {Key Value : Type} (answers : Key → Value) (table : Key → Option Value) : Prop :=
  ∀ key value, table key = some value → answers key = value

theorem agreesBeforeInsert (hash : Query → BitVec 256) (cache : QueryCache HashSpec) (point : Query)
    (answer : BitVec 256) (miss : cache point = none) (after : Agrees hash (cache.cacheQuery point answer)) :
    Agrees hash cache ∧ hash point = answer := by
  refine ⟨?_, after _ _ (QueryCache.cacheQuery_self ..)⟩
  intro key value old
  have hne : key ≠ point := by rintro rfl; rw [miss] at old; cases old
  exact after key value (by rwa [QueryCache.cacheQuery_of_ne _ _ hne])

private def DigestGood (ansP : Query → BitVec 256) (ansR : Message → Outcome) (d : DState) : Prop :=
  d.advance = false ∧ Agrees ansP d.table ∧ Agrees ansR d.out

private theorem digestBack {ι : Type} {Base : OracleSpec ι} (n : ℕ) (ansP : Query → BitVec 256)
    (ansR : Message → Outcome) (op : Op) (d : DState) (w : DigestSpec.Range op × DState)
    (hw : w ∈ support ((digest n op).run d)) (hgood : DigestGood ansP ansR w.2) :
    DigestGood ansP ansR d ∧ substD (Base := Base) ansP ansR (.inr op) = pure w.1 := by
  obtain ⟨hflag, htable, hout⟩ := hgood
  have hout₀ : Agrees ansR d.out :=
    fun m o hm => hout m o (TapeOrigin.digest_out_mono n op d w hw m o hm)
  cases op with
  | probe q =>
    change _ ∧ (pure (ansP q) : OracleComp Base _) = pure w.1
    rcases probeStep_support hw with ⟨hit, hstate⟩ | ⟨miss, hstate⟩
    · rw [hstate] at hflag htable
      exact ⟨⟨hflag, htable, hout₀⟩, congrArg pure (htable q w.1 hit)⟩
    · rw [hstate] at hflag htable
      obtain ⟨hold, hy⟩ := agreesBeforeInsert ansP d.table q w.1 miss htable
      exact ⟨⟨hflag, hold, hout₀⟩, congrArg pure hy⟩
  | request m =>
    change Outcome × DState at w
    have hy := hout m w.1 (TapeOrigin.requestStep_out w hw)
    change _ ∧ (pure (ansR m) : OracleComp Base _) = pure w.1
    refine ⟨?_, congrArg pure hy⟩
    rcases requestStep_support hw with ⟨_, hstate⟩ | ⟨_, tr, _, _, hstate⟩
    · rw [hstate] at hflag htable
      exact ⟨hflag, htable, hout₀⟩
    · rw [hstate] at hflag htable
      change (d.advance || decide (Wide m d.table w.1.1)) = false at hflag
      obtain ⟨hclear, hno⟩ := Bool.or_eq_false_iff.mp hflag
      have hwide : ¬ Wide m d.table w.1.1 := of_decide_eq_false hno
      refine ⟨hclear, ?_, hout₀⟩
      intro key value old
      apply htable key value
      change install (pts m w.1.1) (useRow tr d.tape).1 d.table key = some value
      rw [install_of_ne]
      · exact old
      · intro counter _ heq
        apply hwide
        refine ⟨BitVec.ofNat 56 counter, ?_⟩
        change d.table (pts m w.1.1 counter) ≠ none
        exact fun absent => Option.some_ne_none value (old.symm.trans (heq ▸ absent))

theorem digestReplay : AssemblyStatements.DigestReplay := by
  intro ι Base S n _ hb α p s tape z hz hflag ansP ansR htable hout
  exact (parallelReplay hb (digest n) (substD ansP ansR) (DigestGood ansP ansR) (fun _ => rfl)
    (digestBack n ansP ansR) p s (init tape) z hz ⟨hflag, htable, hout⟩).2

end ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay.digestReplay
