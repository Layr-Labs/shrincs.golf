import ShrincsGolfCandidate.ShrincsSecurityQueryRisk

/-! The first-signature overwrite monitor charges precisely earlier public
digest requests whose complete wire frame is compatible with the new message. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestCharges
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsPrivateEncoding ShrincsPrivateCoupling ShrincsSecurityDigestGame ShrincsSecurityDigestBudget
open ShrincsSecurityDigestAdaptive ShrincsSecurityDigestPrior ShrincsSecurityDigestLedger ShrincsSecurityDomainRates ShrincsSecurityQueryRisk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 11000
set_option linter.constructorNameAsVariable false

noncomputable abbrev ε : ENNReal := ((2:ENNReal)^128)⁻¹
abbrev St := Cache × Ledger

noncomputable def next : Marked.Domain → Ledger → Ledger
  | .inl (.inr (.inl q)), l => if tag q = 3 then q :: l else l
  | .inr (root,m), l => settle root m l
  | _, l => l

noncomputable def impl : QueryImpl Marked (StateT St ProbComp) := fun q st =>
  (fun x => (x.1,x.2,next q st.2)) <$> (programmed q).run st.1

noncomputable def risk (q : Marked.Domain) (st : St) : ENNReal := (guesses q st.2:ENNReal) * ε
noncomputable def paid : Marked.Domain → St → ENNReal
  | .inl (.inr (.inl q)), _ => advanceRate q
  | _, _ => 0
noncomputable def pending (s : St) : ENNReal := (s.2.length : ENNReal) * ε
noncomputable def bad (q : Marked.Domain) (s : St) (v : Marked.Range q) := ShrincsSecurityDigestCoupled.mismatch s.1 q v

private theorem raw_put (c : Cache) (l : Ledger) (cover : Covers c l) (q : Query) (v : BitVec 256) :
    Covers (c.cacheQuery (.inl q) v) (next (.inl (.inr (.inl q))) l) := by
  by_cases h : tag q=3
  · simpa only [next,h,if_true,record] using put cover (.inl q) v
  · simp only [next,h,if_false]
    intro root m r fresh cached
    have hm : c (.inr (.inr m)) = none := by simpa only [QueryCache.cacheQuery_of_ne _ _ (by simp : (.inr (.inr m) : Input) ≠ .inl q)] using fresh
    have miss : (.inl (request root m r) : Input) ≠ .inl q := by
      intro eq
      have ht := digest_tag root m r
      rw [Sum.inl.inj eq] at ht
      exact h ht
    exact cover root m r hm (by simpa only [QueryCache.cacheQuery_of_ne _ _ miss] using cached)

private theorem covered_next (q : Marked.Domain) (s : St) (cover : Covers s.1 s.2) :
    ∀ x ∈ support ((impl q).run s), Covers x.2.1 x.2.2 := by
  rintro x hx
  simp only [impl,StateT.run,support_map,Set.mem_image] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨c,l⟩ := s
  cases q with
  | inl sq =>
    cases sq with
    | inl coin =>
      change z ∈ support ((do let a ← query (spec:=unifSpec) coin; pure (a,c)) : ProbComp _) at hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨a,_,ha⟩ := hz
      simp only [support_pure,Set.mem_singleton_iff] at ha
      subst z; exact cover
    | inr i =>
      change z ∈ support ((SplitSpec.randomOracle i).run c) at hz
      rw [oracle_step,support_map] at hz
      obtain ⟨v,_,rfl⟩ := hz
      cases i with
      | inl q => exact raw_put c l cover q v
      | inr op => exact put cover (.inr op) v
  | inr key =>
    obtain ⟨root,m⟩ := key
    by_cases hf : c (.inr (.inr m))=none
    · simp only [programmed,StateT.run,hf,if_true,ShrincsSecurityFirstDigest.programmed,mem_support_bind_iff] at hz
      obtain ⟨r,_,d,_,hp⟩ := hz
      simp only [support_pure,Set.mem_singleton_iff] at hp
      subst z; exact install cover root m r d
    · change z ∈ support (if c (.inr (.inr m))=none then _ else (actual (.inr (root,m))).run c) at hz
      rw [if_neg hf] at hz
      change z ∈ support (ShrincsSecurityFirstDigest.first root m c (fun r d c' => pure ((r,d),c'))) at hz
      rw [first_state] at hz
      simp only [ShrincsSecurityFirstDigest.first,mem_support_bind_iff] at hz
      obtain ⟨⟨r,cr⟩,_,⟨d,cd⟩,_,hp⟩ := hz
      simp only [support_pure,Set.mem_singleton_iff] at hp
      subst z; exact install cover root m r d

private theorem local_rate (q : Marked.Domain) (s : St) (cover : Covers s.1 s.2) :
    Pr[fun x => bad q s x.1=true | (impl q).run s] ≤ risk q s := by
  simp only [impl,StateT.run,probEvent_map]
  obtain ⟨c,l⟩ := s
  cases q with
  | inl w => simp [bad,ShrincsSecurityDigestCoupled.mismatch,Function.comp_def]
  | inr key =>
    obtain ⟨root,m⟩ := key
    by_cases hf : c (.inr (.inr m))=none
    · simp only [Function.comp_def,bad,ShrincsSecurityDigestCoupled.mismatch,hf,Option.isNone_none,Bool.true_and,
        programmed,StateT.run,if_true,ShrincsSecurityFirstDigest.programmed, bind_assoc,pure_bind]
      refine le_trans ?_ (prior_history root m l)
      rw [probEvent_bind_eq_tsum,probEvent_eq_tsum_ite]
      apply ENNReal.tsum_le_tsum
      intro r
      by_cases hit : request root m r ∈ l
      · rw [if_pos hit]; exact mul_le_of_le_one_right zero_le probEvent_le_one
      · have hc : c (.inl (request root m r))=none := by by_contra hn; exact hit (cover root m r hf hn)
        simp [hc,hit]
    · have ff : (c (.inr (.inr m))).isNone=false := by cases he : c (.inr (.inr m)) <;> simp_all
      simp [Function.comp_def,bad,ShrincsSecurityDigestCoupled.mismatch,ff]

private theorem credit (q : Marked.Domain) (s : St) :
    risk q s + expectedValue ((impl q).run s) (fun x => pending x.2) ≤ paid q s + pending s := by
  simp only [impl,StateT.run,expectedValue_map]
  change risk q s + expectedValue ((programmed q).run s.1) (fun _ => ((next q s.2).length : ENNReal) * ε) ≤ _
  rw [expectedValue_const probFailure_eq_zero]
  obtain ⟨c,l⟩ := s
  cases q with
  | inl sq =>
    cases sq with
    | inl coin => simp [risk,guesses,next,paid,pending]
    | inr op =>
      cases op with
      | inr op => simp [risk,guesses,next,paid,pending]
      | inl q =>
        by_cases ht : tag q=3 <;> simp [risk,guesses,next,paid,pending,advanceRate,ht,add_mul,add_comm]
  | inr key =>
    obtain ⟨root,m⟩ := key
    simp only [risk,guesses,next,paid,pending,zero_add,←add_mul,← Nat.cast_add]
    rw [Nat.add_comm,balance]

/-- Expected probability loss on the programmed transcript, with one credit
from each actual prior public digest call and no charge from unrelated calls. -/
theorem bound {α : Type} (p : Program α) (c : Cache) (l : Ledger) (cover : Covers c l) :
    Pr[fun x => x.2.2=true | (simulateQ (mon impl bad) p).run ((c,l),false)] ≤
      sumRisk impl paid p (c,l) + pending (c,l) :=
  (union impl bad risk p (c,l) (fun s => Covers s.1 s.2) cover covered_next local_rate).trans
    (amortize impl risk p (c,l) paid pending credit)

theorem projection {α : Type} (p : Program α) (s : St × Bool) :
    Prod.map id (fun st : St × Bool => (st.1.1,st.2)) <$> (simulateQ (mon impl bad) p).run s =
      (simulateQ ShrincsSecurityDigestCoupled.annotated p).run (s.1.1,s.2) := by
  apply map_run_simulateQ_eq_of_query_map_eq
  intro q st
  simp only [mon,impl,ShrincsSecurityDigestCoupled.annotated,StateT.run,Functor.map_map]
  rfl

theorem empty {α : Type} (p : Program α) :
    Pr[fun r => r.2.2=true | (simulateQ ShrincsSecurityDigestCoupled.annotated p).run (∅,false)] ≤
        sumRisk impl paid p (∅,[]) := by
  rw [←projection p ((∅,[]),false),probEvent_map]
  change Pr[fun r => r.2.2=true | (simulateQ (mon impl bad) p).run ((∅,[]),false)] ≤ _
  simpa only [pending,List.length_nil,Nat.cast_zero,zero_mul,add_zero] using bound p ∅ [] empty_covers

end ShrincsGolfCandidate.ShrincsSecurityDigestCharges
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestCharges.bound
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestCharges.empty
