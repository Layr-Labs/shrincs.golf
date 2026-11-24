import ShrincsGolfCandidate.ShrincsSecurityDigestAdaptive
import ShrincsGolfCandidate.ShrincsSecurityDomainRates
import VCVio.EvalDist.Expectation

/-! Charge digest programming to prior public digest requests on the
programmed transcript, allowing arbitrary interleaved continuations. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestCoupled
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsPrivateEncoding ShrincsPrivateCoupling ShrincsSecurityDigestGame ShrincsSecurityDigestBudget
open ShrincsSecurityDigestAdaptive ShrincsSecurityDigestPrior ShrincsSecurityDigestLedger
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option linter.constructorNameAsVariable false

noncomputable def mismatch (c : Cache) : (q : Marked.Domain) → Marked.Range q → Bool
  | .inl _, _ => false
  | .inr (root,m), (r,_) => (c (.inr (.inr m))).isNone && (c (.inl (request root m r))).isSome

noncomputable def annotated : QueryImpl Marked (StateT (Cache × Bool) ProbComp) :=
  fun q st => (fun x => (x.1,x.2,st.2 || mismatch st.1 q x.1)) <$> (programmed q).run st.1

theorem projection {α : Type} (p : Program α) (st : Cache × Bool) :
    Prod.map id Prod.fst <$> (simulateQ annotated p).run st = (simulateQ programmed p).run st.1 := by
  apply map_run_simulateQ_eq_of_query_map_eq
  intro q s
  simp only [annotated,StateT.run,Functor.map_map]
  change id <$> programmed q s.1 = _
  exact id_map _

private theorem stays {α : Type} (p : Program α) (c : Cache) :
    ∀ r ∈ support ((simulateQ annotated p).run (c,true)), r.2.2 = true := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind q k ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    change ∀ r ∈ support ((annotated q).run (c,true) >>= fun st => (simulateQ annotated (k st.1)).run st.2), _
    intro r hr
    rw [mem_support_bind_iff] at hr
    obtain ⟨step,hs,hr⟩ := hr
    simp only [annotated,StateT.run,support_map,Set.mem_image] at hs
    obtain ⟨x,_,rfl⟩ := hs
    exact ih x.1 x.2 r hr

private theorem compare_step {α : Type} (q : Marked.Domain) (c : Cache)
    (k : Marked.Range q × Cache → ProbComp α) (hit : α → Prop) :
    Pr[hit | ((actual q).run c >>= k)] ≤
    Pr[fun out => out.2 = true | ((programmed q).run c >>= fun x =>
      (fun a => (a,mismatch c q x.1 || @decide (hit a) (Classical.propDecidable _))) <$> k x)] := by
  classical
  cases q with
  | inl w =>
    simp only [actual,programmed,mismatch,Bool.false_or,probEvent_bind_eq_tsum,probEvent_map,Function.comp_def,decide_eq_true_eq]
    exact le_rfl
  | inr pair =>
    obtain ⟨root,m⟩ := pair
    by_cases fresh : c (.inr (.inr m))=none
    · change Pr[hit | (ShrincsSecurityFirstDigest.first root m c (fun r d c' => pure ((r,d),c')) >>= k)] ≤ _
      have hideal (i : Input) : ordinary false 0 (.inr i) = SplitSpec.randomOracle i := rfl
      have pub (i : Input) (st : Cache) : SplitSpec.randomOracle i st = (SplitSpec.randomOracle i).run st := rfl
      simp only [programmed,StateT.run,fresh,if_true,ShrincsSecurityFirstDigest.first,ShrincsSecurityFirstDigest.programmed,hideal,bind_assoc,pure_bind]
      simp only [pub,randomOracle.run_eq,fresh,bind_assoc,pure_bind]
      rw [probEvent_bind_eq_tsum,probEvent_bind_eq_tsum]
      apply ENNReal.tsum_le_tsum
      intro r
      apply mul_le_mul' le_rfl
      have hv : ((c.cacheQuery (.inr (.inr m)) r) (.inl (request root m r))) = c (.inl (request root m r)) := QueryCache.cacheQuery_of_ne _ _ (by simp)
      rw [hv]
      cases hc : c (.inl (request root m r)) with
      | some d =>
        refine probEvent_le_one.trans_eq ?_
        simp only [mismatch,fresh,hc,Option.isNone_none,Option.isSome_some,Bool.true_and,Bool.true_or]
        simp
      | none =>
        simp only [mismatch,fresh,hc,Option.isNone_none,Option.isSome_none,Bool.true_and,Bool.false_or,bind_assoc,pure_bind,
          probEvent_bind_eq_tsum,probEvent_map,Function.comp_def,decide_eq_true_eq]
        exact le_rfl
    · have ff : (c (.inr (.inr m))).isNone = false := by cases hh : c (.inr (.inr m)) <;> simp_all
      simp only [programmed,StateT.run,fresh,if_false,mismatch,ff,Bool.false_and,Bool.false_or,
        probEvent_bind_eq_tsum,probEvent_map,Function.comp_def,decide_eq_true_eq]
      exact le_rfl

private def wins {α : Type} (event : α × Cache → Prop) (x : α × Cache × Bool) := event (x.1,x.2.1) ∨ x.2.2=true

/-- Merged-versus-programmed event comparison only on the exact histories
where a public H_msg cache entry at a newly sampled signer randomizer was overwritten. -/
theorem coupled {α : Type} (p : Program α) (c : Cache) (event : α × Cache → Prop) :
    Pr[event | (simulateQ actual p).run c] ≤ Pr[wins event | (simulateQ annotated p).run (c,false)] := by
  classical
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => simp [wins]
  | query_bind q k ih =>
    rw [simulateQ_query_bind,StateT.run_bind,simulateQ_query_bind,StateT.run_bind]
    change Pr[event | ((actual q).run c >>= fun x => (simulateQ actual (k x.1)).run x.2)] ≤
      Pr[wins event | ((annotated q).run (c,false) >>= fun x => (simulateQ annotated (k x.1)).run x.2)]
    let cont (x : Marked.Range q × Cache) := (simulateQ annotated (k x.1)).run (x.2,false)
    calc
      _ ≤ Pr[wins event | ((actual q).run c >>= cont)] := by
        rw [probEvent_bind_eq_tsum,probEvent_bind_eq_tsum]
        exact ENNReal.tsum_le_tsum (fun x => mul_le_mul' le_rfl (ih x.1 x.2))
      _ ≤ Pr[fun out => out.2=true | ((programmed q).run c >>= fun x =>
        (fun a => (a,mismatch c q x.1 || @decide (wins event a) (Classical.propDecidable _))) <$> cont x)] := compare_step q c cont _
      _ ≤ _ := by
        change _ ≤ Pr[wins event | (((fun x => (x.1,x.2,false || mismatch c q x.1)) <$> (programmed q).run c) >>= _)]
        rw [bind_map_left,probEvent_bind_eq_tsum,probEvent_bind_eq_tsum]
        apply ENNReal.tsum_le_tsum
        intro x
        apply mul_le_mul' le_rfl
        cases hf : mismatch c q x.1 with
        | false =>
          simp only [Function.comp_def,probEvent_map,hf,Bool.false_or,decide_eq_true_eq,cont]
          exact le_rfl
        | true =>
          simp only [Function.comp_def,Bool.false_or,hf]
          refine probEvent_le_one.trans_eq (probEvent_eq_one ?_).symm
          exact ⟨probFailure_eq_zero,fun r hr => Or.inr (stays (k x.1) x.2 r hr)⟩

end ShrincsGolfCandidate.ShrincsSecurityDigestCoupled
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestCoupled.coupled
