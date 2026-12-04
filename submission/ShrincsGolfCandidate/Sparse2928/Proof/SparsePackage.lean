import ShrincsGolfCandidate.Sparse2928.Proof.SparseHonest

namespace Sparse2928.Package
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist BigOperators
open ShrincsGolfCandidate.V3 Spec
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

private theorem bounded_ne {q r : Query} (hne : q ≠ r) (hq : q.1 < 6) (hr : r.1 < 6) :
    bounded q hq ≠ bounded r hr := by
  intro he
  exact hne (congrArg (fun b : BoundedQuery => (⟨b.1.val, b.2⟩ : Query)) he)

private theorem extend_update (c : QueryCache HashSpec) (f : FinHash) (q : Query)
    (hq : q.1 < 6) (hc : c q = none) (v : BitVec 256) :
    extend (c.cacheQuery q v) f = extend c (Function.update f (bounded q hq) v) := by
  classical
  funext r
  by_cases e : q = r
  · subst r
    simp [extend, QueryCache.cacheQuery, hc, hq]
  · by_cases hr : r.1 < 6
    · simp [extend, QueryCache.cacheQuery, hr, Function.update_of_ne (Ne.symm e),
        Function.update_of_ne (bounded_ne (Ne.symm e) hr hq)]
    · simp [extend, QueryCache.cacheQuery, hr, Function.update_of_ne (Ne.symm e)]

private theorem resample {D : Type} [Fintype D] [DecidableEq D]
    [SampleableType (D → BitVec 256)] {α : Type} (q : D) (k : (D → BitVec 256) → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let f ← $ᵗ (D → BitVec 256); k (Function.update f q v)] =
      𝒮[($ᵗ (D → BitVec 256)) >>= k] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) q
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

attribute [local irreducible] tableSampler drawTable extend

theorem drawTable_no_failure : Pr[⊥ | drawTable] = 0 := by
  unfold drawTable
  exact @probFailure_uniformSample FinHash tableSampler

theorem eager {α : Type} (program : OracleComp HashSpec α)
    (all : AllQueriesBounded program) (c : QueryCache HashSpec) :
    𝒮[(simulateQ HashSpec.randomOracle program).run' c] =
      𝒮[drawTable >>= fun f => pure (evalWithAnswerFn (extend c f) program)] := by
  classical
  induction program using OracleComp.inductionOn generalizing c with
  | pure a =>
    apply evalSPMF_ext
    intro y
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, evalWithAnswerFn_pure,
      probOutput_bind_const, drawTable_no_failure, tsub_zero, one_mul]
  | query_bind q k ih =>
    have hq : q.1 < 6 := all.1
    have hk (v : BitVec 256) : AllQueriesBounded (k v) := all.2 v
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    change 𝒮[(HashSpec.randomOracle q).run c >>= fun u =>
      (simulateQ HashSpec.randomOracle (k u.1)).run' u.2] = _
    rw [randomOracle.run_eq]
    have answer (h : Hash) :
        evalWithAnswerFn h (liftM (HashSpec.query q) >>= k) =
          evalWithAnswerFn h (k (h q)) := by
      rw [evalWithAnswerFn_bind,
        show evalWithAnswerFn h (liftM (HashSpec.query q)) = h q from simulateQ_spec_query h q]
    simp only [answer]
    cases hc : c q with
    | some v =>
      simp only [pure_bind]
      simpa only [show ∀ f, extend c f q = v by intro f; simp [extend, hc]] using ih v (hk v) c
    | none =>
      simp only [bind_assoc, pure_bind]
      let next : FinHash → ProbComp α := fun f =>
        pure (evalWithAnswerFn (extend c f) (k (extend c f q)))
      trans 𝒮[do let v ← $ᵗ BitVec 256; let f ← drawTable; next (Function.update f (bounded q hq) v)]
      · apply evalSPMF_bind_congr' _
        intro v
        rw [ih v (hk v) (c.cacheQuery q v)]
        apply evalSPMF_bind_congr' _
        intro f
        have hval : extend c (Function.update f (bounded q hq) v) q = v := by
          simp [extend, hc, hq]
        simp only [next, hval, extend_update c f q hq hc v]
      · unfold drawTable
        exact @resample BoundedQuery _ _ tableSampler α (bounded q hq) next

theorem moment_of_bound (budget count : Nat) (positive : 0 < budget)
    (bound : count ≤ budget) :
    (2 : ENNReal) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * count / budget) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER := by
  rw [← ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ (by exact_mod_cast positive : (0 : ℝ) < budget)).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (Nat.cast_nonneg _)

private theorem honest_bounded (sub : Submission) (hbnd : ∀ p (i : Input sub.sizes p), AllQueriesBounded (sub.run p i)) (sk : SecretKey) (msg : Message) :
    AllQueriesBounded (sub.honest sk msg) := by
  unfold Submission.honest
  apply allQueriesBounded_bind (hbnd .keygen sk)
  intro kg
  split
  · apply allQueriesBounded_bind (hbnd .sign (sk, msg))
    intro sg
    split
    · apply allQueriesBounded_bind (hbnd .verify _)
      intro vr
      exact allQueriesBounded_pure _
    · exact allQueriesBounded_pure _
  · exact allQueriesBounded_pure _

theorem every_message_bounded (sub : Submission) (hbnd : ∀ p (i : Input sub.sizes p), AllQueriesBounded (sub.run p i)) (sk : SecretKey) :
    AllQueriesBounded (sub.everyMessageSucceeds sk) := by
  have loop (messages : List Message) (ok : Bool) :
      AllQueriesBounded (forIn messages ok fun msg yes => do
        let result ← sub.honest sk msg
        pure (ForInStep.yield (yes && result.success))) := by
    induction messages generalizing ok with
    | nil => exact allQueriesBounded_pure _
    | cons msg messages ih =>
      rw [List.forIn_cons]
      simp only [bind_assoc, pure_bind]
      exact allQueriesBounded_bind (honest_bounded sub hbnd sk msg) (fun _ => ih _)
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList true

theorem all_messages_success (sub : Submission) (sk : SecretKey) (h : Hash)
    (honest : ∀ msg, (evalWithAnswerFn h (sub.honest sk msg)).success = true) :
    evalWithAnswerFn h (sub.everyMessageSucceeds sk) = true := by
  have loop (messages : List Message) :
      evalWithAnswerFn h (forIn messages true fun msg ok => do
        let result ← sub.honest sk msg
        pure (ForInStep.yield (ok && result.success))) = true := by
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg messages ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, honest, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList

theorem compact_expectation (sub : Submission) (hbnd : ∀ p (i : Input sub.sizes p), AllQueriesBounded (sub.run p i)) (sk : SecretKey) (msg : Message)
    (value : HonestResult → ENNReal) :
    expectedValue (withRandomOracle (sub.honest sk msg)) value =
      expectedValue drawTable (fun f => value (evalWithAnswerFn (extend ∅ f) (sub.honest sk msg))) := by
  rw [withRandomOracle, expectation_eq_of_law (eager _ (honest_bounded sub hbnd sk msg) ∅),
    expectation_bind]
  simp only [expectation_pure]

private theorem signExponent_mono {a b : Nat} (h : a ≤ b) : signExponent a ≤ signExponent b :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)


theorem compressionBudgets (sub : Submission)
    (bounds : ∀ p (i : Input sub.sizes p), AllQueriesBounded (sub.run p i))
    (kg : ∀ h sk m, (evalWithAnswerFn h (sub.honest sk m)).compressions .keygen ≤ Cost.tree 3)
    (sg : ∀ h sk m, (evalWithAnswerFn h (sub.honest sk m)).compressions .sign ≤ Honest.work h sk m) :
    sub.CompressionBudgets := by
  intro sk program budget hb
  rw [expectation_bind]
  apply expectedValue_le_of_le
  intro msg
  rw [compact_expectation sub bounds]
  cases program <;> simp only [Program.budget,Option.some.injEq,reduceCtorEq] at hb
  · subst budget
    apply expectedValue_le_of_le
    intro f
    exact moment_of_bound _ _ (by decide) ((kg _ sk msg).trans Cost.keygen_budget)
  · subst budget
    refine (expectedValue_mono drawTable ?_).trans (Honest.signing sk msg)
    intro f
    exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (signExponent_mono (sg _ sk msg))

theorem completeness (sub : Submission)
    (bounds : ∀ p (i : Input sub.sizes p), AllQueriesBounded (sub.run p i))
    (correct : ∀ h sk m, (counters Circuit.root h sk m).isSome = true →
      (evalWithAnswerFn h (sub.honest sk m)).success = true) : sub.Completeness := by
  intro sk
  let run := sub.everyMessageSucceeds sk
  let check : FinHash → Bool := fun f => evalWithAnswerFn (extend ∅ f) run
  have law : 𝒮[withRandomOracle run] = 𝒮[check <$> drawTable] := by
    rw [withRandomOracle,map_eq_bind_pure_comp]
    exact eager run (every_message_bounded sub bounds sk) ∅
  change 1 - FAILURE ≤ Pr[= true | withRandomOracle run]
  rw [←probEvent_eq_eq_probOutput,event_eq_of_law law,probEvent_map]
  apply probEvent_one_sub_le_of_compl_le drawTable_no_failure
  refine (probEvent_mono (q:=fun f => signingFailure Circuit.root (extend ∅ f) sk) ?_).trans (any_signing_failure _ _)
  intro f _ fails
  by_contra good
  apply fails
  exact all_messages_success sub sk _ (fun m => correct _ sk m (counters_succeed _ _ _ good _))

end Sparse2928.Package
#print axioms Sparse2928.Package.completeness
#print axioms Sparse2928.Package.compressionBudgets
