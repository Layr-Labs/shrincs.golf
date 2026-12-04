import ShrincsGolfCandidate.Sparse2928.Proof.SparsePublicPackage
import ShrincsGolfCandidate.V3.RvCommon
namespace Sparse2928.CacheBounds
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist BigOperators
open ShrincsGolfCandidate.V3 Spec
open scoped ENNReal
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
/-- Each fixed hash follows only six-block-or-shorter queries. -/
def Fixed {α:Type} (p:OracleComp HashSpec α):Prop:=
  ∀ (h:Hash)(i:Nat), RvCommon.boundedOn p (fun _=>h) i=true
/-- Test precisely the oracles that can realize the current cache. -/
def Under {α:Type} (c:QueryCache HashSpec)(p:OracleComp HashSpec α):Prop:=
  ∀ (h:Hash), c.AgreesWithFn h → ∀ i:Nat, RvCommon.boundedOn p (fun _=>h) i=true
theorem fixed_under {α:Type} {p:OracleComp HashSpec α} (bound:Fixed p) (c:QueryCache HashSpec):Under c p:=
  fun h _ => bound h
theorem fixed_pure {α:Type}(x:α):Fixed (pure x):=fun _ _=>rfl
theorem fixed_bind {α β:Type} {p:OracleComp HashSpec α}{f:α→OracleComp HashSpec β}
    (hp:Fixed p)(hf:∀x,Fixed (f x)):Fixed (p >>= f):=by
  intro h i
  have liftBound {γ:Type}(m:OracleComp HashSpec γ)(g:γ→OracleComp HashSpec β)(hg:∀x,Fixed (g x))
      (n:Nat)(hm:RvCommon.boundedOn m (fun _=>h) n=true):RvCommon.boundedOn (m >>= g) (fun _=>h) n=true:=by
    induction m using OracleComp.inductionOn generalizing n with
    | pure x=>simpa only [pure_bind] using hg x h n
    | query_bind q k sub=>
      change (decide (q.1<6) && RvCommon.boundedOn (k (h q)) (fun _=>h) (n+1))=true at hm
      rw [bind_assoc]
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hm).1,sub (h q) (n+1) (Bool.and_eq_true_iff.mp hm).2⟩
  exact liftBound p f hf i (hp h i)

theorem all_fixed {α:Type}{p:OracleComp HashSpec α}(all:Spec.AllQueriesBounded p):Fixed p:=by
  induction p using OracleComp.inductionOn with
  | pure x=>exact fixed_pure x
  | query_bind q k ih=>intro h i;exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true all.1,ih (h q) (all.2 _) h (i+1)⟩

theorem indices {α:Type}(p:OracleComp HashSpec α)(h:Hash)(i j:Nat):
    RvCommon.boundedOn p (fun _=>h) i=RvCommon.boundedOn p (fun _=>h) j:=by
  induction p using OracleComp.inductionOn generalizing i j with
  | pure x=>rfl
  | query_bind q k ih=>exact congrArg (fun x=>decide (q.1<6) && x) (ih (h q) (i+1) (j+1))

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

theorem eager {α : Type} (program : OracleComp HashSpec α)
    (c : QueryCache HashSpec) (all : Under c program) :
    𝒮[(simulateQ HashSpec.randomOracle program).run' c] =
      𝒮[drawTable >>= fun f => pure (evalWithAnswerFn (extend c f) program)] := by
  classical
  induction program using OracleComp.inductionOn generalizing c with
  | pure a =>
    apply evalSPMF_ext
    intro y
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, evalWithAnswerFn_pure,
      probOutput_bind_const, Package.drawTable_no_failure, tsub_zero, one_mul]
  | query_bind q k ih =>
    have path (h:Hash)(ag:c.AgreesWithFn h)(i:Nat):(decide (q.1<6) && RvCommon.boundedOn (k (h q)) (fun _=>h) (i+1))=true:=all h ag i
    let complete:Hash:=fun q=>(c q).getD 0
    have consistent:c.AgreesWithFn complete:=by intro j v hv;simp [complete,hv]
    have hq:q.1<6:=of_decide_eq_true (Bool.and_eq_true_iff.mp (path complete consistent 0)).1
    have afterQ (h:Hash)(ag:c.AgreesWithFn h)(i:Nat):RvCommon.boundedOn (k (h q)) (fun _=>h) i=true :=
      (indices (k (h q)) h i (0+1)).trans (Bool.and_eq_true_iff.mp (path h ag 0)).2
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
      simpa only [show ∀ f, extend c f q = v by intro f; simp [extend, hc]] using ih v c (fun h ag i=>by simpa only [ag hc] using afterQ h ag i)
    | none =>
      simp only [bind_assoc, pure_bind]
      let next : FinHash → ProbComp α := fun f =>
        pure (evalWithAnswerFn (extend c f) (k (extend c f q)))
      trans 𝒮[do let v ← $ᵗ BitVec 256; let f ← drawTable; next (Function.update f (bounded q hq) v)]
      · apply evalSPMF_bind_congr' _
        intro v
        have nextBound:Under (c.cacheQuery q v) (k v):=by
          intro h ag i
          obtain ⟨prev,hv⟩:=(QueryCache.agreesWithFn_cacheQuery_iff c q v h hc).mp ag
          simpa only [hv] using afterQ h prev i
        rw [ih v (c.cacheQuery q v) nextBound]
        apply evalSPMF_bind_congr' _
        intro f
        have hval : extend c (Function.update f (bounded q hq) v) q = v := by
          simp [extend, hc, hq]
        simp only [next, hval, extend_update c f q hq hc v]
      · unfold drawTable
        exact @resample BoundedQuery _ _ tableSampler α (bounded q hq) next

end Sparse2928.CacheBounds
#print axioms Sparse2928.CacheBounds.eager
