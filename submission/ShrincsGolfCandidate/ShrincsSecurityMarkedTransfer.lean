import ShrincsGolfCandidate.ShrincsSecurityDigestCoupled
import ShrincsGolfCandidate.ShrincsSecurityPrivateCoupled

/-! Merge the private and first-signer hops in the actual budgeted candidate
interaction, carrying the hidden-key hit through digest programming. -/
namespace ShrincsGolfCandidate.ShrincsSecurityMarkedTransfer
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateEncoding ShrincsPrivateCoupling
open ShrincsSecurityDigestGame ShrincsSecurityDigestBudget ShrincsSecurityDomainRates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

noncomputable def setter (key : SecretKey) : Marked.Domain → Bool
  | .inl q => flag key q
  | .inr _ => false

/-- The signing pair never addresses either hidden private frame on its public
half. Its private half is an internal operation, which also cannot flag guessing. -/
private theorem public_safe (key : SecretKey) (root : ShrincsSha2.Node) (m : Message) (r : BitVec 256) :
    flag key (.inr (.inl (ShrincsSecurityDigestPrior.request root m r))) = false := by
  classical
  have no : ¬ ∃ i, ShrincsPrivateEncoding.request key i = ShrincsSecurityDigestPrior.request root m r := by
    rintro ⟨i,he⟩
    have hh := secret_tag key i
    rw [he,digest_tag] at hh
    omega
  simp [flag,guessesKey,no]

/-- A syntactic monitor that adds no views or queries, even on an early stop. -/
noncomputable def observe (key : SecretKey) {α : Type} (p : Program α) (b : Bool) : Program (α × Bool) :=
  OracleComp.construct (fun a b => pure (a,b)) (fun q _ rec b => do
    let a ← liftM (Marked.query q)
    rec a (b || setter key q)) p b

private theorem obs_pure (key : SecretKey) {α : Type} (a : α) (b : Bool) : observe key (pure a) b = pure (a,b) := rfl
private theorem obs_query (key : SecretKey) {α : Type} (q : Marked.Domain) (k : Marked.Range q → Program α) (b : Bool) :
    observe key ((liftM (Marked.query q) : Program _) >>= k) b =
      ((liftM (Marked.query q) : Program _) >>= fun a => observe key (k a) (b || setter key q)) := by
  rfl

noncomputable def mergeImpl (key : SecretKey) : QueryImpl Marked (StateT Cache ProbComp)
  | .inl q => ordinary true key q
  | .inr (root,m) => fun c => do
    let (r,c') ← (ordinary true key (.inr (.inr (.inr m)))).run c
    let (d,c'') ← (ordinary true key (.inr (.inl (ShrincsSecurityDigestPrior.request root m r)))).run c'
    pure ((r,d),c'')

private theorem agrees (key : SecretKey) (q : Marked.Domain) (h : setter key q = false) :
    mergeImpl key q = actual q := by
  cases q with
  | inl q => rw [mergeImpl,actual,ordinary_agrees key q h,ideal_ignores_key key 0]
  | inr pair =>
    obtain ⟨root,m⟩ := pair
    have h1 := ordinary_agrees key (.inr (.inr (.inr m))) (by rfl)
    have h2 (r : BitVec 256) := ordinary_agrees key (.inr (.inl (ShrincsSecurityDigestPrior.request root m r))) (public_safe key root m r)
    simp only [mergeImpl,actual,ShrincsSecurityFirstDigest.first,h1,h2,ideal_ignores_key key 0]

private theorem obs_stays {α : Type} (key : SecretKey) (p : Program α) (c : Cache) :
    ∀ out ∈ support ((simulateQ actual (observe key p true)).run c), out.1.2=true := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => simp [obs_pure]
  | query_bind q k ih =>
    rw [obs_query,simulateQ_query_bind,StateT.run_bind]
    change ∀ out ∈ support ((actual q).run c >>= fun x => (simulateQ actual (observe key (k x.1) (true || setter key q))).run x.2), _
    intro out hout
    rw [mem_support_bind_iff] at hout
    obtain ⟨x,_,h⟩ := hout
    exact ih x.1 x.2 out h

theorem key_hop {α : Type} (key : SecretKey) (p : Program α) (c : Cache) (ev : α × Cache → Prop) :
    Pr[ev | (simulateQ (mergeImpl key) p).run c] ≤
    Pr[fun out => ev (out.1.1,out.2) ∨ out.1.2=true | (simulateQ actual (observe key p false)).run c] := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a =>
    classical
    simp [obs_pure,probEvent_pure]
  | query_bind q k ih =>
    rw [obs_query,simulateQ_query_bind,StateT.run_bind,simulateQ_query_bind,StateT.run_bind]
    change Pr[ev | ((mergeImpl key q).run c >>= fun x => (simulateQ (mergeImpl key) (k x.1)).run x.2)] ≤
      Pr[_ | ((actual q).run c >>= fun x => (simulateQ actual (observe key (k x.1) (false || setter key q))).run x.2)]
    cases hh : setter key q with
    | false =>
      rw [agrees key q hh,probEvent_bind_eq_tsum,probEvent_bind_eq_tsum]
      exact ENNReal.tsum_le_tsum (fun x => mul_le_mul' le_rfl (ih x.1 x.2))
    | true =>
      refine probEvent_le_one.trans_eq (probEvent_eq_one ?_).symm
      refine ⟨probFailure_eq_zero,fun out hs => ?_⟩
      rw [mem_support_bind_iff] at hs
      obtain ⟨step,_,hs⟩ := hs
      exact Or.inr (obs_stays key (k step.1) step.2 out hs)

/-- Before cutting, both interpreters give exactly the same output, cost and final cache. -/
theorem realization (key : SecretKey) {α : Type} (p : Program α) (c : Cache) :
    ShrincsQueryCutoff.run (ordinary true key) splitCharge (simulateQ realize p) c =
      ShrincsQueryCutoff.run (mergeImpl key) charge p c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure x => simp
  | query_bind q k ih =>
    rw [simulateQ_query_bind, ShrincsQueryCutoff.run_query]
    cases q with
    | inl q =>
      change ShrincsQueryCutoff.run (ordinary true key) splitCharge
        ((liftM (SplitWorld.query q) : OracleComp SplitWorld _) >>= _) c = _
      rw [ShrincsQueryCutoff.run_query]
      apply bind_congr
      intro step
      rw [ih]
      rfl
    | inr pair =>
      obtain ⟨root,m⟩ := pair
      change ShrincsQueryCutoff.run (ordinary true key) splitCharge
        (pairActual (root,m) >>= fun row => simulateQ realize (k row)) c = _
      simp only [pairActual, bind_assoc, pure_bind]
      change ShrincsQueryCutoff.run (ordinary true key) splitCharge
        ((liftM (SplitWorld.query (.inr (.inr (.inr m)))) : OracleComp SplitWorld _) >>= _) c = _
      rw [ShrincsQueryCutoff.run_query]
      simp only [mergeImpl, StateT.run, bind_assoc, pure_bind]
      apply bind_congr
      rintro ⟨r,cr⟩
      change (fun res => (res.1,splitCharge (.inr (.inr (.inr m))) + res.2.1,res.2.2)) <$>
        ShrincsQueryCutoff.run (ordinary true key) splitCharge
          ((liftM (SplitWorld.query (.inr (.inl (ShrincsSecurityDigestPrior.request root m r)))) : OracleComp SplitWorld _) >>= _) cr = _
      rw [ShrincsQueryCutoff.run_query]
      simp only [map_bind]
      apply bind_congr
      rintro ⟨d,cd⟩
      rw [ih]
      simp [Functor.map_map, charge, ShrincsPrivateGuessing.charge, ← Nat.add_assoc]

private theorem erase_cost (key : SecretKey) {α : Type} (p : Program α) (c : Cache) :
    (fun r => (r.1,r.2.2)) <$> ShrincsQueryCutoff.run (mergeImpl key) charge p c = (simulateQ (mergeImpl key) p).run c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure x => simp
  | query_bind q k ih =>
    rw [ShrincsQueryCutoff.run_query, simulateQ_query_bind]
    simp only [StateT.run_bind, map_bind, Functor.map_map]
    apply bind_congr
    intro step
    exact ih step.1 step.2

/-- The counted, adaptive ideal experiment has the same winning probability
as the marked experiment cut at its two-call boundaries. -/
theorem contract_event (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (budget : Nat) :
    Pr[fun r => r.1 = some true | (simulateQ (ordinary true key) (ShrincsQueryCutoff.cut splitCharge (ShrincsPrivateGame.game a) budget)).run ∅] =
      Pr[fun r => r.1 = some true |
        (simulateQ (mergeImpl key) (ShrincsQueryCutoff.cut charge (game a) budget)).run ∅] := by
  rw [← ShrincsPrivateGuessing.erase_cost, ← erase_cost key]
  simp only [probEvent_map, Function.comp_def]
  have hs := ShrincsQueryCutoff.cut_event (ordinary true key) splitCharge (ShrincsPrivateGame.game a)
    budget ∅ (fun b _ _ => b = true)
  have hm := ShrincsQueryCutoff.cut_event (mergeImpl key) charge (game a) budget ∅ (fun b _ _ => b = true)
  calc
    _ = _ := by
      apply probEvent_ext
      rintro ⟨o,n,c⟩ _
      cases o <;> simp
    _ = _ := hs
    _ = _ := by rw [← erase_game a, realization]
    _ = _ := hm.symm
    _ = Pr[fun r => r.1 = some true | ShrincsQueryCutoff.run (mergeImpl key) charge (ShrincsQueryCutoff.cut charge (game a) budget) ∅] := by
      apply probEvent_ext
      rintro ⟨o,n,c⟩ _
      cases o <;> simp

/-- Original counted candidate game to a single distribution carrying BOTH
bad-event flags. Key generation, first signing, all external queries and the
final verifier still share the same programmed cache and measured cutoff. -/
theorem candidate (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) :
    Pr[fun r => r.1=true ∧ r.2≤Q |
      ShrincsSecurityGame.experiment (ShrincsContract.program ShrincsMachine.publicSeed) a] ≤
    Pr[fun r => (r.1.1=some true ∨ r.1.2=true) ∨ r.2.2=true | (($ᵗ SecretKey) >>= fun key =>
      (simulateQ ShrincsSecurityDigestCoupled.annotated (observe key (ShrincsQueryCutoff.cut charge (game a) Q) false)).run (∅,false))] := by
  rw [ShrincsSplitExperiment.experiment_samples_secret]
  simp only [probEvent_bind_eq_tsum]
  change (∑' key : SecretKey, Pr[= key | $ᵗ SecretKey] *
    Pr[fun r => r.1=true ∧ r.2≤Q |
      (simulateQ countedOracle (ShrincsPrivateGame.rawGame key a)).run.run' ∅]) ≤ _
  apply ENNReal.tsum_le_tsum
  intro key
  apply mul_le_mul' le_rfl
  rw [← ShrincsPrivateGame.realize_game, ShrincsPrivateExperiment.realized_budget_event]
  simp only [StateT.run'_eq,probEvent_map,Function.comp_def]
  rw [contract_event key a Q]
  let p := ShrincsQueryCutoff.cut charge (game a) Q
  have hk := key_hop key p ∅ (fun x => x.1=some true)
  have hd := ShrincsSecurityDigestCoupled.coupled (observe key p false) ∅ (fun x => x.1.1=some true ∨ x.1.2=true)
  exact hk.trans hd

end ShrincsGolfCandidate.ShrincsSecurityMarkedTransfer
#print axioms ShrincsGolfCandidate.ShrincsSecurityMarkedTransfer.key_hop
#print axioms ShrincsGolfCandidate.ShrincsSecurityMarkedTransfer.candidate
