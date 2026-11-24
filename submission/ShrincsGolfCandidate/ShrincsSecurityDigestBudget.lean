import ShrincsGolfCandidate.ShrincsSecurityDigestGame

/-! Preserve the exact cost event when adjacent signer calls are grouped. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestBudget
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateCoupling ShrincsSecurityDigestGame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev splitCharge := ShrincsPrivateGuessing.charge

def charge : Marked.Domain → Nat
  | .inl q => splitCharge q
  | .inr _ => 2

noncomputable def actual : QueryImpl Marked (StateT Cache ProbComp)
  | .inl q => ordinary false 0 q
  | .inr (root,m) => fun c => ShrincsSecurityFirstDigest.first root m c
      (fun r d c' => pure ((r,d),c'))

/-- Before cutting, both interpreters give exactly the same output, cost and final cache. -/
theorem realization {α : Type} (p : Program α) (c : Cache) :
    ShrincsQueryCutoff.run (ordinary false 0) splitCharge (simulateQ realize p) c =
      ShrincsQueryCutoff.run actual charge p c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure x => simp
  | query_bind q k ih =>
    rw [simulateQ_query_bind, ShrincsQueryCutoff.run_query]
    cases q with
    | inl q =>
      change ShrincsQueryCutoff.run (ordinary false 0) splitCharge
        ((liftM (SplitWorld.query q) : OracleComp SplitWorld _) >>= _) c = _
      rw [ShrincsQueryCutoff.run_query]
      apply bind_congr
      intro step
      rw [ih]
      rfl
    | inr key =>
      obtain ⟨root,m⟩ := key
      change ShrincsQueryCutoff.run (ordinary false 0) splitCharge
        (pairActual (root,m) >>= fun row => simulateQ realize (k row)) c = _
      simp only [pairActual, bind_assoc, pure_bind]
      change ShrincsQueryCutoff.run (ordinary false 0) splitCharge
        ((liftM (SplitWorld.query (.inr (.inr (.inr m)))) : OracleComp SplitWorld _) >>= _) c = _
      rw [ShrincsQueryCutoff.run_query]
      simp only [actual, ShrincsSecurityFirstDigest.first, StateT.run, bind_assoc, pure_bind]
      apply bind_congr
      rintro ⟨r,cr⟩
      change (fun res => (res.1,splitCharge (.inr (.inr (.inr m))) + res.2.1,res.2.2)) <$>
        ShrincsQueryCutoff.run (ordinary false 0) splitCharge
          ((liftM (SplitWorld.query (.inr (.inl (ShrincsSecurityDigestPrior.request root m r)))) : OracleComp SplitWorld _) >>= _) cr = _
      rw [ShrincsQueryCutoff.run_query]
      simp only [map_bind]
      apply bind_congr
      rintro ⟨d,cd⟩
      rw [ih]
      simp [Functor.map_map, charge, ShrincsPrivateGuessing.charge, ← Nat.add_assoc]

private theorem erase_cost {α : Type} (p : Program α) (c : Cache) :
    (fun r => (r.1,r.2.2)) <$> ShrincsQueryCutoff.run actual charge p c = (simulateQ actual p).run c := by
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
theorem contract_event (a : Adversary ShrincsPrivateGame.sizes) (budget : Nat) :
    Pr[fun r => r.1 = some true | ShrincsPrivateExperiment.ideal a budget] =
      Pr[fun r => r.1 = some true |
        (simulateQ actual (ShrincsQueryCutoff.cut charge (game a) budget)).run ∅] := by
  unfold ShrincsPrivateExperiment.ideal
  rw [← ShrincsPrivateGuessing.erase_cost, ← erase_cost]
  simp only [probEvent_map, Function.comp_def]
  have hs := ShrincsQueryCutoff.cut_event (ordinary false 0) splitCharge (ShrincsPrivateGame.game a)
    budget ∅ (fun b _ _ => b = true)
  have hm := ShrincsQueryCutoff.cut_event actual charge (game a) budget ∅ (fun b _ _ => b = true)
  calc
    _ = _ := by
      apply probEvent_ext
      rintro ⟨o,n,c⟩ _
      cases o <;> simp
    _ = _ := hs
    _ = _ := by rw [← erase_game a, realization]
    _ = _ := hm.symm
    _ = Pr[fun r => r.1 = some true | ShrincsQueryCutoff.run actual charge (ShrincsQueryCutoff.cut charge (game a) budget) ∅] := by
      apply probEvent_ext
      rintro ⟨o,n,c⟩ _
      cases o <;> simp

end ShrincsGolfCandidate.ShrincsSecurityDigestBudget
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestBudget.realization
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestBudget.contract_event
