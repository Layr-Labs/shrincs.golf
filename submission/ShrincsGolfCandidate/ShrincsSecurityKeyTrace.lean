import ShrincsGolfCandidate.ShrincsSecurityClassifiedGuessing
import ShrincsGolfCandidate.ShrincsSecurityPublicTrace

/-! Evaluate the hidden-key flag from a common public call transcript after
the run. This holds for arbitrary cache state, programmed digests and labels. -/
namespace ShrincsGolfCandidate.ShrincsSecurityKeyTrace
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsPrivateEncoding ShrincsPrivateCoupling ShrincsSecurityDigestGame ShrincsSecurityMarkedTransfer ShrincsSecurityPublicTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

noncomputable def hit (key : SecretKey) (qs : List Query) := qs.any (fun q => guessesKey key (.inl q))

private theorem step (key : SecretKey) (q : Marked.Domain) (qs : List Query) :
    hit key (extend q qs) = (hit key qs || setter key q) := by
  cases q with
  | inr pair => simp [hit,extend,setter]
  | inl w =>
    cases w with
    | inl coin => simp [hit,extend,setter,flag]
    | inr i => cases i <;> simp [hit,extend,setter,flag,guessesKey,Bool.or_comm]

variable {σ : Type} (impl : QueryImpl Marked (StateT σ ProbComp))

theorem projection {α : Type} (key : SecretKey) (p : Program α) (st : σ) (qs : List Query) :
    (fun r => ((r.1,hit key r.2.2),r.2.1)) <$> (simulateQ (withTrace impl) p).run (st,qs) =
      (simulateQ impl (observe key p (hit key qs))).run st := by
  induction p using OracleComp.inductionOn generalizing st qs with
  | pure a => rfl
  | query_bind q k ih =>
    change _ = (simulateQ impl ((liftM (Marked.query q) : Program _) >>= fun a => observe key (k a) (hit key qs || setter key q))).run st
    rw [simulateQ_query_bind,StateT.run_bind,simulateQ_query_bind,StateT.run_bind,map_bind]
    change ((((fun x => (x.1,x.2,extend q qs)) <$> (impl q).run st) >>= fun s =>
      (fun r => ((r.1,hit key r.2.2),r.2.1)) <$> (simulateQ (withTrace impl) (k s.1)).run s.2)) =
      ((impl q).run st >>= fun s => (simulateQ impl (observe key (k s.1) (hit key qs || setter key q))).run s.2)
    rw [bind_map_left]
    apply bind_congr
    intro x
    simpa only [Function.comp_def,step] using ih x.1 x.2 (extend q qs)

private theorem fixed (qs : List Query) : Pr[fun key => hit key qs=true | ($ᵗ SecretKey)] ≤
    (qs.map ShrincsSecurityDomainRates.keyRate).sum := by
  simpa only [ShrincsPrivateGuessing.hit,List.any_map,Function.comp_def,ShrincsSecurityClassifiedGuessing.rate,List.map_map,hit] using
    ShrincsSecurityClassifiedGuessing.transcript (qs.map (Sum.inl : Query → Input))

/-- Averaging over an arbitrary, key-independent handler. The state may
include the entire signing tape and the independent private and public tables. -/
theorem averaged {α : Type} (p : Program α) (st : σ) :
    Pr[fun r => r.1.2=true | (($ᵗ SecretKey) >>= fun key => (simulateQ impl (observe key p false)).run st)] ≤
      expectedValue ((simulateQ (withTrace impl) p).run (st,[])) (fun r => (r.2.2.map ShrincsSecurityDomainRates.keyRate).sum) := by
  have hp (key : SecretKey) := projection impl key p st []
  simp only [hit,List.any_nil] at hp
  simp_rw [← hp,map_eq_bind_pure_comp]
  rw [probEvent_bind_bind_swap,probEvent_bind_eq_expectedValue]
  apply expectedValue_mono
  intro r
  change Pr[fun x : (α × Bool) × σ => x.1.2=true | (($ᵗ SecretKey) >>= (pure ∘ fun key => ((r.1,hit key r.2.2),r.2.1)))] ≤ _
  rw [←map_eq_bind_pure_comp,probEvent_map]
  exact fixed _

end ShrincsGolfCandidate.ShrincsSecurityKeyTrace
#print axioms ShrincsGolfCandidate.ShrincsSecurityKeyTrace.averaged
