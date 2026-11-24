import ShrincsGolfCandidate.ShrincsSecurityBlindKeyProjection
import ShrincsGolfCandidate.ShrincsSecurityBlindBilling
namespace ShrincsGolfCandidate.ShrincsSecurityBlindKeyRisk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityBlindExposure (State Program run initial)
open ShrincsSecurityBlindKeyProjection (stamp project initial_map)
open ShrincsSecurityBlindBilling (answer)
open ShrincsSecurityLifetimeTape (Row)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityExposure (game)
open ShrincsSecurityKeyTrace (hit)
open ShrincsSecurityDomainRates (keyRate)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 250000
set_option linter.constructorNameAsVariable false

abbrev Output := Option Bool × State
noncomputable def experiment (hi : Half) (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (t : List Row) : ProbComp Output :=
  ($ᵗ Half) >>= fun g => simulateQ (answer g) (run hi key (game a) Q (initial t))

noncomputable def fee (z : Output) : ENNReal := (z.2.probes.map keyRate).sum

theorem fixed (qs : List Query) : Pr[fun key => hit key qs=true | ($ᵗ SecretKey)] ≤ (qs.map keyRate).sum := by
  simpa only [ShrincsPrivateGuessing.hit,List.any_map,Function.comp_def,ShrincsSecurityClassifiedGuessing.rate,List.map_map,hit] using
    ShrincsSecurityClassifiedGuessing.transcript (qs.map (Sum.inl : Query → ShrincsPrivateEncoding.Input))

theorem projection (hi : Half) (k k' : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (t : List Row) :
    project k <$> experiment hi k' a Q t=experiment hi k a Q t := by
  simp only [experiment,map_bind]; apply bind_congr; intro g
  rw [←simulateQ_map,initial_map]

private theorem flag {α : Type} (p : ProbComp (α × State)) :
    Pr[fun z : α × State => z.2.keyHit=true | (($ᵗ SecretKey) >>= fun key => project key <$> p)] ≤ expectedValue p (fun z => (z.2.probes.map keyRate).sum) := by
  simp_rw [map_eq_bind_pure_comp]
  rw [probEvent_bind_bind_swap,probEvent_bind_eq_expectedValue]
  apply expectedValue_mono; intro z
  change Pr[fun v : α × State => v.2.keyHit=true | (($ᵗ SecretKey) >>= (pure ∘ fun k => project k z))] ≤ _
  rw [←map_eq_bind_pure_comp,probEvent_map]; exact fixed z.2.probes

theorem hit_bound (hi : Half) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (t : List Row) :
    Pr[fun z : Output => z.2.keyHit=true | (($ᵗ SecretKey) >>= fun key => experiment hi key a Q t)] ≤
    expectedValue (($ᵗ SecretKey) >>= fun key => experiment hi key a Q t) fee := by
  have he (key : SecretKey) := projection hi key 0 a Q t
  have eq : (($ᵗ SecretKey) >>= fun key => project key <$> experiment hi 0 a Q t) = (($ᵗ SecretKey) >>= fun key => experiment hi key a Q t) := bind_congr he
  rw [←eq]
  apply (flag (experiment hi 0 a Q t)).trans_eq
  rw [expectedValue_bind]
  simp only [expectedValue_map,fee,project,stamp]
  rw [expectedValue_const probFailure_eq_zero]

theorem flag_exact (hi : Half) (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (t : List Row) (z : Output) (hz : z∈ support (experiment hi key a Q t)) : z.2.keyHit=hit key z.2.probes := by
  rw [←projection hi key 0 a Q t,support_map] at hz
  rcases hz with ⟨x,_,rfl⟩; rfl
private theorem swap_bound {A B X : Type} (p : ProbComp A) (q : ProbComp B) (f : A → B → ProbComp X) (event : X → Prop) (rate : X → ENNReal)
    (h : ∀ b, Pr[event | p >>= fun a => f a b] ≤ expectedValue (p >>= fun a => f a b) rate) :
    Pr[event | p >>= fun a => q >>= fun b => f a b] ≤ expectedValue (p >>= fun a => q >>= fun b => f a b) rate := by
  rw [probEvent_bind_bind_swap,probEvent_bind_eq_expectedValue]
  rw [expectedValue_congr (evalSPMF_ext_iff.mp (evalSPMF_bind_bind_swap p q f)) rate,expectedValue_bind]
  exact expectedValue_mono _ h

theorem law_bound (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (t : List Row) :
    let law : ProbComp Output := ($ᵗ SecretKey) >>= fun k => ($ᵗ Half) >>= fun hi => experiment hi k a Q t
    Pr[fun z : Output => z.2.keyHit=true | law] ≤ expectedValue law fee :=
  swap_bound ($ᵗ SecretKey) ($ᵗ Half) (fun k hi => experiment hi k a Q t) _ fee (fun hi => hit_bound hi a Q t)
end ShrincsGolfCandidate.ShrincsSecurityBlindKeyRisk
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindKeyRisk.hit_bound
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindKeyRisk.law_bound
