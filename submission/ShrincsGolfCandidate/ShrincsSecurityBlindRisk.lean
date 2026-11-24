import ShrincsGolfCandidate.ShrincsSecurityBlindPublicBudget
import ShrincsGolfCandidate.ShrincsSecurityCombinedRates
/-! The selective binding event and all four charged rates use one common distribution of observable query traces. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindRisk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityBlindRates (monitor billed invoice risk)
open ShrincsSecurityLifetimeTape (Row)
open ShrincsSecurityBlindBilling (answer allowance)
open ShrincsSecurityDomainRates (bindingRate)
open ShrincsSecurityExposureBudget (total)
open ShrincsSecurityBlindExposure (State initial run)
open ShrincsSecurityExposure (game)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option linter.constructorNameAsVariable false

abbrev Output := Option Bool × State

noncomputable def visible (hi : Half) (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat)
    (t : List Row) : ProbComp Output :=
  ($ᵗ Half) >>= fun g => simulateQ (answer g) (run hi key (game a) Q (initial t))

noncomputable def monitored (hi : Half) (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes)
    (Q : Nat) (t : List Row) : ProbComp (Output × ShrincsSecurityBlindHandler.Ghost) :=
  ($ᵗ Half) >>= fun g => (simulateQ (monitor g) (run hi key (game a) Q (initial t))).run (fun _ => none,false)

theorem marginal (hi : Half) (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (t : List Row) :
    Prod.fst <$> monitored hi key a Q t = visible hi key a Q t := by
  simp only [monitored,visible,map_bind,ShrincsSecurityBlindMarginal.monitor_value]

theorem fee_sum (qs : List Query) : (total qs : ENNReal) * risk = (qs.map bindingRate).sum := by
  induction qs with
  | nil => simp [total]
  | cons q qs ih =>
    change ((allowance q + total qs : Nat) : ENNReal) * risk = bindingRate q + (qs.map bindingRate).sum
    rw [Nat.cast_add,add_mul,ShrincsSecurityBlindBilling.allowance_rate,ih]

theorem binding (hi : Half) (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (t : List Row) :
    Pr[fun z => z.2.2 = true | monitored hi key a Q t] ≤ expectedValue (visible hi key a Q t)
      (fun z => (z.2.probes.map bindingRate).sum) := by
  refine (ShrincsSecurityBlindRates.from_empty (run hi key (game a) Q (initial t))).trans ?_
  rw [expectedValue_bind,visible,expectedValue_bind]
  apply expectedValue_mono; intro g
  rw [←ShrincsSecurityBlindMarginal.billed_value,expectedValue_map]
  apply expectedValue_mono_of_support
  intro z hz
  rw [←fee_sum]
  apply mul_le_mul' _ le_rfl
  exact_mod_cast ShrincsSecurityBlindPublicBudget.counted hi g key a Q t z hz

noncomputable def law (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (t : List Row) : ProbComp Output :=
  ($ᵗ SecretKey) >>= fun key => ($ᵗ Half) >>= fun hi => visible hi key a Q t

private theorem visible_length (hi : Half) (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat)
    (hp : 0 < Q) (t : List Row) (z : Output) (hz : z ∈ support (visible hi key a Q t)) : z.2.probes.length < Q := by
  rw [visible,mem_support_bind_iff] at hz
  obtain ⟨g,_,h⟩ := hz
  rw [←ShrincsSecurityBlindMarginal.meter_value g _ 0,support_map] at h
  obtain ⟨v,hv,rfl⟩ := h
  apply ShrincsSecurityBlindPublicBudget.reserved hi key a Q hp t
  exact ShrincsSecurityExposureBudget.projected g _ 0 v hv

attribute [local irreducible] visible

theorem combined (a : Adversary ShrincsPrivateGame.sizes) (n Q : Nat) (hn : n ≤ 2^40) (hp : 0<Q) (hm : Q ≤ 2^127) :
    expectedValue (ShrincsSecurityLifetimeTape.sample n) (fun t => expectedValue (law a Q t)
      (fun z => (z.2.probes.map (ShrincsSecurityAdaptiveRates.rate (ShrincsSecurityProgrammedCoverage.history t))).sum)) ≤
      (Q:ENNReal)*((2:ENNReal)^127)⁻¹ := by
  apply ShrincsSecurityCombinedRates.tape n Q hn hp hm (law a Q) (fun z => z.2.probes)
  intro t z hz
  rw [law,mem_support_bind_iff] at hz
  obtain ⟨key,_,hz⟩ := hz
  change z ∈ support (($ᵗ Half) >>= fun hi => visible hi key a Q t) at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨hi,_,hz⟩ := hz
  exact visible_length hi key a Q hp t z hz

end ShrincsGolfCandidate.ShrincsSecurityBlindRisk
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindRisk.binding
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindRisk.combined
