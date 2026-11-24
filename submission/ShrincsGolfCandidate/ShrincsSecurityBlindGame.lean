import ShrincsGolfCandidate.ShrincsSecurityBlindRisk
import ShrincsGolfCandidate.ShrincsSecurityBlindMemo
import ShrincsGolfCandidate.ShrincsSecurityBlindTransfer
import ShrincsGolfCandidate.ShrincsSecurityFixedEvent
/-! Transfer the measured winning event to the joint selective-disclosure distribution, including the programmed signing tape and all three error flags. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindGame
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityLifetimeTape (Row sample)
open ShrincsSecurityShadowRead (Shared)
open ShrincsSecurityFixedShadow (Win)
open ShrincsSecurityBlindTransfer (Event)
open ShrincsSecurityBlindRisk (monitored)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false

noncomputable abbrev observation (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) :=
  ShrincsSecurityMarkedTransfer.observe key (ShrincsQueryCutoff.cut ShrincsSecurityDigestBudget.charge (ShrincsSecurityDigestGame.game a) Q) false

private theorem halves {α : Type} (p : ShrincsSecurityDigestGame.Program α) (t : List Row) :
    𝒮[(fun x => (x.1,x.2.2)) <$> ShrincsSecurityTapeMonitor.run p ∅ t false] =
    𝒮[($ᵗ Half) >>= fun hi => ($ᵗ Half) >>= fun g =>
      (simulateQ Shared (ShrincsSecurityReifiedTape.compile p ⟨∅,t,false⟩)).run' (ShrincsSecurityPreplantHalves.cache g hi)] := by
  exact (ShrincsSecurityReifiedTape.planted p t false).trans
    ((ShrincsSecurityCircuitPreplant.presample _).symm.trans (ShrincsSecurityPreplantHalves.real _))

private theorem planted (hi g : Half) (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (t : List Row) :
    Pr[Win | (simulateQ Shared (ShrincsSecurityReifiedTape.compile (observation key a Q) ⟨∅,t,false⟩)).run'
      (ShrincsSecurityPreplantHalves.cache g hi)] ≤
    Pr[Event | (simulateQ (ShrincsSecurityBlindRates.monitor g)
      (ShrincsSecurityBlindExposure.run hi key (ShrincsSecurityExposure.game a) Q (ShrincsSecurityBlindExposure.initial t))).run (fun _ => none,false)] := by
  let p := ShrincsSecurityBlindExposure.run hi key (ShrincsSecurityExposure.game a) Q (ShrincsSecurityBlindExposure.initial t)
  change _ ≤ Pr[Event | (simulateQ (ShrincsSecurityBlindRates.monitor g) p).run (fun _ => none,false)]
  rw [←ShrincsSecurityBlindMemo.empty g p _ (ShrincsSecurityBlindExposure.fresh hi key _ Q t)]
  apply ShrincsSecurityFixedEvent.seeded
  intro f
  rw [ShrincsSecurityBlindMemo.fixed]
  exact ShrincsSecurityBlindTransfer.candidate g hi f key a Q t

private theorem per_key (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (t : List Row) :
    Pr[fun r => (r.1.1=some true ∨ r.1.2=true) ∨ r.2.2=true | ShrincsSecurityTapeMonitor.run (observation key a Q) ∅ t false] ≤
      Pr[Event | (($ᵗ Half) >>= fun hi => monitored hi key a Q t)] := by
  have eq : Pr[fun r => (r.1.1=some true ∨ r.1.2=true) ∨ r.2.2=true | ShrincsSecurityTapeMonitor.run (observation key a Q) ∅ t false] =
    Pr[Win | (fun x => (x.1,x.2.2)) <$> ShrincsSecurityTapeMonitor.run (observation key a Q) ∅ t false] := by rw [probEvent_map]; rfl
  rw [eq,probEvent_def,halves,←probEvent_def,probEvent_bind_eq_expectedValue,probEvent_bind_eq_expectedValue]
  apply expectedValue_mono; intro hi
  rw [monitored,probEvent_bind_eq_expectedValue,probEvent_bind_eq_expectedValue]
  apply expectedValue_mono; intro g
  exact planted hi g key a Q t

noncomputable def law (a : Adversary ShrincsPrivateGame.sizes) (Q n : Nat) :=
  sample n >>= fun t => ($ᵗ SecretKey) >>= fun key => ($ᵗ Half) >>= fun hi => monitored hi key a Q t

theorem candidate (a : Adversary ShrincsPrivateGame.sizes) (Q n : Nat) :
    Pr[fun r => r.1=true ∧ r.2≤Q | ShrincsSecurityGame.experiment ShrincsSecurityGame.candidate a] ≤ Pr[Event | law a Q n] := by
  refine (ShrincsSecurityTapeMonitor.candidate a Q n).trans ?_
  rw [law,probEvent_bind_eq_expectedValue,probEvent_bind_eq_expectedValue]
  apply expectedValue_mono; intro t
  rw [probEvent_bind_eq_expectedValue,probEvent_bind_eq_expectedValue]
  apply expectedValue_mono; intro key
  exact per_key key a Q t

end ShrincsGolfCandidate.ShrincsSecurityBlindGame
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindGame.candidate
