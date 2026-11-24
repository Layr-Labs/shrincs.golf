import ShrincsGolfCandidate.ShrincsSecurityBlindAllocation
import ShrincsGolfCandidate.ShrincsSecurityBlindCoverageRisk
import ShrincsGolfCandidate.ShrincsSecurityBlindGame
/-! A successful unflagged verification on fixed residual hashes suffices to charge the entire randomized winning event. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindEvents
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsSecurityBlindRisk (Output monitored visible law)
open ShrincsSecurityBlindAllocation (Adv probability fee)
open ShrincsSecurityLifetimeTape (Row sample)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityBlindHandler (Ghost)
open ShrincsSecurityBlindTransfer (Event)
open ShrincsSecurityBlindExposure (State initial run)
open ShrincsSecurityProgrammedCoverage (history)
open ShrincsSecurityDomainRates (bindingRate)
open ShrincsSecurityExposure (game)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option linter.constructorNameAsVariable false

def keyHit (z : Output) := z.2.keyHit = true
def advance (z : Output) := z.2.shadow.flagged = true
def coverage (t : List Row) (z : Output) := ShrincsSecurityBlindCoverage.event (history t) z.2
noncomputable def binding (z : Output) : ENNReal := (z.2.probes.map bindingRate).sum
def bad (t : List Row) (z : Output × Ghost) := ((keyHit z.1 ∨ advance z.1) ∨ coverage t z.1) ∨ z.2.2 = true

def Terminal (a : Adv) (Q : Nat) (t : List Row) := ∀ (g hi : Half) (f : ShrincsSecurityHonestSplit.Answer)
    (key : SecretKey) (s : State) (gh : Ghost),
    ((some true,s),gh) ∈ support ((simulateQ (ShrincsSecurityBlindHandler.fixed g (ShrincsSecurityBlindFixed.baseHash f))
      (run hi key (game a) Q (initial t))).run (fun _ => none,false)) → gh.2=false → coverage t (some true,s)

private theorem classify (a : Adv) (Q : Nat) (t : List Row) (terminal : Terminal a Q t) (hi : Half) (key : SecretKey) :
    Pr[Event | monitored hi key a Q t] ≤ Pr[bad t | monitored hi key a Q t] := by
  rw [monitored,probEvent_bind_eq_expectedValue,probEvent_bind_eq_expectedValue]
  apply expectedValue_mono; intro g
  let p := run hi key (game a) Q (initial t)
  let s : Ghost := (fun _ => none,false)
  change Pr[Event | (simulateQ (ShrincsSecurityBlindRates.monitor g) p).run s] ≤
    Pr[bad t | (simulateQ (ShrincsSecurityBlindRates.monitor g) p).run s]
  rw [←ShrincsSecurityBlindMemo.empty g p s (ShrincsSecurityBlindExposure.fresh hi key _ Q t)]
  apply ShrincsSecurityFixedEvent.shared; intro f
  rw [ShrincsSecurityBlindMemo.fixed]
  apply probEvent_mono
  rintro ⟨⟨x,st⟩,gh⟩ hx (ok|hk|ha|hb)
  · change x = some true at ok
    subst x
    cases h : gh.2 with
    | false => exact Or.inl (Or.inr (terminal g hi f key st gh hx h))
    | true => exact Or.inr h
  · exact Or.inl (Or.inl (Or.inl hk))
  · exact Or.inl (Or.inl (Or.inr ha))
  · exact Or.inr hb

private theorem erased (a : Adv) (Q : Nat) (t : List Row) (hi : Half) (key : SecretKey) (e : Output → Prop) :
    Pr[fun z => e z.1 | monitored hi key a Q t] = Pr[e | visible hi key a Q t] := by
  rw [←ShrincsSecurityBlindRisk.marginal,probEvent_map]; rfl

private theorem union_bound (a : Adv) (Q : Nat) (t : List Row) (terminal : Terminal a Q t) (hi : Half) (key : SecretKey) :
    let v := visible hi key a Q t
    Pr[Event | monitored hi key a Q t] ≤ Pr[keyHit | v] + Pr[advance | v] + Pr[coverage t | v] + expectedValue v binding := by
  let m := monitored hi key a Q t
  let K := fun z : Output × Ghost => keyHit z.1
  let A := fun z : Output × Ghost => advance z.1
  let C := fun z : Output × Ghost => coverage t z.1
  let B := fun z : Output × Ghost => z.2.2 = true
  have hka := probEvent_or_le m K A
  have hc := probEvent_or_le m (fun z => K z ∨ A z) C
  have hb := probEvent_or_le m (fun z => (K z ∨ A z) ∨ C z) B
  apply (classify a Q t terminal hi key).trans (hb.trans _)
  apply add_le_add _ (ShrincsSecurityBlindRisk.binding hi key a Q t)
  apply hc.trans; apply add_le_add _ (erased a Q t hi key (coverage t)).le
  exact hka.trans (add_le_add (erased a Q t hi key keyHit).le (erased a Q t hi key advance).le)

attribute [local irreducible] monitored visible

private theorem per_tape (a : Adv) (Q : Nat) (t : List Row) (terminal : Terminal a Q t) :
    Pr[Event | ($ᵗ SecretKey) >>= fun key => ($ᵗ Half) >>= fun hi => monitored hi key a Q t] ≤
      Pr[keyHit | law a Q t] + Pr[advance | law a Q t] + Pr[coverage t | law a Q t] + expectedValue (law a Q t) binding := by
  simp only [law,probEvent_bind_eq_expectedValue,expectedValue_bind]
  simp only [←expectedValue_add]
  apply expectedValue_mono; intro key
  apply expectedValue_mono; intro hi
  exact union_bound a Q t terminal hi key

theorem winning (a : Adv) (Q n : Nat) (terminal : ∀ t : List Row, t.length = n → Terminal a Q t) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | ShrincsSecurityGame.experiment ShrincsSecurityGame.candidate a] ≤
      probability a Q n (fun _ => keyHit) + probability a Q n (fun _ => advance) +
      probability a Q n coverage + fee a Q n (fun _ => bindingRate) := by
  apply (ShrincsSecurityBlindGame.candidate a Q n).trans
  rw [ShrincsSecurityBlindGame.law,probEvent_bind_eq_expectedValue]
  simp only [probability,fee,←expectedValue_add]
  apply expectedValue_mono_of_support; intro t ht
  exact per_tape a Q t (terminal t (ShrincsSecurityBlindAllocation.tape_length ht))

theorem covered (a : Adv) (Q n : Nat) :
    probability a Q n coverage ≤ fee a Q n (fun t => ShrincsSecurityCoverageTrace.perQuery (history t)) := by
  apply expectedValue_mono; intro t
  exact ShrincsSecurityBlindCoverageRisk.law_bound a Q t

end ShrincsGolfCandidate.ShrincsSecurityBlindEvents
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindEvents.winning
