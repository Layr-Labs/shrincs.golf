import ShrincsGolfCandidate.ShrincsSecurityBlindStep
/-! End-to-end fixed residual event inequality from the actual marked
candidate under the SHA2 circuit overlay to the common blind program. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindTransfer
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityDisclosureReceipt (Answer receipt)
open ShrincsSecurityBlindFixed (baseHash warm project)
open ShrincsSecurityBlindCoupling (BlindState honest full agrees bad)
open ShrincsSecurityExposureRelax (cheap)
open ShrincsSecurityLifetimeTape (Row)
open ShrincsSecurityBlindExposure (State initial charge)
open ShrincsSecurityExposure (Exposed ExposedProgram)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 850000
set_option linter.constructorNameAsVariable false

def Event (z : (Option Bool × State) × ShrincsSecurityBlindHandler.Ghost) : Prop :=
  z.1.1=some true ∨ z.1.2.keyHit=true ∨ z.1.2.shadow.flagged=true ∨ z.2.2=true

private theorem cut {α : Type} (f : Answer) (key : SecretKey) (p : ExposedProgram α) (s : ShrincsSecurityFixedShadow.State) (Q : Nat) :
    (simulateQ (honest f key) (ShrincsQueryCutoff.cut charge p Q)).run s =
      (fun x => (x.1.map Prod.fst,x.2)) <$> ShrincsSecurityMeteredExposure.exposed (ShrincsSecurityFixedShadow.monitored f key) (cheap (receipt f)) p Q s := by
  induction p using OracleComp.inductionOn generalizing s Q with
  | pure a => simp [ShrincsSecurityMeteredExposure.exposed]
  | query_bind q k ih =>
    rw [ShrincsQueryCutoff.cut_query]
    cases q with
    | inl w =>
      change (simulateQ (honest f key) (if ShrincsSecurityDigestBudget.charge w≤Q then _ else _)).run s = _ <$> (if ShrincsSecurityDigestBudget.charge w≤Q then _ else _)
      by_cases h : ShrincsSecurityDigestBudget.charge w≤Q
      · rw [if_pos h,if_pos h,run_simulateQ_query_bind,map_bind]; apply bind_congr; intro v; exact ih v.1 _ _
      · simp [h]
    | inr d =>
      change (simulateQ (honest f key) (if ShrincsSecurityExposureRelax.chargeDisclosure d≤Q then _ else _)).run s = _ <$> (if ShrincsSecurityExposureRelax.chargeDisclosure d≤Q then _ else _)
      by_cases h : ShrincsSecurityExposureRelax.chargeDisclosure d≤Q
      · rw [if_pos h,if_pos h,run_simulateQ_query_bind]; change (pure ((receipt f d).1,s) >>= _) = _; rw [pure_bind]; exact ih _ _ _
      · simp [h]

theorem candidate (g hi : Half) (f : Answer) (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (t : List Row) :
    Pr[ShrincsSecurityFixedShadow.Win | simulateQ (ShrincsSecurityOracleExt.fixed (warm g hi f))
      (ShrincsSecurityReifiedTape.compile (ShrincsSecurityMarkedTransfer.observe key (ShrincsQueryCutoff.cut ShrincsSecurityDigestBudget.charge (ShrincsSecurityDigestGame.game a) Q) false) ⟨∅,t,false⟩)] ≤
    Pr[Event | (simulateQ (ShrincsSecurityBlindHandler.fixed g (baseHash f)) (ShrincsSecurityBlindExposure.run hi key (ShrincsSecurityExposure.game a) Q (initial t))).run (fun _ => none,false)] := by
  apply (ShrincsSecurityFixedShadow.exposed (warm g hi f) key (project (initial t)) a Q).trans
  let p := ShrincsQueryCutoff.cut charge (ShrincsSecurityExposure.game a) Q
  let st := initial t
  let bz : BlindState := (st,st.engine.seen,false)
  let e := fun x : Option Bool × ShrincsSecurityFixedShadow.State => x.1=some true ∨ ShrincsSecurityFixedShadow.flagged x.2
  let eb := fun x : Option Bool × BlindState => Event ((x.1,x.2.1),x.2.2)
  have hl := ShrincsSecurityCoupledKernel.program (honest (warm g hi f) key) (full g hi f key) ShrincsSecurityExposureInterface.accessible
    (agrees g f) bad p (ShrincsSecurityExposureInterface.cut _ _ _ (ShrincsSecurityExposureInterface.candidate a))
    (project st) bz ⟨rfl,rfl,ShrincsSecurityBlindHandler.initial_valid g (baseHash f)⟩
    (ShrincsSecurityBlindCoupling.sticky g hi f key) (ShrincsSecurityBlindStep.one g hi f key)
  have h := ShrincsSecurityCoupledKernel.event (agrees g f) bad hl e eb (fun x hx => Or.inr (Or.inr (Or.inr hx))) (by
    rintro v old ⟨s,gs⟩ ⟨rfl,valid⟩ hit
    exact hit.elim Or.inl (fun z => z.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))))
  rw [ShrincsSecurityBlindCoupling.flatten,probEvent_map] at h
  change _ ≤ Pr[Event | (simulateQ (ShrincsSecurityBlindHandler.fixed g (baseHash f)) ((simulateQ (ShrincsSecurityBlindExposure.handle hi key) p).run st)).run bz.2]
  apply le_trans (le_of_eq ?_) h
  dsimp only [p] ; rw [cut,probEvent_map]; apply probEvent_ext
  rintro ⟨o,s⟩ _; cases o with
  | none => simp [e,ShrincsSecurityExposureRelax.Event]
  | some val => rcases val with ⟨x,n⟩; simp [e,ShrincsSecurityExposureRelax.Event]

end ShrincsGolfCandidate.ShrincsSecurityBlindTransfer
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindTransfer.candidate
