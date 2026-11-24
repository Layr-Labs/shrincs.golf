import ShrincsGolfCandidate.ShrincsSecurityCostComparison

/-! Per-entry output equality and fixed-answer query-count domination transfer through the contract’s adaptive signing game. -/
namespace ShrincsGolfCandidate.ShrincsSecurityGameCostTransfer
open ShrincsGolf OracleSpec OracleComp
open ShrincsSecurityCostComparison (Dominates pure_dom bind_dom refl_dom map_dom raw_dom)
open ShrincsSecurityGame (Programs signingOracle interact checkForgery game)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {sizes : Sizes} (h : Hash) (machine ideal : Programs sizes)

def Entries : Prop := ∀ p (input : Input sizes p),
  Dominates h (liftM (machine p input)) (liftM (ideal p input))

private abbrev handlers (programs : Programs sizes) (key : SecretKey) :=
  QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) + signingOracle programs key

theorem handler (entry : Entries h machine ideal) (key : SecretKey) (q : (World + SigningSpec sizes).Domain) :
    Dominates h ((handlers machine key q).run) ((handlers ideal key q).run) := by
  cases q with
  | inl q => exact refl_dom h _
  | inr m =>
    change Dominates h ((signingOracle machine key m).run) ((signingOracle ideal key m).run)
    rw [ShrincsSecurityGame.signingOracle_run, ShrincsSecurityGame.signingOracle_run]
    exact bind_dom h (entry .sign (key,m)) (fun v => pure_dom h _)

theorem interaction {α : Type} (entry : Entries h machine ideal) (key : SecretKey) (a : OracleComp (World + SigningSpec sizes) α) :
    Dominates h ((simulateQ (handlers machine key) a).run) ((simulateQ (handlers ideal key) a).run) := by
  induction a using OracleComp.inductionOn with
  | pure x => simp only [simulateQ_pure]; exact pure_dom h _
  | query_bind q k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind]
    exact bind_dom h (handler h machine ideal entry key q) (fun v => map_dom h _ (ih v.1))

theorem verify (entry : Entries h machine ideal) (pk : PublicKey) (log : SigningLog sizes) (forgery : Forgery sizes) :
    Dominates h (liftM (checkForgery machine pk log forgery)) (liftM (checkForgery ideal pk log forgery)) := by
  rcases forgery with ⟨msg,sig⟩
  simp only [checkForgery,liftM_bind,liftM_pure]
  exact bind_dom h (entry .verify (msg,pk,sig)) (fun x => pure_dom h _)

theorem game_dom (entry : Entries h machine ideal) (adversary : Adversary sizes) :
    Dominates h (game machine adversary) (game ideal adversary) := by
  unfold game
  apply bind_dom h (refl_dom h _)
  intro key
  apply bind_dom h (entry .keygen key)
  rintro (_ | pk)
  · exact pure_dom h false
  · apply bind_dom h (interaction h machine ideal entry key (adversary pk))
    rintro ⟨(_ | f), log⟩
    · exact pure_dom h false
    · exact bind_dom h (verify h machine ideal entry pk log f) (fun x => pure_dom h _)

/-- The only cost premise concerns a single honest entry point, under its actual input and fixed hash. -/
theorem candidate_security (secure : ShrincsSecurityGame.Secure ShrincsSecurityGame.candidate)
    (outputs : ShrincsCertification.OutputRefines)
    (costs : ∀ h p (input : Input ShrincsMachine.submission.sizes p),
      ShrincsSecurityFixedCosts.calls h (ShrincsSecurityGame.candidate p input) ≤
        ShrincsSecurityFixedCosts.calls h (ShrincsSecurityGame.machinePrograms ShrincsMachine.submission p input)) :
    ShrincsMachine.submission.Security := by
  apply ShrincsSecurityFixedCount.candidate_security secure
  intro adversary Q hQ h
  rw [←ShrincsSecurityGame.machine_game]
  apply ShrincsSecurityCostComparison.budget h _ _ _ (fun r => r=true) Q
  apply game_dom
  intro p input
  apply raw_dom
  · rw [ShrincsSecurityGame.machinePrograms,evalWithAnswerFn_map]
    exact outputs h p input
  · exact costs h p input

end ShrincsGolfCandidate.ShrincsSecurityGameCostTransfer
#print axioms ShrincsGolfCandidate.ShrincsSecurityGameCostTransfer.candidate_security
