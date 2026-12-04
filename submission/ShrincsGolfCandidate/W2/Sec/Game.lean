import ShrincsGolf.Statements

/-!
# Machine-to-Spec Security Game Transfer

Transfers the trusted counted strong-EUF-CMA experiment `Submission.securityExperiment`
directly to a pure scheme-level specification `SpecScheme` via trace equality on outputs:
`RunResult.output <$> submission.run p inp = spec.runOutput p inp`.
-/

namespace ShrincsGolfCandidate.W2.Sec.Game
set_option backward.isDefEq.respectTransparency false

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

/-- Pure scheme-level `OracleComp` traces matching the three programs of a `Submission`. -/
structure SpecScheme (sizes : Sizes) where
  keygen : SecretKey → OracleComp HashSpec (Option PublicKey)
  sign : SecretKey → Message → OracleComp HashSpec (Option (Bytes sizes.signature))
  verify : Message → PublicKey → Bytes sizes.signature → OracleComp HashSpec (Option Unit)

namespace SpecScheme
variable {sizes : Sizes} (spec : SpecScheme sizes)

def signingOracle (secretKey : SecretKey) :
    QueryImpl (SigningSpec sizes)
      (WriterT (SigningLog sizes) (OracleComp World)) :=
  QueryImpl.withLogging fun request =>
    liftM (spec.sign secretKey request)

def interact (secretKey : SecretKey) (adversary : Adversary sizes) (pk : PublicKey) :
    OracleComp World (Option (Forgery sizes) × SigningLog sizes) :=
  (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) +
    spec.signingOracle secretKey) (adversary pk)).run

def checkForgery (pk : PublicKey) (log : SigningLog sizes) (forgery : Forgery sizes) :
    OracleComp HashSpec Bool := do
  let out ← spec.verify forgery.message pk forgery.signature
  return out.isSome && decide (¬ log.Contains forgery.message forgery.signature)

def game (adversary : Adversary sizes) : OracleComp World Bool := do
  let secretKey ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  let pkOpt ← liftM (spec.keygen secretKey)
  let some pk := pkOpt | return false
  let (final, log) ← spec.interact secretKey adversary pk
  let some forgery := final | return false
  let forged ← liftM (spec.checkForgery pk log forgery)
  return decide log.WithinLifetime && forged

def securityExperiment (adversary : Adversary sizes) : ProbComp (Bool × Nat) :=
  (simulateQ countedOracle (spec.game adversary)).run.run' ∅

def Security : Prop :=
  ∀ (adversary : Adversary sizes) (Q : Nat), 1 ≤ Q →
    Pr[fun (won, calls) => won = true ∧ calls ≤ Q | spec.securityExperiment adversary]
      ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS

end SpecScheme

/-- Trace-equality interface provided by Owner A / Owner C refinement proofs. -/
structure Matches (submission : Submission) (spec : SpecScheme submission.sizes) : Prop where
  keygen : ∀ sk, RunResult.output <$> submission.run .keygen sk = spec.keygen sk
  sign : ∀ sk m, RunResult.output <$> submission.run .sign (sk, m) = spec.sign sk m
  verify : ∀ m pk sig, RunResult.output <$> submission.run .verify (m, pk, sig) = spec.verify m pk sig

private theorem liftM_map_pure {α β : Type}
    (p : OracleComp HashSpec α) (f : α → β) :
    (do let x ← (liftM p : OracleComp World α); pure (f x)) =
    (liftM (f <$> p) : OracleComp World β) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
      simp only [map_bind, liftM_bind, bind_assoc]
      congr 1; funext y
      exact ih y

private theorem liftM_map_bind {α β γ : Type}
    (p : OracleComp HashSpec α) (f : α → β) (k : β → OracleComp World γ) :
    ((liftM p : OracleComp World α) >>= fun x => k (f x)) =
    ((liftM (f <$> p) : OracleComp World β) >>= k) := by
  rw [← liftM_map_pure p f, bind_assoc]
  simp only [pure_bind]

theorem signingOracle_eq {submission : Submission} {spec : SpecScheme submission.sizes}
    (h : Matches submission spec) (secretKey : SecretKey) :
    submission.signingOracle secretKey = spec.signingOracle secretKey := by
  unfold Submission.signingOracle SpecScheme.signingOracle
  congr 1
  funext request
  exact (liftM_map_pure (submission.run .sign (secretKey, request)) RunResult.output).trans
    (congrArg (liftM (m := OracleComp HashSpec) (n := OracleComp World)) (h.sign secretKey request))

theorem interact_eq {submission : Submission} {spec : SpecScheme submission.sizes}
    (h : Matches submission spec) (secretKey : SecretKey)
    (adversary : Adversary submission.sizes) (pk : PublicKey) :
    submission.interact secretKey adversary pk = spec.interact secretKey adversary pk := by
  unfold Submission.interact SpecScheme.interact
  rw [signingOracle_eq h]

theorem checkForgery_eq {submission : Submission} {spec : SpecScheme submission.sizes}
    (h : Matches submission spec) (pk : PublicKey)
    (log : SigningLog submission.sizes) (forgery : Forgery submission.sizes) :
    submission.checkForgery pk log forgery = spec.checkForgery pk log forgery := by
  unfold Submission.checkForgery SpecScheme.checkForgery
  let f : Option Unit → OracleComp HashSpec Bool :=
    fun out => pure (out.isSome && decide (¬ log.Contains forgery.message forgery.signature))
  have h1 : (submission.run .verify (forgery.message, pk, forgery.signature) >>= fun r => f r.output) =
      ((RunResult.output <$> submission.run .verify (forgery.message, pk, forgery.signature)) >>= f) :=
    (bind_map_left RunResult.output (submission.run .verify (forgery.message, pk, forgery.signature)) f).symm
  exact h1.trans (congrArg (· >>= f) (h.verify forgery.message pk forgery.signature))

private def gameCont {sizes : Sizes}
    (interactFn : PublicKey → OracleComp World (Option (Forgery sizes) × SigningLog sizes))
    (checkFn : PublicKey → SigningLog sizes → Forgery sizes → OracleComp HashSpec Bool)
    (pkOpt : Option PublicKey) : OracleComp World Bool :=
  match pkOpt with
  | none => pure false
  | some pk => do
      let (final, log) ← interactFn pk
      match final with
      | none => pure false
      | some forgery => do
          let forged ← liftM (checkFn pk log forgery)
          pure (decide log.WithinLifetime && forged)

theorem game_eq {submission : Submission} {spec : SpecScheme submission.sizes}
    (h : Matches submission spec) (adversary : Adversary submission.sizes) :
    submission.game adversary = spec.game adversary := by
  unfold Submission.game SpecScheme.game
  congr 1; funext secretKey
  trans ((liftM (submission.run .keygen secretKey) : OracleComp World _) >>= fun r =>
      gameCont (submission.interact secretKey adversary) submission.checkForgery r.output)
  · congr 1; funext r
    cases r.output with
    | none => rfl
    | some pk =>
        dsimp only [gameCont]
        congr 1; funext ⟨final, log⟩
        cases final <;> rfl
  · trans ((liftM (spec.keygen secretKey) : OracleComp World _) >>=
        gameCont (spec.interact secretKey adversary) spec.checkForgery)
    · refine (liftM_map_bind (submission.run .keygen secretKey) RunResult.output
        (gameCont (submission.interact secretKey adversary) submission.checkForgery)).trans ?_
      have hcont : gameCont (submission.interact secretKey adversary) submission.checkForgery =
          gameCont (spec.interact secretKey adversary) spec.checkForgery := by
        funext pkOpt
        cases pkOpt with
        | none => rfl
        | some pk =>
            simp only [gameCont, interact_eq h]
            congr 1; funext ⟨final, log⟩
            cases final with
            | none => rfl
            | some forgery => simp only [checkForgery_eq h]
      rw [h.keygen secretKey, hcont]
    · congr 1; funext pkOpt
      cases pkOpt with
      | none => rfl
      | some pk =>
          dsimp only [gameCont]
          congr 1; funext ⟨final, log⟩
          cases final <;> rfl

theorem securityExperiment_eq {submission : Submission} {spec : SpecScheme submission.sizes}
    (h : Matches submission spec) (adversary : Adversary submission.sizes) :
    submission.securityExperiment adversary = spec.securityExperiment adversary := by
  unfold Submission.securityExperiment SpecScheme.securityExperiment
  rw [game_eq h]

/-- **Main transfer theorem**: security of `SpecScheme` transfers directly to `Submission.Security`. -/
theorem security_of_spec {submission : Submission} {spec : SpecScheme submission.sizes}
    (h : Matches submission spec) (hsec : spec.Security) :
    submission.Security := by
  intro adversary Q hQ
  rw [securityExperiment_eq h]
  exact hsec adversary Q hQ

end ShrincsGolfCandidate.W2.Sec.Game

#print axioms ShrincsGolfCandidate.W2.Sec.Game.security_of_spec
