import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
import ShrincsGolfCandidate.Bgs4.PublicScheme

/-!
# Security of the transmitted format (`2,895 B`)

`IdealSecure idealProgram` (the internal `2,899 B` wire) implies `IdealSecure publicProgram` (the
transmitted `2,895 B` format), by a reduction that is exact for every fixed oracle:

1. `normProgram` is `idealProgram` whose signer returns `widen (compact s)` instead of `s`. Every signature
   the ideal signer returns is normalized (`PublicScheme.sign_normalized`, from `honest_correct` and the verifier's zero-bits check), so
   under every fixed hash both signers return the same value with the same hash calls; `IdealSecure`
   transfers along `Entries` (`normSecure`).
2. An adversary against the transmitted format is run inside an adversary against `normProgram`
   (`liftAdversary`): hash and coin queries are forwarded, each signing reply is compacted, the final
   forgery is widened. The two games are then the same program (`game_lift`): logs correspond entry by
   entry through `widen`, which is injective, so "not a logged signature" means the same on both sides.
-/

namespace ShrincsGolfCandidate.Bgs4.PublicSecure

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.PublicWire
open ShrincsGolfCandidate.Bgs4.PublicScheme
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable

set_option maxRecDepth 65536

/-! ### 1. The internal programs with a normalizing signer -/

/-- `idealProgram` whose signer passes its output through the transmitted format. -/
def normProgram : (p : Program) → Input bgs4Sizes p → OracleComp HashSpec (Option (Output bgs4Sizes p))
  | .keygen, sk => keygenIdeal sk
  | .sign, input => (Option.map fun s => widen (compact s)) <$> signIdeal input
  | .verify, input => verifyIdeal input

theorem normProgram_sign (input : SecretKey × Message) :
    normProgram .sign input = (Option.map fun s => widen (compact s)) <$> signIdeal input := rfl

theorem eval_norm_sign (h : Hash) (input : SecretKey × Message) :
    evalWithAnswerFn h (normProgram .sign input) = evalWithAnswerFn h (idealProgram .sign input) := by
  show evalWithAnswerFn h ((Option.map fun s => widen (compact s)) <$> signIdeal input) =
    evalWithAnswerFn h (signIdeal input)
  rw [evalWithAnswerFn_map]
  cases hs : evalWithAnswerFn h (signIdeal input) with
  | none => rfl
  | some sig => exact congrArg some (widen_compact sig (sign_normalized h input sig hs))

theorem norm_entries (h : Hash) : Entries h normProgram idealProgram := by
  intro p input
  cases p with
  | keygen => exact refl_dom h _
  | verify => exact refl_dom h _
  | sign =>
    refine raw_dom h _ _ (eval_norm_sign h input) ?_
    show calls h (signIdeal input) ≤
      calls h ((Option.map fun s => widen (compact s)) <$> signIdeal input)
    rw [calls_map]

/-- `IdealSecure` transfers along per-oracle domination of the entry points. -/
theorem idealSecure_of_entries {sizes : Sizes} {P Q : Programs sizes} (hsec : IdealSecure Q)
    (hent : ∀ h, Entries h P Q) : IdealSecure P := by
  intro adv Qn hQ
  refine (counted_event_le (game P adv) (game Q adv)
    (fun r => r.1 = true ∧ r.2 ≤ Qn) (fun r => r.1 = true ∧ r.2 ≤ Qn) ?_).trans (hsec adv Qn hQ)
  intro h
  exact budget_dom h (game P adv) (game Q adv) (game_dom h P Q (hent h) adv) (fun r => r = true) Qn

theorem normSecure (hsec : IdealSecure (sizes := bgs4Sizes) idealProgram) :
    IdealSecure (sizes := bgs4Sizes) normProgram :=
  idealSecure_of_entries hsec norm_entries

/-! ### 3. Lifting an adversary on the transmitted format -/

private abbrev Calls (sz : Sizes) := World + SigningSpec sz

/-- Run a computation on the transmitted format against the internal oracles: world queries are forwarded,
    each signing reply is compacted. -/
def liftComp {α β : Type} (finish : α → β) (p : OracleComp (Calls pubSizes) α) :
    OracleComp (Calls bgs4Sizes) β :=
  OracleComp.construct (fun x => pure (finish x)) (fun q _ next =>
    match q with
    | .inl w => (liftM ((Calls bgs4Sizes).query (.inl w)) : OracleComp (Calls bgs4Sizes) _) >>= next
    | .inr m => (liftM ((Calls bgs4Sizes).query (.inr m)) : OracleComp (Calls bgs4Sizes) _) >>=
        fun raw => next (raw.map compact)) p

def liftForgery (f : Forgery pubSizes) : Forgery bgs4Sizes := ⟨f.message, widen f.signature⟩

/-- The internal-format adversary that runs a transmitted-format adversary. -/
def liftAdversary (adv : Adversary pubSizes) : Adversary bgs4Sizes :=
  fun pk => liftComp (Option.map liftForgery) (adv pk)

def liftRecord (r : (m : Message) × (SigningSpec pubSizes).Range m) :
    (m : Message) × (SigningSpec bgs4Sizes).Range m := ⟨r.1, r.2.map widen⟩

private abbrev handlers {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey) :=
  QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) + signingOracle programs sk

theorem liftComp_pure {α β : Type} (finish : α → β) (x : α) :
    liftComp finish (pure x : OracleComp (Calls pubSizes) α) = pure (finish x) := rfl

theorem liftComp_inl {α β : Type} (finish : α → β) (w : World.Domain)
    (k : World.Range w → OracleComp (Calls pubSizes) α) :
    liftComp finish ((liftM ((Calls pubSizes).query (.inl w)) : OracleComp (Calls pubSizes) _) >>= k) =
      (liftM ((Calls bgs4Sizes).query (.inl w)) : OracleComp (Calls bgs4Sizes) _) >>=
        fun a => liftComp finish (k a) := by
  simp only [liftComp, construct_query_bind]
  rfl

theorem liftComp_inr {α β : Type} (finish : α → β) (m : Message)
    (k : Option (Bytes pubSizes.signature) → OracleComp (Calls pubSizes) α) :
    liftComp finish ((liftM ((Calls pubSizes).query (.inr m)) : OracleComp (Calls pubSizes) _) >>= k) =
      (liftM ((Calls bgs4Sizes).query (.inr m)) : OracleComp (Calls bgs4Sizes) _) >>=
        fun raw => liftComp finish (k (raw.map compact)) := by
  simp only [liftComp, construct_query_bind]

/-- One simulated query: run its handler, then the continuation, and append the logs. -/
theorem run_query_bind {sizes : Sizes} {α : Type} (programs : Programs sizes) (sk : SecretKey)
    (q : (Calls sizes).Domain) (k : (Calls sizes).Range q → OracleComp (Calls sizes) α) :
    (simulateQ (handlers programs sk)
        ((liftM ((Calls sizes).query q) : OracleComp (Calls sizes) _) >>= k)).run =
      (handlers programs sk q).run >>= fun x =>
        (fun y => (y.1, x.2 ++ y.2)) <$> (simulateQ (handlers programs sk) (k x.1)).run := by
  simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]

/-- A world query on either side: the same `World` query and an empty log. -/
theorem world_run {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey) (w : World.Domain) :
    (handlers programs sk (.inl w)).run =
      (fun a => (a, ([] : SigningLog sizes))) <$>
        (liftM (World.query w) : OracleComp World (World.Range w)) := rfl

theorem sign_handler {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey) (m : Message) :
    handlers programs sk (.inr m) = signingOracle programs sk m := rfl

/-- The same signing computation read through the two formats. -/
theorem sign_step_eq (x : OracleComp HashSpec (Option (Bytes S_BYTES))) (m : Message) :
    ((liftM ((Option.map fun s => widen (compact s)) <$> x) : OracleComp World _) >>= fun answer =>
        pure (answer, ([⟨m, answer⟩] : SigningLog bgs4Sizes))) =
      (fun z : Option (Bytes pubSizes.signature) × SigningLog pubSizes =>
          (z.1.map widen, z.2.map liftRecord)) <$>
        ((liftM ((Option.map compact) <$> x) : OracleComp World _) >>= fun answer =>
          pure (answer, ([⟨m, answer⟩] : SigningLog pubSizes))) := by
  simp only [liftM_map, map_bind, bind_map_left, map_pure]
  refine bind_congr fun a => ?_
  cases a <;> rfl

/-- The signing step of the normalizing internal signer, in terms of the transmitted-format signer. -/
theorem norm_sign_run (sk : SecretKey) (m : Message) :
    (signingOracle normProgram sk m).run =
      (fun z : Option (Bytes pubSizes.signature) × SigningLog pubSizes =>
        (z.1.map widen, z.2.map liftRecord)) <$> (signingOracle publicProgram sk m).run := by
  rw [signingOracle_run, signingOracle_run, normProgram_sign, publicProgram_sign]
  exact sign_step_eq (signIdeal (sk, m)) m

/-- The lifted computation against the normalizing internal oracles is the original computation against the
    transmitted-format oracles, with the result finished and the log widened entry by entry. -/
theorem run_lift {α β : Type} (finish : α → β) (sk : SecretKey)
    (p : OracleComp (Calls pubSizes) α) :
    (simulateQ (handlers normProgram sk) (liftComp finish p)).run =
      (fun z : α × SigningLog pubSizes => (finish z.1, z.2.map liftRecord)) <$>
        (simulateQ (handlers publicProgram sk) p).run := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    rw [liftComp_pure]
    simp only [simulateQ_pure, WriterT.run_pure, map_pure]
    rfl
  | query_bind q k ih =>
    cases q with
    | inl w =>
      rw [liftComp_inl, run_query_bind, run_query_bind, world_run, world_run]
      simp only [bind_map_left, map_bind]
      refine bind_congr fun a => ?_
      rw [ih a]
      simp only [Functor.map_map]
      rfl
    | inr m =>
      rw [liftComp_inr, run_query_bind, run_query_bind, sign_handler, sign_handler, norm_sign_run]
      refine (bind_map_left (m := OracleComp World) _ _ _).trans ?_
      refine Eq.trans ?_ (map_bind (m := OracleComp World) _ _ _).symm
      refine bind_congr fun z => ?_
      have hz : (z.1.map widen).map compact = z.1 := by
        cases z.1 with
        | none => rfl
        | some s => exact congrArg some (compact_widen s)
      have hk : k (Option.map compact (Option.map widen z.1)) = k z.1 := congrArg k hz
      refine (congrArg (fun c => (fun y : β × SigningLog bgs4Sizes =>
          (y.1, List.map liftRecord z.2 ++ y.2)) <$>
          (simulateQ (handlers normProgram sk) (liftComp finish c)).run) hk).trans ?_
      refine (congrArg (fun r => (fun y : β × SigningLog bgs4Sizes =>
          (y.1, List.map liftRecord z.2 ++ y.2)) <$> r) (ih z.1)).trans ?_
      rw [Functor.map_map, Functor.map_map]
      refine congrArg (· <$> _) ?_
      funext y
      simp only [Function.comp, List.map_append]

/-! ### 4. The two games are the same program -/

theorem lift_contains (log : SigningLog pubSizes) (m : Message) (s : Bytes pubSizes.signature) :
    SigningLog.Contains (sizes := bgs4Sizes) (log.map liftRecord) m (widen s) ↔ log.Contains m s := by
  simp only [SigningLog.Contains, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, eqm, eqs⟩
    refine ⟨r, hr, eqm, ?_⟩
    change r.2.map widen = some (widen s) at eqs
    obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp eqs
    exact (congrArg some (widen_injective e)).symm ▸ hv
  · rintro ⟨r, hr, eqm, eqs⟩
    exact ⟨liftRecord r, ⟨r, hr, rfl⟩, eqm, by change r.2.map widen = _; rw [eqs]; rfl⟩

theorem interact_lift (sk : SecretKey) (adv : Adversary pubSizes) (pk : PublicKey) :
    interact normProgram sk (liftAdversary adv) pk =
      (fun z : Option (Forgery pubSizes) × SigningLog pubSizes =>
        (z.1.map liftForgery, z.2.map liftRecord)) <$> interact publicProgram sk adv pk :=
  run_lift (Option.map liftForgery) sk (adv pk)

theorem check_lift (pk : PublicKey) (log : SigningLog pubSizes) (f : Forgery pubSizes) :
    checkForgery normProgram pk (log.map liftRecord) (liftForgery f) =
      checkForgery publicProgram pk log f := by
  unfold checkForgery
  show (do
      let accepted ← verifyIdeal (f.message, pk, widen f.signature)
      pure (accepted.isSome && decide (¬ SigningLog.Contains (sizes := bgs4Sizes)
        (log.map liftRecord) f.message (widen f.signature)))) =
    (do
      let accepted ← verifyIdeal (f.message, pk, widen f.signature)
      pure (accepted.isSome && decide (¬ log.Contains f.message f.signature)))
  refine bind_congr fun a => ?_
  have h := lift_contains log f.message f.signature
  simp only [h]

theorem game_lift (adv : Adversary pubSizes) :
    game normProgram (liftAdversary adv) = game publicProgram adv := by
  unfold game
  refine bind_congr fun sk => ?_
  show (liftM (keygenIdeal sk) >>= _) = (liftM (keygenIdeal sk) >>= _)
  refine bind_congr fun kg => ?_
  cases kg with
  | none => rfl
  | some pk =>
    simp only []
    rw [interact_lift, bind_map_left]
    refine bind_congr fun z => ?_
    obtain ⟨final, log⟩ := z
    cases final with
    | none => rfl
    | some f =>
      simp only [Option.map_some]
      rw [check_lift]
      simp only [SigningLog.WithinLifetime, List.length_map]

/-- **Security of the transmitted format** from the security of the internal format. -/
theorem publicSecure (hsec : IdealSecure (sizes := bgs4Sizes) idealProgram) :
    IdealSecure (sizes := pubSizes) publicProgram := by
  intro adv Qn hQ
  have h := normSecure hsec (liftAdversary adv) Qn hQ
  unfold experiment at h ⊢
  rw [game_lift] at h
  exact h

end ShrincsGolfCandidate.Bgs4.PublicSecure
