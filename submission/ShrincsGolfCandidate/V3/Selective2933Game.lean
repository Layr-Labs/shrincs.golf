import ShrincsGolfCandidate.V3.Security
import ShrincsGolfCandidate.V3.Selective2933HonestWire

namespace ShrincsGolfCandidate.V3.Selective2933Game

open ShrincsGolf OracleComp OracleSpec Selective2933
open private specHandlers logging_run from ShrincsGolfCandidate.V3.SecTransfer
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

private abbrev Short := Images.submission.sizes
private abbrev Long := Images.expandedSubmission.sizes
private abbrev Calls (sz : Sizes) := World + SigningSpec sz

private def liftComp {α β : Type} (finish : α → β) (p : OracleComp (Calls Short) α) :
    OracleComp (Calls Long) β :=
  OracleComp.construct (fun x => pure (finish x)) (fun q _ next =>
    match q with
    | .inl w => (liftM ((Calls Long).query (.inl w)) : OracleComp (Calls Long) _) >>= next
    | .inr m => (liftM ((Calls Long).query (.inr m)) : OracleComp (Calls Long) _) >>=
        fun raw => next (raw.map compact)) p

private def liftForgery (f : Forgery Short) : Forgery Long := ⟨f.message, widen f.signature⟩

/-- Forward the original adversary's world queries, compact each signing reply,
and expand its final signature to the internal format. -/
def liftAdversary (a : Adversary Images.submission.sizes) : Adversary Images.expandedSubmission.sizes :=
  fun pk => liftComp (Option.map liftForgery) (a pk)

private def liftRecord (r : (m : Message) × (SigningSpec Short).Range m) :
    (m : Message) × (SigningSpec Long).Range m := ⟨r.1, r.2.map widen⟩

private abbrev play {sz : Sizes} {α : Type} (h : Hash) (e : SecTransfer.Entries sz)
    (sk : SecretKey) (p : OracleComp (Calls sz) α) (u : Nat) :=
  ((simulateQ (specHandlers h e sk) p).run).run u

private theorem world_step {sz : Sizes} {α : Type} (h : Hash) (e : SecTransfer.Entries sz)
    (sk : SecretKey) (w : World.Domain) (k : World.Range w → OracleComp (Calls sz) α) (u : Nat) :
    play h e sk ((liftM ((Calls sz).query (.inl w)) : OracleComp (Calls sz) _) >>= k) u =
      (SecTransfer.fixedRun h (World.query w)).run u >>= fun z => play h e sk (k z.1) z.2 := by
  simp only [play, simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, StateT.run_bind]
  have head : (specHandlers h e sk (.inl w)).run =
      ((fun x => (x, ([] : SigningLog sz))) <$> SecTransfer.fixedRun h (World.query w)) := rfl
  rw [head,StateT.run_map]
  simp only [bind_map_left, StateT.run_map, List.nil_append]
  apply bind_congr
  rintro ⟨ans,c⟩
  exact id_map _

private theorem sign_step {sz : Sizes} {α : Type} (h : Hash) (e : SecTransfer.Entries sz)
    (sk : SecretKey) (m : Message) (k : Option (Bytes sz.signature) → OracleComp (Calls sz) α)
    (u : Nat) :
    play h e sk ((liftM ((Calls sz).query (.inr m)) : OracleComp (Calls sz) _) >>= k) u =
      let ans := (e .sign (sk,m)).1
      (fun z => ((z.1.1, ⟨m,ans⟩ :: z.1.2), z.2)) <$>
        play h e sk (k ans) (u + (e .sign (sk,m)).2) := by
  simp only [play, simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, StateT.run_bind]
  change ((((QueryImpl.withLogging (spec := SigningSpec sz)
    (fun m' => SecTransfer.entry e .sign (sk,m')) m).run).run u) >>= _) = _
  rw [logging_run, StateT.run_map, SecTransfer.entry_run, map_pure, pure_bind, StateT.run_map]
  rfl

private theorem lift_reply (h : Hash) (sk : SecretKey) (m : Message) :
    ((Security.publicEntries h .sign (sk,m)).1.map widen) = (Security.entries h .sign (sk,m)).1 := by
  change (((Spec.v3SignStructF h sk m).map _).map widen) = (Spec.v3SignStructF h sk m).map _
  cases hx : Spec.v3SignStructF h sk m with
  | none => rfl
  | some p =>
    exact congrArg some (widen_compact (Selective2933HonestWire.normalized_of_sign h sk m p hx))

private theorem compact_reply (h : Hash) (sk : SecretKey) (m : Message) :
    (Security.entries h .sign (sk,m)).1.map compact = (Security.publicEntries h .sign (sk,m)).1 := by
  change ((Spec.v3SignStructF h sk m).map _).map compact = (Spec.v3SignStructF h sk m).map _
  cases Spec.v3SignStructF h sk m <;> rfl

private theorem play_lift {α β : Type} (finish : α → β) (h : Hash) (sk : SecretKey)
    (p : OracleComp (Calls Short) α) (u : Nat) :
    play h (Security.entries h) sk (liftComp finish p) u =
      (fun z => ((finish z.1.1, z.1.2.map liftRecord), z.2)) <$>
        play h (Security.publicEntries h) sk p u := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure x => simp [liftComp,play,WriterT.run_pure]
  | query_bind q k ih =>
    cases q with
    | inl w =>
      simp only [liftComp,construct_query_bind]
      rw [world_step, world_step, map_bind]
      apply bind_congr
      rintro ⟨ans,c⟩
      exact ih ans c
    | inr m =>
      simp only [liftComp,construct_query_bind]
      rw [sign_step, sign_step]
      simp only []
      rw [compact_reply]
      change (_ <$> play _ _ _ (liftComp finish _) _) = _
      rw [ih, Functor.map_map, Functor.map_map]
      rw [← lift_reply h sk m]
      rfl

private theorem lift_contains (log : SigningLog Short) (m : Message) (s : Public) :
    SigningLog.Contains (sizes := Long) (log.map liftRecord) m (widen s) ↔ log.Contains m s := by
  have inj : Function.Injective widen := fun _ _ hx => by simpa only [compact_widen] using congrArg compact hx
  simp only [SigningLog.Contains, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r,hr,rfl⟩, eqm, eqs⟩
    refine ⟨r,hr,eqm,?_⟩
    change r.2.map widen = some (widen s) at eqs
    obtain ⟨v,hv,e⟩ := Option.map_eq_some_iff.mp eqs
    simpa only [inj e] using hv
  · rintro ⟨r,hr,eqm,eqs⟩
    exact ⟨liftRecord r,⟨r,hr,rfl⟩,eqm,by simp [liftRecord,eqs]⟩

/-- With the same fixed key and oracle, both formats keep exactly the same win bit and count. -/
theorem fixedKey (h : Hash) (a : Adversary Images.submission.sizes) (sk : SecretKey) (u : Nat) :
    (SecTransfer.specGameWithKey h (Security.publicEntries h) a sk).run u =
      (SecTransfer.specGameWithKey h (Security.entries h) (liftAdversary a) sk).run u := by
  simp only [SecTransfer.specGameWithKey, StateT.run_bind, SecTransfer.entry_run, pure_bind]
  change (play h (Security.publicEntries h) sk (a (Spec.v3KeygenF h sk)) (u + Spec.KEYGEN_CALLS) >>= _) =
    (play h (Security.entries h) sk (liftComp (Option.map liftForgery) (a (Spec.v3KeygenF h sk)))
      (u + Spec.KEYGEN_CALLS) >>= _)
  rw [play_lift,bind_map_left]
  apply bind_congr
  rintro ⟨⟨out,log⟩,c⟩
  cases out with
  | none => rfl
  | some f =>
    simp only [Option.map_some]
    change (pure (_, _) : ProbComp (Bool × Nat)) = pure (_, _)
    simp only [liftForgery,SigningLog.WithinLifetime,List.length_map,lift_contains]
    rfl

/-- Sampling the secret key preserves the fixed-key identity at any initial counter. -/
theorem fixed (h : Hash) (a : Adversary Images.submission.sizes) (u : Nat) :
    (SecTransfer.specGame h (Security.publicEntries h) a).run u =
      (SecTransfer.specGame h (Security.entries h) (liftAdversary a)).run u := by
  rw [SecTransfer.specGame_run_key, SecTransfer.specGame_run_key]
  exact bind_congr fun sk => fixedKey h a sk u

end ShrincsGolfCandidate.V3.Selective2933Game

#print axioms ShrincsGolfCandidate.V3.Selective2933Game.fixed
