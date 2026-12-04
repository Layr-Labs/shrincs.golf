import ShrincsGolfCandidate.Wct5.Security.FiniteTable

namespace PartialWire
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5.Security.FiniteTable
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
variable {L S : Sizes}
abbrev Sig (sz : Sizes) := Bytes sz.signature
abbrev Quotient (L S : Sizes) := Sig L → Option (Sig S)
abbrev Expand (S L : Sizes) := Sig S → Option (Sig L)
abbrev AdvC (sz : Sizes) := OracleComp (World + SigningSpec sz)

def BipPrograms (long : Programs L) (pack : Quotient L S) (expand : Expand S L) : Programs S
  | .keygen, sk => long .keygen sk
  | .sign, x => (fun y => y.bind pack) <$> long .sign x
  | .verify, (m,pk,short) => match expand short with
    | none => pure none
    | some w => long .verify (m,pk,w)

/-- Forward each signing query exactly once and return its deterministic quotient. -/
def translate {α : Type} (pack : Quotient L S) (a : AdvC S α) : AdvC L α :=
  OracleComp.construct (fun x => pure x) (fun q _ k => match q with
    | .inl w => (liftM ((World + SigningSpec L).query (.inl w)) : AdvC L _) >>= k
    | .inr m => (liftM ((World + SigningSpec L).query (.inr m)) : AdvC L _) >>= fun y => k (y.bind pack)) a

def handlers {sz : Sizes} (p : Programs sz) (sk : SecretKey) :=
  QueryImpl.ofLift World (WriterT (SigningLog sz) (OracleComp World)) + signingOracle p sk

def projectLog (pack : Quotient L S) (log : SigningLog L) : SigningLog S :=
  log.map fun e => ⟨e.1,e.2.bind pack⟩

@[simp] theorem projectLog_append (pack : Quotient L S) (x y : SigningLog L) :
    projectLog pack (x++y) = projectLog pack x ++ projectLog pack y := List.map_append ..

@[simp] theorem projectLog_length (pack : Quotient L S) (log : SigningLog L) :
    (projectLog pack log).length = log.length := by simp [projectLog]

theorem projectLog_contains (pack : Quotient L S) (log : SigningLog L)
    (m : Message) (l : Sig L) (s : Sig S) (rightInv : pack l = some s) (hl : log.Contains m l) :
    (projectLog pack log).Contains m s := by
  obtain ⟨e,he,hm,hv⟩ := hl
  exact ⟨⟨e.1,e.2.bind pack⟩,List.mem_map_of_mem he,hm,by rw [hv]; exact rightInv⟩

def interaction {sz : Sizes} {α : Type} (p : Programs sz) (sk : SecretKey)
    (a : AdvC sz α) : OracleComp World (α × SigningLog sz) :=
  (simulateQ (handlers p sk) a).run

theorem interaction_pure {sz : Sizes} {α : Type} (p : Programs sz) (sk : SecretKey) (x : α) :
    interaction p sk (pure x) = pure (x,[]) := rfl

theorem interaction_world {sz : Sizes} {α : Type} (p : Programs sz) (sk : SecretKey)
    (w : World.Domain) (k : World.Range w → AdvC sz α) :
    interaction p sk ((liftM ((World + SigningSpec sz).query (.inl w)) : AdvC sz _) >>= k) =
    (liftM (World.query w) : OracleComp World _) >>= fun v => interaction p sk (k v) := by
  simp only [interaction, simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, handlers,
    QueryImpl.add_apply_inl,QueryImpl.ofLift_apply]
  change (((fun x => (x,[])) <$> (liftM (World.query w) : OracleComp World _)) >>= _) = _
  simp only [map_eq_pure_bind,bind_assoc,pure_bind,List.nil_append,Prod.eta,bind_pure]

theorem interaction_sign {sz : Sizes} {α : Type} (p : Programs sz) (sk : SecretKey)
    (m : Message) (k : Option (Sig sz) → AdvC sz α) :
    interaction p sk ((liftM ((World + SigningSpec sz).query (.inr m)) : AdvC sz _) >>= k) =
      (liftM (p .sign (sk,m)) : OracleComp World _) >>= fun v =>
        (fun z => (z.1,⟨m,v⟩ :: z.2)) <$> interaction p sk (k v) := by
  simp only [interaction, simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, handlers,
    QueryImpl.add_apply_inr]
  rw [signingOracle_run p sk m,bind_assoc]
  apply bind_congr;intro v; rfl

theorem interaction_translate {α : Type} (p : Programs L) (pack : Quotient L S) (exp : Expand S L)
    (sk : SecretKey) (a : AdvC S α) :
    interaction (BipPrograms p pack exp) sk a =
      (fun z => (z.1,projectLog pack z.2)) <$> interaction p sk (translate pack a) := by
  induction a using OracleComp.inductionOn with
  | pure x => simp [translate,interaction_pure,projectLog]
  | query_bind q k ih =>
    cases q with
    | inl w =>
      change interaction _ _ ((liftM ((World + SigningSpec S).query (.inl w)) : AdvC S _) >>= k) =
        _ <$> interaction _ _ ((liftM ((World + SigningSpec L).query (.inl w)) : AdvC L _) >>= _)
      rw [interaction_world,interaction_world,map_bind]
      exact bind_congr ih
    | inr m =>
      change interaction _ _ ((liftM ((World + SigningSpec S).query (.inr m)) : AdvC S _) >>= k) =
        _ <$> interaction _ _ ((liftM ((World + SigningSpec L).query (.inr m)) : AdvC L _) >>= _)
      rw [interaction_sign,interaction_sign,map_bind]
      simp only [BipPrograms,liftM_map,bind_map_left]
      apply bind_congr;intro y
      rw [ih,Functor.map_map,Functor.map_map]
      rfl


@[simp] theorem eval_sign (p : Programs L) (pack : Quotient L S) (exp : Expand S L)
    (h : Hash) (input : Input S .sign) :
    evalWithAnswerFn h (BipPrograms p pack exp .sign input) =
      (evalWithAnswerFn h (p .sign input)).bind pack := by
  rw [BipPrograms,evalWithAnswerFn_map]

@[simp] theorem calls_sign (p : Programs L) (pack : Quotient L S) (exp : Expand S L)
    (h : Hash) (input : Input S .sign) :
    calls h (BipPrograms p pack exp .sign input) = calls h (p .sign input) :=
  calls_map h _ _

def expandFinal (exp : Expand S L) : Option (Forgery S) → Option (Forgery L)
  | none => none
  | some f => (exp f.signature).map (fun w => ⟨f.message,w⟩)

def reduceAdv (pack : Quotient L S) (exp : Expand S L) (adv : Adversary S) : Adversary L :=
  fun pk => expandFinal exp <$> translate pack (adv pk)

theorem interact_reduce (p : Programs L) (pack : Quotient L S) (exp : Expand S L)
    (adv : Adversary S) (sk : SecretKey) (pk : PublicKey) :
    interact p sk (reduceAdv pack exp adv) pk =
      (fun z => (expandFinal exp z.1,z.2)) <$> interaction p sk (translate pack (adv pk)) := by
  unfold interact reduceAdv
  simp only [map_eq_pure_bind,simulateQ_bind,WriterT.run_bind,simulateQ_pure,WriterT.run_pure,
    pure_bind,List.append_nil,interaction,handlers]
  apply bind_congr; intro x
  change pure (expandFinal exp x.1,x.2++[]) = _
  rw [List.append_nil]

abbrev Context (L S : Sizes) := Option (PublicKey × Option (Forgery S) × SigningLog L)

def sharedPhase (p : Programs L) (pack : Quotient L S) (adv : Adversary S) : OracleComp World (Context L S) := do
  let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  let some pk ← liftM (p .keygen sk) | return none
  let x ← interaction p sk (translate pack (adv pk))
  return some (pk,x)

def shortEnd (p : Programs L) (pack : Quotient L S) (exp : Expand S L) :
    Context L S → OracleComp HashSpec Bool
  | some (pk,some f,log) => do
    let ok ← checkForgery (BipPrograms p pack exp) pk (projectLog pack log) f
    return decide (projectLog pack log).WithinLifetime && ok
  | _ => pure false

def longEnd (p : Programs L) (exp : Expand S L) : Context L S → OracleComp HashSpec Bool
  | some (pk,f,log) => match expandFinal exp f with
    | none => pure false
    | some g => do
      let ok ← checkForgery p pk log g
      return decide log.WithinLifetime && ok
  | none => pure false

theorem short_game (p : Programs L) (pack : Quotient L S) (exp : Expand S L) (adv : Adversary S) :
    game (BipPrograms p pack exp) adv =
      sharedPhase p pack adv >>= fun z => liftM (shortEnd p pack exp z) := by
  unfold game sharedPhase
  rw [bind_assoc]
  apply bind_congr;intro sk
  rw [bind_assoc]
  change ((liftM (p .keygen sk) : OracleComp World _) >>= _) = _
  apply bind_congr;rintro (_|pk)
  · rfl
  · change (interaction (BipPrograms p pack exp) sk (adv pk) >>= _) = _
    rw [interaction_translate,bind_map_left,bind_assoc]
    apply bind_congr;rintro ⟨(_|f),log⟩ <;> simp [shortEnd,liftM_pure]

theorem long_game (p : Programs L) (pack : Quotient L S) (exp : Expand S L) (adv : Adversary S) :
    game p (reduceAdv pack exp adv) =
      sharedPhase p pack adv >>= fun z => liftM (longEnd p exp z) := by
  unfold game sharedPhase
  rw [bind_assoc]
  apply bind_congr;intro sk
  rw [bind_assoc]
  apply bind_congr;rintro (_|pk)
  · rfl
  · change PublicKey at pk
    change (interact p sk (reduceAdv pack exp adv) pk >>= _) = _
    rw [interact_reduce,bind_map_left,bind_assoc]
    apply bind_congr;rintro ⟨f,log⟩
    simp only [pure_bind,longEnd]
    cases expandFinal exp f <;> simp [liftM_bind,liftM_pure]

/-- On every accepted public forgery the underlying game verifies the expanded
    signature exactly once. All oracle calls, including those in signing, match. -/
theorem final_transfer (p : Programs L) (pack : Quotient L S) (exp : Expand S L)
    (inv : ∀ s w, exp s = some w → pack w = some s) (h : Hash) (ctx : Context L S)
    (ok : evalWithAnswerFn h (shortEnd p pack exp ctx) = true) :
    evalWithAnswerFn h (longEnd p exp ctx) = true ∧
      calls h (longEnd p exp ctx) = calls h (shortEnd p pack exp ctx) := by
  classical
  rcases ctx with _ | ⟨pk,(_|f),log⟩
  · simp [shortEnd,evalWithAnswerFn_pure] at ok
  · simp [shortEnd,evalWithAnswerFn_pure] at ok
  cases he : exp f.signature with
  | none =>
    simp [shortEnd,checkForgery,BipPrograms,he,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at ok
  | some w =>
    have win : (projectLog pack log).WithinLifetime ∧
        (evalWithAnswerFn h (p .verify (f.message,pk,w))).isSome ∧
        ¬ (projectLog pack log).Contains f.message f.signature := by
      simpa [shortEnd,checkForgery,BipPrograms,he,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
        and_assoc] using ok
    have life : log.WithinLifetime := by simpa [SigningLog.WithinLifetime] using win.1
    have fresh : ¬ log.Contains f.message w :=
      fun hv => win.2.2 (projectLog_contains pack log _ _ _ (inv _ _ he) hv)
    have nonmem : (⟨f.message,some w⟩ : (m : Message) × (SigningSpec L).Range m) ∉ log :=
      fun hm => fresh ⟨_,hm,rfl,rfl⟩
    constructor
    · simp [longEnd,expandFinal,checkForgery,he,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
        life,fresh,nonmem,win.2.1]
    · simp [longEnd,shortEnd,expandFinal,checkForgery,BipPrograms,he,calls_bind]

abbrev winAt (Q : Nat) (r : Bool × Nat) : Prop := r.1=true ∧ r.2≤Q

theorem adaptive_transfer (p : Programs L) (pack : Quotient L S) (exp : Expand S L)
    (inv : ∀ s w, exp s = some w → pack w = some s) (adv : Adversary S) (Q : Nat) :
    Pr[winAt Q | experiment (BipPrograms p pack exp) adv] ≤
    Pr[winAt Q | experiment p (reduceAdv pack exp adv)] := by
  apply counted_event_le
  intro h
  change Pr[winAt Q | runFixed h (game (BipPrograms p pack exp) adv) 0] ≤
    Pr[winAt Q | runFixed h (game p (reduceAdv pack exp adv)) 0]
  rw [short_game,long_game,runFixed_bind,runFixed_bind]
  simp only [probEvent_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum
  rintro ⟨ctx,u⟩
  apply mul_le_mul' le_rfl
  simp only [runFixed_liftM,probEvent_pure]
  by_cases hs : winAt Q (evalWithAnswerFn h (shortEnd p pack exp ctx),u+calls h (shortEnd p pack exp ctx))
  · obtain ⟨ok,cost⟩ := final_transfer p pack exp inv h ctx hs.1
    have ht : winAt Q (evalWithAnswerFn h (longEnd p exp ctx),u+calls h (longEnd p exp ctx)) :=
      ⟨ok,by rw [cost]; exact hs.2⟩
    split_ifs
    exact le_rfl
  · simp [hs]

theorem secure (p : Programs L) (pack : Quotient L S) (exp : Expand S L)
    (inv : ∀ s w, exp s = some w → pack w = some s) (base : IdealSecure p) :
    IdealSecure (BipPrograms p pack exp) := by
  intro adv Q hQ
  exact (adaptive_transfer p pack exp inv adv Q).trans (base (reduceAdv pack exp adv) Q hQ)

end PartialWire
