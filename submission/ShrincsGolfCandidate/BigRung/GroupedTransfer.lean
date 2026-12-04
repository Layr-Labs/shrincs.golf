import ShrincsGolfCandidate.ShrincsSecurityGame

namespace ShrincsGolfCandidate.BigRung.GroupedTransfer
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsSecurityGame
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
variable {L S : Sizes}
abbrev Sig (sz : Sizes) := Bytes sz.signature
abbrev Quotient (L S : Sizes) := Sig L → Option (Sig S)
abbrev Expand (S L : Sizes) := Message → PublicKey → Sig S → OracleComp HashSpec (Option (Sig L))
abbrev AdvC (sz : Sizes) := OracleComp (World + SigningSpec sz)

def grouped (long : Programs L) (pack : Quotient L S) (expand : Expand S L) : Programs S
  | .keygen, sk => long .keygen sk
  | .sign, x => (fun y => y.bind pack) <$> long .sign x
  | .verify, (m,pk,short) => (fun y => y.map (fun _ => ())) <$> expand m pk short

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
    interaction (grouped p pack exp) sk a =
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
      simp only [grouped,liftM_map,bind_map_left]
      apply bind_congr;intro y
      rw [ih,Functor.map_map,Functor.map_map]
      rfl

end ShrincsGolfCandidate.BigRung.GroupedTransfer
