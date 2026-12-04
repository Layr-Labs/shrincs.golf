import ShrincsGolfCandidate.BigRung.GroupedTransfer

namespace ShrincsGolfCandidate.BigRung.GroupedTransfer
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsSecurityGame
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
variable {L S : Sizes}

def publicHash {sz : Sizes} {α : Type} (p : OracleComp HashSpec α) : AdvC sz α :=
  OracleComp.construct pure (fun q _ k =>
    (liftM ((World + SigningSpec sz).query (.inl (.inr q))) : AdvC sz _) >>= k) p

theorem interaction_publicHash {sz : Sizes} {α : Type} (p : Programs sz) (sk : SecretKey)
    (x : OracleComp HashSpec α) :
    interaction p sk (publicHash x) = (fun v => (v,[])) <$> (liftM x : OracleComp World α) := by
  induction x using OracleComp.inductionOn with
  | pure v => simp [publicHash,interaction_pure]
  | query_bind q k ih =>
    change interaction _ _ ((liftM ((World+SigningSpec sz).query (.inl (.inr q))) : AdvC sz _) >>= _) = _
    rw [interaction_world,liftM_bind,map_bind]
    exact bind_congr ih

def expandFinal (exp : Expand S L) (pk : PublicKey) :
    Option (Forgery S) → OracleComp HashSpec (Option (Forgery L))
  | none => pure none
  | some f => (fun o => o.map (fun l => ⟨f.message,l⟩)) <$> exp f.message pk f.signature

def reduceAdv (pack : Quotient L S) (exp : Expand S L) (adv : Adversary S) : Adversary L :=
  fun pk => translate pack (adv pk) >>= fun f => publicHash (expandFinal exp pk f)

theorem interact_reduce (p : Programs L) (pack : Quotient L S) (exp : Expand S L)
    (adv : Adversary S) (sk : SecretKey) (pk : PublicKey) :
    interact p sk (reduceAdv pack exp adv) pk =
      interaction p sk (translate pack (adv pk)) >>= fun z =>
        (fun f => (f,z.2)) <$> (liftM (expandFinal exp pk z.1) : OracleComp World _) := by
  unfold interact reduceAdv
  rw [simulateQ_bind,WriterT.run_bind]
  apply bind_congr;intro z
  change (fun w => (w.1,z.2++w.2)) <$> interaction p sk (publicHash (expandFinal exp pk z.1)) = _
  rw [interaction_publicHash,Functor.map_map]
  simp

abbrev Context (L S : Sizes) := Option (PublicKey × Option (Forgery S) × SigningLog L)

def sharedPhase (p : Programs L) (pack : Quotient L S) (adv : Adversary S) : OracleComp World (Context L S) := do
  let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  let some pk ← liftM (p .keygen sk) | return none
  let x ← interaction p sk (translate pack (adv pk))
  return some (pk,x)

def shortEnd (p : Programs L) (pack : Quotient L S) (exp : Expand S L) :
    Context L S → OracleComp HashSpec Bool
  | some (pk,some f,log) => do
    let ok ← checkForgery (grouped p pack exp) pk (projectLog pack log) f
    return decide (projectLog pack log).WithinLifetime && ok
  | _ => pure false

def longEnd (p : Programs L) (exp : Expand S L) : Context L S → OracleComp HashSpec Bool
  | some (pk,f,log) => do
    let some g ← expandFinal exp pk f | return false
    let ok ← checkForgery p pk log g
    return decide log.WithinLifetime && ok
  | none => pure false

theorem short_game (p : Programs L) (pack : Quotient L S) (exp : Expand S L) (adv : Adversary S) :
    game (grouped p pack exp) adv =
      sharedPhase p pack adv >>= fun z => liftM (shortEnd p pack exp z) := by
  unfold game sharedPhase
  rw [bind_assoc]
  apply bind_congr;intro sk
  rw [bind_assoc]
  change ((liftM (p .keygen sk) : OracleComp World _) >>= _) = _
  apply bind_congr;rintro (_|pk)
  · rfl
  · change (interaction (grouped p pack exp) sk (adv pk) >>= _) = _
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
    rw [interact_reduce,bind_assoc,bind_assoc]
    apply bind_congr;rintro ⟨f,log⟩
    simp only [bind_map_left,pure_bind,longEnd,liftM_bind,liftM_pure]
    apply bind_congr;rintro (_|x) <;> simp [liftM_bind,liftM_pure]

end ShrincsGolfCandidate.BigRung.GroupedTransfer
