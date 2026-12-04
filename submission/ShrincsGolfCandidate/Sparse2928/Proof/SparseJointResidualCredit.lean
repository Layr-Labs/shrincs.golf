import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointExactProjection
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec JointSecurity V3 V3.Requests V3.BlindCore V3.SparseBlindGame
set_option maxHeartbeats 350000
set_option maxRecDepth 6600

def residuals : JointSpec.Domain→List Query
  | .inl _=>[]
  | .inr q=>(underlying q).toList

private theorem prior {α : Type} (p : OracleComp (Blind Site) α) (qs : List Query) (P : α→List Query→Prop)
    (ok : LogLaw (fun q=>(underlying q).toList) p P qs) : LogLaw residuals (inBlind p) P qs := by
  induction p using OracleComp.inductionOn generalizing qs with
  | pure x=>exact ok
  | query_bind q k ih=>simp only [inBlind,simulateQ_bind,simulateQ_spec_query];exact fun y=>ih y _ (ok y)

theorem signing_sub {α : Type} (p : OracleComp (Blind Site) α) (c : Credit) (qs : List Query)
    (within : qs⊆c.calls) :
    LogLaw residuals (signingReads p c) (fun z log=>log⊆z.2.calls) qs := by
  induction p using OracleComp.inductionOn generalizing c qs with
  | pure x=>exact within
  | query_bind q k ih=>
    rw [signingReads,construct_query_bind]
    cases got:underlying q with
    | none=>
      intro y
      change LogLaw residuals (signingReads (k y) c) _ ((underlying q).toList.reverse++qs)
      rw [got];exact ih y c qs within
    | some addr=>
      by_cases empty:c.left=0
      · simp only [empty,if_true,log_pure];exact within
      · simp only [empty,if_false]
        intro y
        change LogLaw residuals (signingReads (k y) (spend addr c)) _ ((underlying q).toList.reverse++qs)
        rw [got]
        exact ih y (spend addr c) (addr::qs) (List.cons_subset_cons _ within)

theorem read_local (q : Query) (target : Option Site) (s : State Site) (qs prior : List Query)
    (before : qs⊆prior) : LogLaw (fun b : (Blind Site).Domain=>(underlying b).toList)
      (readResidual q target s) (fun _ log=>log⊆q::prior) qs := by
  cases target <;> exact fun _=>List.cons_subset_cons q before

theorem request_sub (hi : HighTable Site) (q : Query) (s : State Site) (qs old : List Query) (before : qs⊆old) :
    LogLaw residuals (inBlind (request JointSecurity.registered hi q s)) (fun _ log=>log⊆q::old) qs := by
  apply prior
  have keep : qs⊆q::old:=fun x hx=>List.mem_cons_of_mem q (before hx)
  unfold request
  cases h:s.cache q with
  | some y=>exact keep
  | none=>
    dsimp only
    cases hr:JointSecurity.registered q with
    | none=>exact read_local q none s qs old before
    | some f=>
      dsimp only
      cases check:V3.SparseBlindGame.inspect s.seen f.inputs with
      | known=>exact fun _=>keep
      | different=>exact read_local q _ s qs old before
      | guess d x=>
        rintro ⟨⟩
        exact read_local q (some f.site) s qs old before

theorem move_sub (hi : HighTable Site) (q : Play.Domain) (s : Running) (qs : List Query) (before : qs⊆s.credit.calls) :
    LogLaw residuals (move hi q s) (fun z log=>log⊆z.2.credit.calls) qs := by
  rcases q with (⟨coin|hash⟩|msg)
  · exact fun _=>before
  · by_cases empty:s.credit.left=0
    · simp only [move,empty,if_true,log_pure];exact before
    · by_cases t:_root_.Sparse2928.tag hash=3
      · simp only [move,empty,if_false,t,if_true,log_step,log_pure]
        exact fun _ x hx=>List.mem_cons_of_mem hash (before hx)
      · simp only [move,empty,if_false,t,log_bind]
        apply log_mono _ _ (request_sub hi hash s.shadow qs s.credit.calls before)
        rintro ⟨y,st⟩ xs contained;exact contained
  · by_cases full:LIFETIME≤s.log.length
    · simp only [move,full,if_true,log_pure];exact before
    · simp only [move,full,if_false,log_step]
      intro row
      rw [log_bind]
      apply log_mono _ _ (signing_sub (reply s.hist s.shadow.seen row) s.credit qs before)
      rintro ⟨ans,c⟩ xs contained
      cases ans with
      | none=>exact contained
      | some b=>rcases b with ⟨sig,hist,seen⟩;exact contained

theorem play_sub {α : Type} (hi : HighTable Site) (p : OracleComp Play α) (s : Running)
    (qs : List Query) (before : qs⊆s.credit.calls) :
    LogLaw residuals (play hi p s) (fun z log=>log⊆z.2.credit.calls) qs := by
  induction p using OracleComp.inductionOn generalizing s qs with
  | pure x=>exact before
  | query_bind q k ih=>
    rw [play,construct_query_bind,log_bind]
    apply log_mono _ _ (move_sub hi q s qs before)
    rintro ⟨v,t⟩ rs eq
    cases v with
    | none=>exact eq
    | some y=>exact ih y t rs eq

theorem start_sub (ds : List Site) (r : Record Site) (qs : List Query) :
    LogLaw (fun b : (Blind Site).Domain=>(underlying b).toList)
      (discloseAll ds r) (fun _ zs=>zs=qs) qs := by
  induction ds generalizing r with
  | nil=>rfl
  | cons d ds ih=>rw [discloseAll];exact fun _=>ih _

theorem game_sub (a : Adversary Images.sizes) (hi : HighTable Site) (Q : Nat) :
    LogLaw residuals (jointGame a hi Q) (fun z log=>log⊆z.2.credit.calls) [] := by
  rw [jointGame,log_bind]
  apply log_mono _ _ (prior startDisclosure [] _ (start_sub _ _ []))
  intro seen qs eq
  subst qs;exact play_sub hi _ _ [] (List.nil_subset _)

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.game_sub
