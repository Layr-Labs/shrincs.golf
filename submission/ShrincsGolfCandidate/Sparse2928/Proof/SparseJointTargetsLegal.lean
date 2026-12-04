import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointTargetsCore
namespace ShrincsGolfCandidate.Sparse2928.Targets
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity JointCost
set_option maxRecDepth 9200
set_option maxHeartbeats 500000

private theorem noTarget (q : (Blind Site).Domain) (hq : SignOnlyQuery q) : allowed q := by
  cases q with
  | inl _=>trivial
  | inr _=>exact False.elim hq

private theorem fromSigner {α : Type} (p : OracleComp (Blind Site) α) (ok : SignOnly p) : Legal allowed p := by
  induction p using OracleComp.inductionOn with
  | pure x=>trivial
  | query_bind q k ih=>exact ⟨noTarget q ok.1,fun y=>ih y (ok.2 y)⟩

private theorem signer {α : Type} (p : OracleComp (Blind Site) α) (ok : SignOnly p) (c : Credit) :
    Legal outer (signingReads p c) := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure x=>trivial
  | query_bind q k ih=>
    rw [signingReads,construct_query_bind]
    cases got:underlying q with
    | none=>exact ⟨noTarget q ok.1,fun y=>ih y (ok.2 y) c⟩
    | some addr=>
      by_cases empty:c.left=0
      · simp only [empty,if_true];trivial
      · simp only [empty,if_false];exact ⟨noTarget q ok.1,fun y=>ih y (ok.2 y) (spend addr c)⟩

private theorem requestOK (hi : HighTable Site) (q : Query) (s : State Site) :
    Legal allowed (request JointSecurity.registered hi q s) := by
  unfold request
  cases hc:s.cache q with
  | some y=>trivial
  | none=>
    dsimp only
    cases reg:JointSecurity.registered q with
    | none=>exact ⟨True.intro,fun _=>True.intro⟩
    | some f=>
      dsimp only
      have read : Legal allowed (readResidual q (some f.site) s) := ⟨⟨f,reg,rfl⟩,fun _=>True.intro⟩
      cases check:inspect s.seen f.inputs with
      | known=>exact ⟨True.intro,fun _=>True.intro⟩
      | different=>exact read
      | guess d x=>exact ⟨True.intro,fun _=>read⟩

private theorem moveOK (hi : HighTable Site) (q : Play.Domain) (s : Running) : Legal outer (move hi q s) := by
  rcases q with (⟨coin|hash⟩|msg)
  · exact ⟨True.intro,fun _=>True.intro⟩
  · by_cases empty:s.credit.left=0
    · simp only [move,empty,if_true];trivial
    · by_cases t:_root_.Sparse2928.tag hash=3
      · simp only [move,empty,if_false,t,if_true];exact ⟨True.intro,fun _=>True.intro⟩
      · simp only [move,empty,if_false,t];exact legal_bind _ _ (prior _ (requestOK hi _ _)) (fun _=>True.intro)
  · by_cases full:LIFETIME≤s.log.length
    · simp only [move,full,if_true];trivial
    · simp only [move,full,if_false]
      refine ⟨True.intro,fun row=>?_⟩
      apply legal_bind _ _ (signer _ (reply_signOnly ..) _)
      rintro ⟨ans,c⟩
      cases ans with
      | none=>trivial
      | some got=>rcases got with ⟨sig,hist,rec⟩;trivial

private theorem playOK {α : Type} (hi : HighTable Site) (p : OracleComp Play α) (s : Running) :
    Legal outer (play hi p s) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x=>trivial
  | query_bind q k ih=>
    rw [play,construct_query_bind]
    apply legal_bind _ _ (moveOK hi q s)
    rintro ⟨v,t⟩
    cases v with
    | none=>trivial
    | some y=>exact ih y t

theorem gameOK (a : Adversary Images.sizes) (hi : HighTable Site) (Q : Nat) :
    Legal outer (jointGame a hi Q) := by
  unfold jointGame
  exact legal_bind _ _ (prior _ (fromSigner _ start_signOnly)) (fun _=>playOK hi _ _)

theorem game (a : Adversary Images.sizes) (hi : HighTable Site) (Q : Nat)
    (out : _) (ran : out∈support (book (eraseTape (jointGame a hi Q) SparseAdvance.initial))) :
    ∀ t∈out.2,t.1∈out.1.1.2.credit.calls ∧
      ∃f,JointSecurity.registered t.1=some f ∧ t.2=Sum.inl (f.site,wideOutput t.1) := by
  have paid:=eraseLog (jointGame a hi Q) SparseAdvance.initial [] _ (game_sub a hi Q)
  have legal:=erased _ SparseAdvance.initial (gameOK a hi Q)
  exact (logged _ (fun z=>z.1.2.credit.calls) [] paid legal out ran).2

end ShrincsGolfCandidate.Sparse2928.Targets
#print axioms ShrincsGolfCandidate.Sparse2928.Targets.game
