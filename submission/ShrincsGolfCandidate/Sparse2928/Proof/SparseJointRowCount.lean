import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointExactProjection
namespace ShrincsGolfCandidate.Sparse2928.RowCount
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.BlindCore V3.SparseBlindGame
open JointCost JointSecurity
open SparseAdvance (TapeSpec)
set_option maxRecDepth 6600
set_option maxHeartbeats 420000

def tape : TapeSpec.Domain → Nat
  | .inr _=>1
  | _=>0

def joint : JointSpec.Domain → Nat
  | .inl q=>tape q
  | .inr _=>0

private theorem quiet {α : Type} (p : OracleComp (Blind Site) α) (n : Nat) (P : α → Nat → Prop)
    (ok : ∀ x,P x n) : Law joint (inBlind p) P n := by
  induction p using OracleComp.inductionOn with
  | pure x =>simp only [inBlind,simulateQ_pure,law_pure];exact ok x
  | query_bind q k ih =>simp only [inBlind,simulateQ_bind,simulateQ_spec_query];exact fun y=>ih y

private theorem signing {α : Type} (p : OracleComp (Blind Site) α) (n : Nat) (c : Credit)
    (P : Option α × Credit → Nat → Prop) (ok : ∀x,P x n) : Law joint (signingReads p c) P n := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure x =>exact ok _
  | query_bind q k ih =>
    rw [signingReads,construct_query_bind]
    cases got:underlying q with
    | none=>simp only [got];exact fun y=>ih y c
    | some addr=>
      by_cases nil:c.left=0
      · simp only [got,nil,if_true];exact ok _
      · simp only [got,nil,if_false];exact fun y=>ih y (spend addr c)

private def limit {α : Type} (out : Option α × Running) (n : Nat) : Prop :=
  n ≤ LIFETIME ∧ (out.1.isSome=true → n=out.2.log.length)

private theorem move_limit (hi : HighTable Site) (q : Play.Domain) (s : Running) (hs : s.log.length≤LIFETIME) :
    Law joint (move hi q s) limit s.log.length := by
  rcases q with (⟨coin|hash⟩|msg)
  · exact fun _=>⟨hs,fun _=>rfl⟩
  · by_cases empty:s.credit.left=0
    · simp only [move,empty,if_true,law_pure];exact ⟨hs,by simp⟩
    · by_cases tag:_root_.Sparse2928.tag hash=3
      · simp only [move,empty,if_false,tag,if_true];exact fun _=>⟨hs,fun _=>rfl⟩
      · simp only [move,empty,if_false,tag];rw [law_bind]
        exact quiet _ _ _ (fun _=>⟨hs,fun _=>rfl⟩)
  · by_cases full:LIFETIME≤s.log.length
    · simp only [move,full,if_true,law_pure];exact ⟨hs,by simp⟩
    · simp only [move,full,if_false,law_step]
      intro row
      rw [law_bind];apply signing
      rintro ⟨ans,c⟩
      have lim:s.log.length+1≤LIFETIME:=by omega
      cases ans with
      | none =>exact ⟨lim,by simp⟩
      | some got =>rcases got with ⟨sig,hist,seen⟩;exact ⟨lim,fun _=>rfl⟩

private theorem play_limit {α : Type} (hi : HighTable Site) (p : OracleComp Play α)
    (s : Running) (hs : s.log.length≤LIFETIME) :
    Law joint (play hi p s) (fun _ n=>n≤LIFETIME) s.log.length := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x=>exact hs
  | query_bind q k ih=>
    rw [play,construct_query_bind,law_bind]
    apply law_mono _ _ (move_limit hi q s hs)
    rintro ⟨v,t⟩ n ⟨bound,whenSome⟩
    cases v with
    | none=>exact bound
    | some x=>
      have eq:=whenSome rfl
      subst n;exact ih x t bound

private theorem coins {α : Type} (p : ProbComp α) (P : α → Nat → Prop) (n : Nat)
    (ok : ∀x,P x n) : Law tape (liftM p : OracleComp TapeSpec α) P n := by
  induction p using OracleComp.inductionOn with
  | pure x=>simpa only [liftM_pure,law_pure] using ok x
  | query_bind q k ih=>
    rw [liftM_bind]
    change Law tape (TapeSpec.query (.inl (.inl q)) >>= _) P n
    exact fun y=>ih y

private theorem project_limit {α : Type} (g : Table Site) (base : Hash) (p : OracleComp JointSpec α)
    (s : Monitor) (n : Nat) (within : Law joint p (fun _ m=>m≤LIFETIME) n) :
    Law tape (project g base p s) (fun _ m=>m≤LIFETIME) n := by
  induction p using OracleComp.inductionOn generalizing s n with
  | pure x=>exact within
  | query_bind q k ih=>
    rw [project,run_simulateQ_query_bind]
    change Law tape ((toTape g base q).run s >>= _) _ n
    rw [law_bind]
    cases q with
    | inl q=>exact fun y=>ih y s _ (within y)
    | inr q=>exact coins _ _ _ (fun z=>ih z.1 z.2 _ (within z.1))

theorem game (g : Table Site) (hi : HighTable Site) (base : Hash) (a : Adversary Images.sizes) (Q : Nat) :
    Law tape (projectedGame g hi base a Q) (fun _ n=>n≤LIFETIME) 0 := by
  apply project_limit
  rw [jointGame,law_bind];apply quiet
  intro seen;exact play_limit hi _ _ (Nat.zero_le _)

end ShrincsGolfCandidate.Sparse2928.RowCount
#print axioms ShrincsGolfCandidate.Sparse2928.RowCount.game
