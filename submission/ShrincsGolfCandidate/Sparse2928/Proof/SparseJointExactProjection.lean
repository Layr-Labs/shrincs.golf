import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointPathLog

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec JointSecurity V3 V3.Requests V3.BlindCore
set_option maxHeartbeats 400000
set_option maxRecDepth 6600

def tag3s (xs : List Query) := xs.filter (fun q=>decide (_root_.Sparse2928.tag q=3))

private theorem blind_quiet {α : Type} (p : OracleComp (Blind Site) α) (qs : List Query)
    (P : α → List Query → Prop) (ok : ∀x,P x qs) : LogLaw jointProbe (inBlind p) P qs := by
  induction p using OracleComp.inductionOn with
  | pure x=>simp only [inBlind,simulateQ_pure,log_pure];exact ok x
  | query_bind q k ih=>
    simp only [inBlind,simulateQ_bind,simulateQ_spec_query]
    exact fun y=>ih y

private theorem raw_underlying (q : (Blind Site).Domain) : rawAddress q=underlying q := by
  rcases q with ((w|(d|t))|⟨q,t⟩)
  · cases w <;> rfl
  · rfl
  · rfl
  · rfl

theorem signing_exact {α : Type} (p : OracleComp (Blind Site) α)
    (c : Credit) (clean : Clean p) :
    LogLaw jointProbe (signingReads p c) (fun z log=>log=tag3s z.2.calls) (tag3s c.calls) := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure x=>rfl
  | query_bind q k ih=>
    rw [signingReads,construct_query_bind]
    cases got:underlying q with
    | none=>simp only [got];exact fun y=>ih y c (clean.2 y)
    | some addr=>
      by_cases empty:c.left=0
      · simp only [got,empty,if_true,log_pure]
      · have not3 : _root_.Sparse2928.tag addr≠3 := by
          apply clean.1 addr
          change rawAddress q=some addr
          exact (raw_underlying q).trans got
        have unchanged : tag3s (spend addr c).calls=tag3s c.calls:=by simp [spend,tag3s,not3]
        simp only [got,empty,if_false]
        intro y
        change LogLaw jointProbe (signingReads (k y) (spend addr c)) (fun z log=>log=tag3s z.2.calls) (tag3s c.calls)
        rw [←unchanged]
        exact ih y (spend addr c) (clean.2 y)

theorem move_exact (hi : SparseBlindGame.HighTable Site) (q : Play.Domain) (s : Running) :
    LogLaw jointProbe (move hi q s) (fun z log=>log=tag3s z.2.credit.calls) (tag3s s.credit.calls) := by
  rcases q with (⟨coin|hash⟩|msg)
  · simp only [move,log_step,log_pure];exact fun _=>rfl
  · by_cases empty:s.credit.left=0
    · simp only [move,empty,if_true,log_pure]
    · by_cases t:_root_.Sparse2928.tag hash=3
      · simp only [move,empty,if_false,t,if_true,log_step,log_pure]
        intro y;simp [jointProbe,SparseCoverageMonitor.probes,tag3s,spend,t]
      · simp only [move,empty,if_false,t,log_bind]
        apply blind_quiet
        rintro ⟨_,_⟩;simp [log_pure,tag3s,spend,t]
  · by_cases full:LIFETIME≤s.log.length
    · simp only [move,full,if_true,log_pure]
    · simp only [move,full,if_false,log_step]
      intro row
      rw [log_bind]
      apply log_mono _ _ (signing_exact (reply s.hist s.shadow.seen row) s.credit (reply_clean ..))
      rintro ⟨ans,c⟩ qs eq
      cases ans with
      | none=>exact eq
      | some body=>rcases body with ⟨sig,hist,seen⟩;exact eq

theorem play_exact {α : Type} (hi : SparseBlindGame.HighTable Site) (p : OracleComp Play α)
    (s : Running) : LogLaw jointProbe (play hi p s) (fun z log=>log=tag3s z.2.credit.calls) (tag3s s.credit.calls) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x=>rfl
  | query_bind q k ih=>
    rw [play,construct_query_bind,log_bind]
    apply log_mono _ _ (move_exact hi q s)
    rintro ⟨v,t⟩ qs eq
    cases v with
    | none=>exact eq
    | some y=>subst qs;exact ih y t

theorem game_exact (a : Adversary Images.sizes) (hi : SparseBlindGame.HighTable Site) (Q : Nat) :
    LogLaw jointProbe (jointGame a hi Q) (fun z log=>log=tag3s z.2.credit.calls) [] := by
  rw [jointGame,log_bind]
  apply blind_quiet
  intro seen
  exact play_exact hi _ _

theorem projected_trace (g : Table Site) (hi : SparseBlindGame.HighTable Site) (normal : Hash)
    (a : Adversary Images.sizes) (Q : Nat) (rows : List SparseAdvance.Row) (z : _)
    (ran : z∈support (SparseCoverageMonitor.observe (SampleTape.signingHistory rows)
      (projectedGame g hi normal a Q) (SparseAdvance.initial,rows))) :
    z.calls.reverse=tag3s z.value.1.2.credit.calls := by
  have joint:=game_exact a hi Q
  have prog:=project_path g normal _ ((fun _=>none),false) _ [] joint
  have raw:=observe_path _ _ _ z [] _ prog ran
  simpa only [List.append_nil] using raw

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.projected_trace
