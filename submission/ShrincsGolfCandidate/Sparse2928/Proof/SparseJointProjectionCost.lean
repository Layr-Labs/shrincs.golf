import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointCostLaw

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec JointSecurity V3 V3.Requests V3.BlindCore
open scoped ENNReal
set_option maxHeartbeats 360000
set_option maxRecDepth 6800

def count3 : List Query → Nat
  | [] => 0
  | q::qs => if _root_.Sparse2928.tag q=3 then count3 qs+1 else count3 qs

theorem count3_le (qs : List Query) : count3 qs ≤ qs.length := by
  induction qs with
  | nil=>exact Nat.le_refl _
  | cons q qs ih=>simp only [count3,List.length_cons];split <;> omega

private theorem spend_mono (q : Query) (c : Credit) :
    count3 c.calls ≤ count3 (spend q c).calls := by
  simp only [spend,count3]
  split
  · exact Nat.le_succ _
  · exact Nat.le_refl _

private theorem blind_free {α : Type} (p : OracleComp (Blind Site) α) (n : Nat)
    (P : α → Nat → Prop) (ok : ∀x,P x n) : Law jointWeight (inBlind p) P n := by
  induction p using OracleComp.inductionOn with
  | pure x => simp only [inBlind,simulateQ_pure,law_pure];exact ok x
  | query_bind q k ih =>
    simp only [inBlind,simulateQ_bind,simulateQ_spec_query]
    exact fun y => ih y

theorem signing_law {α : Type} (p : OracleComp (Blind Site) α)
    (c : Credit) (n : Nat) (ok : n≤count3 c.calls) :
    Law jointWeight (signingReads p c) (fun z m=>m≤count3 z.2.calls) n := by
  induction p using OracleComp.inductionOn generalizing c n with
  | pure x=>simp only [signingReads,construct_pure,law_pure];exact ok
  | query_bind q k ih=>
    rw [signingReads,construct_query_bind]
    cases got:underlying q with
    | none=>
      simp only [got];exact fun y=>ih y c n ok
    | some addr=>
      by_cases empty:c.left=0
      · simp only [got,empty,if_true,law_pure];exact ok
      · simp only [got,empty,if_false];exact fun y=>ih y (spend addr c) n (ok.trans (spend_mono addr c))

theorem move_law (hi : SparseBlindGame.HighTable Site) (q : Play.Domain) (s : Running)
    (n : Nat) (ok : n≤count3 s.credit.calls) :
    Law jointWeight (move hi q s) (fun z m=>m≤count3 z.2.credit.calls) n := by
  rcases q with (⟨coin|hash⟩|msg)
  · simp only [move,law_step,law_pure];exact fun _=>ok
  · by_cases empty:s.credit.left=0
    · simp only [move,empty,if_true,law_pure];exact ok
    · by_cases t:_root_.Sparse2928.tag hash=3
      · simp only [move,empty,if_false,t,if_true,law_step,law_pure,spend,count3]
        exact fun _=>Nat.succ_le_succ ok
      · simp only [move,empty,if_false,t,law_bind]
        apply blind_free
        intro y;rcases y with ⟨_,_⟩
        exact ok.trans (spend_mono hash s.credit)
  · by_cases full:LIFETIME≤s.log.length
    · simp only [move,full,if_true,law_pure];exact ok
    · simp only [move,full,if_false,law_step]
      intro row
      rw [law_bind]
      apply law_mono _ _ (signing_law (reply s.hist s.shadow.seen row) s.credit n ok)
      rintro ⟨ans,c⟩ m h
      cases ans with
      | none=>exact h
      | some body=>rcases body with ⟨sig,hist,seen⟩;exact h

theorem play_law {α : Type} (hi : SparseBlindGame.HighTable Site) (p : OracleComp Play α)
    (s : Running) (n : Nat) (ok : n≤count3 s.credit.calls) :
    Law jointWeight (play hi p s) (fun z m=>m≤count3 z.2.credit.calls) n := by
  induction p using OracleComp.inductionOn generalizing s n with
  | pure x=>simp only [play,construct_pure,law_pure];exact ok
  | query_bind q k ih=>
    rw [play,construct_query_bind,law_bind]
    apply law_mono _ _ (move_law hi q s n ok)
    rintro ⟨v,t⟩ m h
    cases v with
    | none=>exact h
    | some y=>exact ih y t m h

theorem game_law (a : Adversary Images.sizes) (hi : SparseBlindGame.HighTable Site) (Q : Nat) :
    Law jointWeight (jointGame a hi Q) (fun z m=>m≤count3 z.2.credit.calls) 0 := by
  rw [jointGame,law_bind]
  apply blind_free
  intro seen
  exact play_law hi _ _ 0 (Nat.zero_le _)

theorem trace_cost (g : Table Site) (hi : SparseBlindGame.HighTable Site) (normal : Hash)
    (a : Adversary Images.sizes) (Q : Nat) (rows : List SparseAdvance.Row) (z : _)
    (ran : z∈support (SparseCoverageMonitor.observe (SampleTape.signingHistory rows)
      (projectedGame g hi normal a Q) (SparseAdvance.initial,rows))) :
    z.calls.length≤count3 z.value.1.2.credit.calls ∧ count3 z.value.1.2.credit.calls≤Q-364031 := by
  have joint:=game_law a hi Q
  have prog:=project_law g normal _ ((fun _=>none),false) _ 0 joint
  have raw:=observe_law _ _ _ z 0 _ prog ran
  have outer:=observe_support _ _ _ _ ran
  have played:=project_support g normal (jointGame a hi Q) _ _ outer
  exact ⟨by simpa only [Nat.zero_add] using raw,(count3_le _).trans (game_calls a hi Q _ played)⟩

theorem projected_coverage (g : Table Site) (hi : SparseBlindGame.HighTable Site) (normal : Hash)
    (a : Adversary Images.sizes) (Q : Nat) :
    Pr[fun z => z.hit=true | SparseAdvance.sample (2^40) >>= fun t =>
      SparseCoverageMonitor.observe (SampleTape.signingHistory t) (projectedGame g hi normal a Q)
        (SparseAdvance.initial,t)] ≤ ((Q-364031 : Nat) : ENNReal)*BlindCore.risk := by
  apply SparseCoverageMonitor.adaptiveTapeCoverage (Q-364031) (fun _=>projectedGame g hi normal a Q)
  intro t z hz
  have h:=trace_cost g hi normal a Q t z hz
  exact h.1.trans h.2

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.trace_cost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.projected_coverage
