import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointResidualCompiler
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointResidualCredit
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec JointSecurity V3 V3.Requests V3.BlindCore
open SparseAdvance (TapeSpec Row)
set_option maxHeartbeats 350000
set_option maxRecDepth 9300
attribute [local irreducible] SparseAdvance.sample jointGame

def worldReads : World.Domain→List Query
  | .inl _=>[]
  | .inr r=>[r]

private theorem coin_log {α : Type} (p : ProbComp α) (P : α→List Query→Prop) (qs : List Query)
    (yes : ∀x,P x qs) : LogLaw worldReads (liftM p : OracleComp World α) P qs := by
  induction p using OracleComp.inductionOn with
  | pure x=>simp only [liftM_pure,log_pure];exact yes x
  | query_bind q k ih=>rw [liftM_bind];exact fun x=>ih x

theorem fetch_log (g : Table Site) (q : (Blind Site).Domain) (s : Monitor) (qs : List Query)
    (P : (Blind Site).Range q × Monitor→List Query→Prop) (yes : ∀x,P x ((underlying q).toList.reverse++qs)) :
    LogLaw worldReads (fetch g q s) P qs := by
  rcases q with (((n|r)|(d|t))|⟨q,t⟩) <;> simp only [fetch,underlying,pure_bind]
  · exact coin_log _ P qs yes
  · rw [log_step]
    intro y
    exact coin_log ((fixedMonitor g (fun _=>y) (.inl (.inl (.inr r)))).run s) P (r::qs) yes
  · exact coin_log _ P qs yes
  · exact coin_log _ P qs yes
  · rw [log_step]
    intro y
    exact coin_log ((fixedMonitor g (fun _=>y) (.inr (q,t))).run s) P (q::qs) yes

theorem compiler_log {α : Type} (g : Table Site) (hist : List SampleTape.Fields) (p : OracleComp JointSpec α)
    (s : Monitor) (ts : SparseCoverageMonitor.TapeState) (P : α→List Query→Prop) (qs : List Query)
    (holds : LogLaw residuals p P qs) :
    LogLaw worldReads (compile g hist p s ts) (fun z xs=>P z.1.value.1 xs) qs := by
  induction p using OracleComp.inductionOn generalizing s ts qs with
  | pure x=>exact holds
  | query_bind q k ih=>
    cases q with
    | inl q=>
      rw [compile,construct_query_bind,log_bind]
      apply coin_log
      rintro ⟨y,u⟩
      change LogLaw worldReads (markBoth hist ts q y <$> compile g hist (k y) s u) _ qs
      rw [map_eq_pure_bind,log_bind]
      exact ih y s u qs (holds y)
    | inr q=>
      rw [compile,construct_query_bind,log_bind]
      apply fetch_log
      rintro ⟨y,u⟩
      exact ih y u ts _ (holds y)

theorem residual_log (g : Table Site) (hi : SparseBlindGame.HighTable Site) (a : Adversary Images.sizes) (Q : Nat) :
    LogLaw worldReads (residualProgram g hi a Q) (fun z xs=>xs⊆liveCredit z) [] := by
  rw [residualProgram,log_bind]
  apply coin_log (SparseAdvance.sample (2^40))
  intro rows
  exact compiler_log g (SampleTape.signingHistory rows) (jointGame a hi Q)
    ((fun _=>none),false) (SparseAdvance.initial,rows) _ [] (game_sub a hi Q)

theorem traced_log {α : Type} (h : Hash) (p : OracleComp World α) (qs : List Query)
    (P : α→List Query→Prop) (yes : LogLaw worldReads p P qs)
    (z : α×List Query) (hz : z∈support (WordSecurity.trace h p)) :
    P z.1 (z.2.reverse++qs) := by
  induction p using OracleComp.inductionOn generalizing qs z with
  | pure x=>have e:z=(x,[]):=by simpa only [WordSecurity.trace,construct_pure,mem_support_pure_iff] using hz
            subst z;exact yes
  | query_bind q k ih=>
    simp only [WordSecurity.trace,construct_query_bind,mem_support_bind_iff,support_map] at hz
    obtain ⟨x,_,v,hv,rfl⟩:=hz
    have sub:=ih x ((worldReads q).reverse++qs) (yes x) v hv
    cases q with
    | inl n=>exact sub
    | inr r=>simpa [WordSecurity.prepend,worldReads,List.append_assoc] using sub

theorem residual_sub (g : Table Site) (hi : SparseBlindGame.HighTable Site) (h : Hash)
    (a : Adversary Images.sizes) (Q : Nat) (z : _) (ran : z∈support (WordSecurity.trace h (residualProgram g hi a Q))) :
    z.2⊆liveCredit z.1 := by
  have yes:=traced_log h (residualProgram g hi a Q) [] (fun z xs=>xs⊆liveCredit z) (residual_log g hi a Q) z ran
  change z.2.reverse++[]⊆liveCredit z.1 at yes
  intro q hq
  exact yes (by simp [hq])

/-- Replay all addresses after the game outcome is fixed. These extra reads make
    every charged query a first-visit observable without affecting the output. -/
def touch : List Query→OracleComp World Unit
  | []=>pure ()
  | q::qs=>do let _←(World.query (.inr q) : OracleComp World _);touch qs

theorem touch_trace (h : Hash) (qs : List Query) : WordSecurity.trace h (touch qs)=pure ((),qs) := by
  induction qs with
  | nil=>rfl
  | cons q qs ih=>
    simp only [touch,WordSecurity.trace,construct_query_bind,SecTransfer.fixed,pure_bind]
    change WordSecurity.prepend (.inr q) <$> WordSecurity.trace h (touch qs)=_
    rw [ih,map_pure];rfl

noncomputable def witnessed (g : Table Site) (hi : SparseBlindGame.HighTable Site)
    (a : Adversary Images.sizes) (Q : Nat) := do
  let z←residualProgram g hi a Q
  let _←touch (liveCredit z)
  return z

theorem witnessed_trace (g : Table Site) (hi : SparseBlindGame.HighTable Site) (h : Hash)
    (a : Adversary Images.sizes) (Q : Nat) :
    WordSecurity.trace h (witnessed g hi a Q) =
      (fun z=>(z.1,z.2++liveCredit z.1)) <$> WordSecurity.trace h (residualProgram g hi a Q) := by
  rw [witnessed,WordSecurity.trace_bind,map_eq_pure_bind]
  apply bind_congr
  rintro ⟨z,xs⟩
  rw [WordSecurity.trace_bind,touch_trace,pure_bind]
  simp only [WordSecurity.trace,construct_pure,pure_bind,List.append_nil]

theorem witnessed_mem (g : Table Site) (hi : SparseBlindGame.HighTable Site) (h : Hash)
    (a : Adversary Images.sizes) (Q : Nat) (z : _) (ran : z∈support (WordSecurity.trace h (witnessed g hi a Q)))
    (q : Query) : q∈z.2 ↔ q∈liveCredit z.1 := by
  rw [witnessed_trace,support_map] at ran
  obtain ⟨out,hout,rfl⟩:=ran
  exact List.mem_append.trans (or_iff_right_of_imp (fun hx=>residual_sub g hi h a Q out hout hx))

theorem witnessed_law (g : Table Site) (hi : SparseBlindGame.HighTable Site) (h : Hash)
    (a : Adversary Images.sizes) (Q : Nat) :
    Prod.fst <$> WordSecurity.trace h (witnessed g hi a Q)=live g hi h a Q := by
  rw [witnessed_trace,Functor.map_map]
  exact (WordSecurity.forget_trace h _).trans (program_fixed g hi h a Q)

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.witnessed_mem
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.witnessed_law
