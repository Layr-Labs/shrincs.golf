import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointLegalTests
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointResidualCredit
namespace ShrincsGolfCandidate.Sparse2928.Targets
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity JointCost
set_option maxRecDepth 7800
set_option maxHeartbeats 420000

def Registered (t : Targeted) := ∃ f,JointSecurity.registered t.1=some f ∧ t.2=Sum.inl (f.site,wideOutput t.1)

def allowed : (Blind Site).Domain → Prop
  | .inl _ => True
  | .inr t => Registered t

def outer : JointSpec.Domain → Prop
  | .inl _ => True
  | .inr b => allowed b

def Legal {ι α : Type} {spec : OracleSpec ι} (test : spec.Domain→Prop) (p : OracleComp spec α) : Prop :=
  OracleComp.construct (fun _=>True) (fun q _ rest=>test q ∧ ∀ v,rest v) p

theorem legal_bind {ι α β : Type} {spec : OracleSpec ι} {test : spec.Domain→Prop}
    (p : OracleComp spec α) (k : α→OracleComp spec β) (a : Legal test p) (b : ∀x,Legal test (k x)) :
    Legal test (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure x=>simpa only [pure_bind] using b x
  | query_bind q k ih=>rw [bind_assoc];exact ⟨a.1,fun y=>ih y (a.2 y)⟩

theorem legal_coin {α : Type} (p : ProbComp α) : Legal allowed (liftM p : OracleComp (Blind Site) α) := by
  induction p using OracleComp.inductionOn with
  | pure x=>rw [liftM_pure];trivial
  | query_bind q k ih=>rw [liftM_bind];exact ⟨True.intro,ih⟩

theorem erased {α : Type} (p : OracleComp JointSpec α) (d : SparseAdvance.State) (ok : Legal outer p) :
    Legal allowed (eraseTape p d) := by
  induction p using OracleComp.inductionOn generalizing d with
  | pure x=>trivial
  | query_bind q k ih=>
    rw [eraseTape,construct_query_bind]
    cases q with
    | inl t=>exact legal_bind _ _ (legal_coin _) (fun z=>ih z.1 z.2 (ok.2 z.1))
    | inr b=>exact ⟨ok.1,fun y=>ih y d (ok.2 y)⟩

theorem prior {α:Type} (p:OracleComp (Blind Site) α) (ok:Legal allowed p) :
    Legal outer (inBlind p) := by
  induction p using OracleComp.inductionOn with
  | pure x=>trivial
  | query_bind q k ih=>simp only [inBlind,simulateQ_bind,simulateQ_spec_query];exact ⟨ok.1,fun y=>ih y (ok.2 y)⟩

def addresses (q : (Blind Site).Domain) : List Query := (underlying q).toList

private theorem coinLog {α : Type} (p : ProbComp α) (qs : List Query) (P : α→List Query→Prop)
    (all : ∀ x,P x qs) : LogLaw addresses (liftM p : OracleComp (Blind Site) α) P qs := by
  induction p using OracleComp.inductionOn with
  | pure x=>simpa only [liftM_pure,log_pure] using all x
  | query_bind q k ih=>rw [liftM_bind];exact fun y=>ih y

theorem eraseLog {α : Type} (p : OracleComp JointSpec α) (d : SparseAdvance.State) (qs : List Query)
    (P : α→List Query→Prop) (ok : LogLaw residuals p P qs) :
    LogLaw addresses (eraseTape p d) (fun z l=>P z.1 l) qs := by
  induction p using OracleComp.inductionOn generalizing d qs with
  | pure x=>exact ok
  | query_bind q k ih=>
    rw [eraseTape,construct_query_bind]
    cases q with
    | inl t=>rw [log_bind];exact coinLog _ _ _ (fun z=>ih z.1 z.2 _ (ok z.1))
    | inr b=>exact fun y=>ih y d _ (ok y)

theorem logged {α : Type} (p : OracleComp (Blind Site) α) (paid : α→List Query) (qs : List Query)
    (ok : LogLaw addresses p (fun x u=>u⊆paid x) qs) (valid : Legal allowed p)
    (z : α × List Targeted) (ran : z∈support (book p)) :
    qs⊆paid z.1 ∧ ∀t∈z.2,t.1∈paid z.1 ∧ Registered t := by
  induction p using OracleComp.inductionOn generalizing qs z with
  | pure x=>
    simp only [book,construct_pure,mem_support_pure_iff] at ran
    subst z;exact ⟨ok,by simp⟩
  | query_bind q k ih=>
    simp only [book,construct_query_bind,mem_support_bind_iff,support_map] at ran
    obtain ⟨y,_,v,next,rfl⟩:=ran
    obtain ⟨inside,prior⟩:=ih y _ (ok y) (valid.2 y) v next
    cases q with
    | inl w=>
      exact ⟨fun _ hm=>inside (List.mem_append_right _ hm),prior⟩
    | inr t=>
      change t.1::qs⊆paid v.1 at inside
      refine ⟨fun _ hm=>inside (List.mem_cons_of_mem _ hm),?_⟩
      rintro w hw
      rcases List.mem_cons.mp hw with same|old
      · subst w;exact ⟨inside (List.mem_cons_self ..),valid.1⟩
      · exact prior w old

end ShrincsGolfCandidate.Sparse2928.Targets
#print axioms ShrincsGolfCandidate.Sparse2928.Targets.logged
