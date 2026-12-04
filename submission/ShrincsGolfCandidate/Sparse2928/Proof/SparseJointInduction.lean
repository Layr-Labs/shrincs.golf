import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointHashComparison
namespace ShrincsGolfCandidate.Sparse2928.JointCoupling
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests JointSecurity JointIdeal
open JointFootprint (QueryCover)
open V3.SecPlanting (Words)
open scoped ENNReal
set_option maxHeartbeats 390000
set_option maxRecDepth 9000
variable {E : Finset Query}

/-- Each inductive step treats the actual requested message, including a repeated request. -/
def SigningStep (t : Tables E) : Prop := ∀ {α : Type} (Q : Nat) (P : α→GameLog→Prop) (event : Outcome α→Prop),
  Includes t event → ∀ (m : Message) (k : Option Wire.Signature→OracleComp Play α),
  (∀ y,Comparison t Q P event (k y)) → Comparison t Q P event (Play.query (.inr m) >>= k)

def Weak {α : Type} (t : Tables E) (P : α→GameLog→Prop) (z : Outcome α) :=
  Sticky.Hit t.key z.1.1.2 (z.1.2,z.2) ∨ ∃ x,z.1.1.1=some x ∧ P x z.1.1.2.log

theorem compare_bind {α β : Type} (t : Tables E) (signing : SigningStep t) (Q : Nat)
    (P : β→GameLog→Prop) (event : Outcome β→Prop) (allBad : Includes t event)
    (p : OracleComp Play α) (f : α→OracleComp Play β)
    (tail : ∀x,QueryCover E (f x) → Comparison t Q P event (f x))
    (cover : QueryCover E (p >>= f)) : Comparison t Q P event (p >>= f) := by
  induction p using OracleComp.inductionOn with
  | pure x=>rw [pure_bind] at cover ⊢;exact tail x cover
  | query_bind q k ih=>
    rw [bind_assoc] at cover ⊢
    rw [QueryCover,construct_query_bind] at cover
    have step:=fun x=>ih x (cover.2 x)
    rcases q with (⟨coin|hash⟩|m)
    · exact compare_coin t Q P event coin _ step
    · exact compare_hash t Q P event allBad hash _ step cover.1
    · exact signing Q P event allBad m _ step

theorem weak_pure {α : Type} (t : Tables E) (Q : Nat) (P : α→GameLog→Prop) (x : α) :
    Comparison t Q P (Weak t P) (pure x) := by
  classical
  intro memo d u s tr _ _
  simp only [eager,idealRun,construct_pure,exec,play,JointForward.run_pure,probEvent_bind_eq_expectedValue,
    SecCoverage.mean_const,probEvent_pure]
  split
  · rename_i win
    rw [if_pos (show Weak t P _ from Or.inr ⟨x,rfl,win.2.2⟩)]
  · exact zero_le

theorem weak_comparison {α : Type} (t : Tables E) (signing : SigningStep t) (Q : Nat)
    (P : α→GameLog→Prop) (p : OracleComp Play α) (cover : QueryCover E p) :
    Comparison t Q P (Weak t P) p := by
  have bound:=compare_bind t signing Q P (Weak t P) (fun z h=>Or.inl h) p pure
    (fun x _=>weak_pure t Q P x) (by simpa only [bind_pure] using cover)
  simpa only [bind_pure] using bound

end ShrincsGolfCandidate.Sparse2928.JointCoupling
#print axioms ShrincsGolfCandidate.Sparse2928.JointCoupling.compare_bind
#print axioms ShrincsGolfCandidate.Sparse2928.JointCoupling.weak_comparison
