import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointIdealBase
namespace ShrincsGolfCandidate.Sparse2928.JointCoupling
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests JointSecurity JointIdeal
open scoped ENNReal
set_option maxHeartbeats 300000

private def addCost {α : Type} (d : Nat) (z : α × Nat × GameLog × List Query) : α × Nat × GameLog × List Query :=
  (z.1,z.2.1+d,z.2.2)

theorem ideal_shift {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (u d : Nat) (log : GameLog) (tr : List Query) :
    idealRun h sk p (u+d) log tr = addCost d <$> idealRun h sk p u log tr := by
  induction p using OracleComp.inductionOn generalizing u log tr with
  | pure x=>simp only [idealRun,construct_pure,map_pure];rfl
  | query_bind q k ih=>
    simp only [idealRun,construct_query_bind,map_bind]
    apply bind_congr
    intro y
    rw [Nat.add_right_comm u d (idealCost h sk q)]
    exact ih y _ _ _

theorem ideal_cost_antitone {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (u v Q : Nat) (log : GameLog) (tr : List Query) (P : α → GameLog → Prop) (le : u≤v) :
    Pr[CutWin P Q | idealRun h sk p v log tr] ≤ Pr[CutWin P Q | idealRun h sk p u log tr] := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le le
  rw [ideal_shift h sk p u d,probEvent_map]
  apply probEvent_mono
  intro z _ win
  exact ⟨(Nat.le_add_right _ _).trans win.1,win.2⟩

end ShrincsGolfCandidate.Sparse2928.JointCoupling
#print axioms ShrincsGolfCandidate.Sparse2928.JointCoupling.ideal_cost_antitone
