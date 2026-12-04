import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointLabelDraw
namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.BlindCore V3.SparseBlindGame JointSecurity
open scoped ENNReal
set_option maxRecDepth 7300
set_option maxHeartbeats 340000

private theorem swapMean {α β : Type} (p : ProbComp α) (q : ProbComp β) (f : α → β → ENNReal) :
    expectedValue p (fun x=>expectedValue q (f x)) =
      expectedValue q (fun y=>expectedValue p (fun x=>f x y)) := by
  unfold expectedValue
  simp only [←ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro b
  apply tsum_congr
  intro a
  ac_rfl

theorem input_average (E : Finset Query) (f : Table Site → HighTable Site → Hash → ENNReal) :
    expectedValue (sampleTables E) (fun x=>f (jointLow x.lower x.upper) (jointHigh x.lower x.upper)
      (WordSecurity.eager E x.ordinary)) =
      expectedValue ($ᵗ HighTable Site) (fun hi=>expectedValue ($ᵗ SecPlanting.Words E)
        (fun w=>expectedValue ($ᵗ Table Site) (fun g=>f g hi (WordSecurity.eager E w)))) := by
  let F (z : Table Site × HighTable Site) :=
    expectedValue ($ᵗ SecPlanting.Words E) (fun w=>f z.1 z.2 (WordSecurity.eager E w))
  have labels:=labels_independent (fun g hi=>pure (g,hi))
  have eq:=expectedValue_congr (evalSPMF_ext_iff.mp labels) F
  simp only [SecCoverage.mean_bind,SecCoverage.mean_pure] at eq
  simp only [sampleTables,SecCoverage.mean_bind,SecCoverage.mean_pure]
  refine eq.trans ?_
  rw [swapMean]
  apply expectedValue_congr_of_support
  intro hi _
  exact swapMean _ _ (fun g w=>f g hi (WordSecurity.eager E w))

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.input_average
