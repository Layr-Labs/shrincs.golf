import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointIdealBase
namespace ShrincsGolfCandidate.Sparse2928.JointIdeal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3 V3.Requests V3.Spec JointSecurity PublicSign PublicVerify
open V3.SecTransfer (calls)
open scoped ENNReal
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
set_option exponentiation.threshold 520
attribute [local irreducible] PublicSign.sign PublicVerify.verify PublicKeygen.keygen
open private specHandlers from ShrincsGolfCandidate.V3.SecTransfer
theorem idealScore (h : Hash) (sk : SecretKey) (a : V3Adversary) (pk : PublicKey) (cost : Nat) :
    (winningScore ∘ score) <$> idealRun h sk (proposal a pk) cost [] [] =
      (idealRun h sk (a pk) cost [] [] >>= fun z=>verifyScore h pk z.1 z.2.1 z.2.2.1.reverse) := by
  rw [proposal,idealRun_bind,map_bind]
  apply bind_congr
  rintro ⟨none|f,u,log,trace⟩
  · simp only [idealRun,construct_pure,map_pure,verifyScore]
    simp [winningScore,score,Won]
  · rw [idealRun_bind,idealRun_hash,pure_bind]
    simp only [idealRun,construct_pure,map_pure,Function.comp_def,verifyScore]
    apply congrArg (pure : Bool × Nat → ProbComp (Bool × Nat))
    apply congrArg winningScore
    exact (score_valid f (run h (verify f.message pk f.signature)) _ log _).symm

end ShrincsGolfCandidate.Sparse2928.JointIdeal
#print axioms ShrincsGolfCandidate.Sparse2928.JointIdeal.idealScore
