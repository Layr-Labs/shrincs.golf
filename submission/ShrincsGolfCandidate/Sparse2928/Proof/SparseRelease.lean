import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignComplete

namespace ShrincsGolfCandidate.Sparse2928.Release
open ShrincsGolf V3

theorem verificationCycles : Images.submission.VerificationCycles 419435 := by
  rintro h ⟨m,pk,w⟩
  exact (VerifyComplete.summary h m pk w).2.2.2.1

theorem verificationCompressionLimit : Images.submission.VerificationCompressionLimit := by
  rintro h ⟨m,pk,w⟩
  exact (Nat.mul_le_mul_left _ (VerifyComplete.summary h m pk w).2.2.2.2).trans Images.verify_block_ceiling

theorem termination : Images.submission.Termination := by
  intro h p
  cases p with
  | keygen =>
    intro sk
    exact lt_of_le_of_lt (KeygenComplete.summary h sk).2.2.2 (by decide : 66200001 < CYCLE_LIMIT)
  | sign =>
    rintro ⟨sk,m⟩
    exact (SignComplete.role h sk m).2.2.1
  | verify =>
    intro i
    exact lt_of_le_of_lt (verificationCycles h i) (by decide : 419435 < CYCLE_LIMIT)

theorem certificate (security : Images.submission.Security) : Certificate Images.submission 419435 :=
  ⟨Images.admission, SignComplete.completeness, SignComplete.compressionBudgets, verificationCycles,
   by decide, verificationCompressionLimit, security, termination⟩

end ShrincsGolfCandidate.Sparse2928.Release
#print axioms ShrincsGolfCandidate.Sparse2928.Release.certificate
