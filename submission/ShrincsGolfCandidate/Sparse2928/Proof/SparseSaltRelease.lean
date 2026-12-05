/- The certificate of the submitted programs on the transmitted 2,926-byte signatures, assembled
   from the three program summaries, the public cache package and the security theorem. -/
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignComplete
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyComplete
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenComplete
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSaltPackage

namespace ShrincsGolfCandidate.Sparse2928.Release
open ShrincsGolf V3 PublicSign PublicVerify
open _root_.Sparse2928.CacheBounds

theorem refined : PublicSign.SaltPackage.EntryRefinement Images.layout Images.publicSubmission.image := by
  constructor
  · intro p i;cases p with
    | keygen=>exact all_fixed (KeygenComplete.publicBounded i)
    | sign=>exact SignComplete.publicBounded i.1 i.2
    | verify=>exact all_fixed (VerifyComplete.publicBounded i.1 i.2.1 i.2.2)
  · intro h sk;exact (KeygenComplete.publicSummary h sk).1
  · intro h sk m;exact (SignComplete.publicRole h sk m).1
  · intro h m pk w;exact (VerifyComplete.publicSummary h m pk w).1
  · intro h sk;exact Nat.le_of_eq (KeygenComplete.publicSummary h sk).2.1
  · intro h sk m;exact Nat.le_of_eq (SignComplete.publicRole h sk m).2.1

theorem completeness : Images.publicSubmission.Completeness :=
  PublicSign.SaltPackage.entry_completeness Images.layout Images.publicSubmission.image refined

theorem compressionBudgets : Images.publicSubmission.CompressionBudgets :=
  PublicSign.SaltPackage.entry_compressions Images.layout Images.publicSubmission.image refined

theorem verificationCycles : Images.publicSubmission.VerificationCycles 419450 := by
  rintro h ⟨m,pk,w⟩
  exact (VerifyComplete.publicSummary h m pk w).2.2.2.1

theorem verificationCompressionLimit : Images.publicSubmission.VerificationCompressionLimit := by
  rintro h ⟨m,pk,w⟩
  exact (Nat.mul_le_mul_left _ (VerifyComplete.publicSummary h m pk w).2.2.2.2).trans Images.public_block_ceiling

theorem termination : Images.publicSubmission.Termination := by
  intro h p
  cases p with
  | keygen =>
    intro sk
    exact lt_of_le_of_lt (KeygenComplete.publicSummary h sk).2.2.2 (by decide : 66200001 < CYCLE_LIMIT)
  | sign =>
    rintro ⟨sk,m⟩
    exact (SignComplete.publicRole h sk m).2.2.1
  | verify =>
    intro i
    exact lt_of_le_of_lt (verificationCycles h i) (by decide : 419450 < CYCLE_LIMIT)

theorem certificate (security : Images.publicSubmission.Security) : Certificate Images.publicSubmission 419450 :=
  ⟨Images.public_admission, completeness, compressionBudgets, verificationCycles,
   by decide, verificationCompressionLimit, security, termination⟩

end ShrincsGolfCandidate.Sparse2928.Release
#print axioms ShrincsGolfCandidate.Sparse2928.Release.certificate
