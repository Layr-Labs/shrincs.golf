import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignComplete
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyComplete
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenComplete
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointExperiment
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf V3 Requests PublicSign PublicVerify

/-- The submitted programs compute the specification on the transmitted wire. -/
theorem native : NativeSigningVerification where
  keyResult h sk := (KeygenComplete.publicSummary h sk).1
  keyCalls h sk := ge_of_eq (KeygenComplete.publicSummary h sk).2.2.1
  signResult h sk m := (SignComplete.publicRole h sk m).1
  signCalls h sk m := ge_of_eq (SignComplete.publicRole h sk m).2.2.2
  verifyResult h m pk s := (VerifyComplete.publicSummary h m pk s).1
  verifyCalls h m pk s := ge_of_eq (VerifyComplete.publicSummary h m pk s).2.2.1

theorem nativeRefines (h : Hash) : SecTransfer.EntryRefines h Images.publicSubmission (publicEntries h) :=
  native_entries native h

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.native
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.nativeRefines
