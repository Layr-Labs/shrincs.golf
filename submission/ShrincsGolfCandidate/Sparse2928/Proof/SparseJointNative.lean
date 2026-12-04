import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignComplete
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointExperiment
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf V3 Requests PublicSign PublicVerify

theorem native : NativeSigningVerification where
  signResult h sk m := (SignComplete.role h sk m).1
  signCalls h sk m := ge_of_eq (SignComplete.role h sk m).2.2.2
  verifyResult h m pk s := (VerifyComplete.summary h m pk s).1
  verifyCalls h m pk s := ge_of_eq (VerifyComplete.summary h m pk s).2.2.1

theorem nativeRefines (h : Hash) : SecTransfer.EntryRefines h Images.submission (entries h) :=
  native_entries native h

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.native
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.nativeRefines
