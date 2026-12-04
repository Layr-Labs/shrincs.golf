import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignFixedBound
import ShrincsGolfCandidate.Sparse2928.Proof.SparseCachePackage
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenComplete
namespace ShrincsGolfCandidate.Sparse2928.NativePackage
open ShrincsGolf V3 PublicSign PublicVerify
open _root_.Sparse2928.CacheBounds
set_option maxHeartbeats 750000
set_option maxRecDepth 12000

def VerifierRole:Prop:=∀(h:Hash)(m:Message)(pk:PublicKey)(sig:Wire.Signature),
  (run h (Images.submission.run .verify (m,pk,sig))).output=run h (PublicVerify.verify m pk sig)
def VerifierBound:Prop:=∀(m:Message)(pk:PublicKey)(sig:Wire.Signature),Fixed (Images.submission.run .verify (m,pk,sig))

theorem refined (forest:SignMaster.Bottom)(vr:VerifierRole)(bound:VerifierBound):
    PublicSign.CachePackage.EntryRefinement Images.layout Images.submission.image:=by
  constructor
  · intro p i;cases p with
    | keygen=>exact all_fixed (KeygenComplete.bounded i)
    | sign=>exact SignMaster.bounded_of forest i.1 i.2
    | verify=>exact bound i.1 i.2.1 i.2.2
  · intro h sk;exact (KeygenComplete.summary h sk).1
  · intro h sk m;exact (SignMaster.role_of forest h sk m).1
  · exact vr
  · intro h sk;exact Nat.le_of_eq (KeygenComplete.summary h sk).2.1
  · intro h sk m;exact Nat.le_of_eq (SignMaster.role_of forest h sk m).2.1

theorem completeness (forest:SignMaster.Bottom)(vr:VerifierRole)(bound:VerifierBound):Images.submission.Completeness:=
  PublicSign.CachePackage.entry_completeness Images.layout Images.submission.image (refined forest vr bound)
theorem compressionBudgets (forest:SignMaster.Bottom)(vr:VerifierRole)(bound:VerifierBound):Images.submission.CompressionBudgets:=
  PublicSign.CachePackage.entry_compressions Images.layout Images.submission.image (refined forest vr bound)
end ShrincsGolfCandidate.Sparse2928.NativePackage
#print axioms ShrincsGolfCandidate.Sparse2928.NativePackage.completeness
#print axioms ShrincsGolfCandidate.Sparse2928.NativePackage.compressionBudgets
