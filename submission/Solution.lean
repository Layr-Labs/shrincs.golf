import ShrincsGolfCandidate.V3.Compact2941.Honest
import ShrincsGolfCandidate.V3.Selective2940HonestWire
import ShrincsGolfCandidate.V3.Compact2941.VerifyStart
import ShrincsGolfCandidate.V3.Compact2941.PhysicalSecurity
import ShrincsGolfCandidate.V3.Compact2941.Lifetime
import ShrincsGolfCandidate.V3.Compact2941.SignQueryBounds
import ShrincsGolfCandidate.V3.Compact2941.VerifyQueries
import ShrincsGolfCandidate.V3.Budgets

namespace ShrincsGolf.Challenge
open ShrincsGolfCandidate.V3
open ShrincsGolfCandidate.V3.Compact2941
set_option maxRecDepth 65000
set_option maxHeartbeats 1500000

def submission : Submission := SaltImages.submission
theorem signature_bytes : submission.sizes.signature=2939 := rfl
theorem layout_offsets : submission.layout={message:=48,secretKey:=0,publicKey:=32,signature:=128} := rfl
theorem algorithm_bytes : (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 10380 := Images.algorithm_bytes

private theorem queries : ∀ p (x : Input submission.sizes p), Spec.AllQueriesBounded (submission.run p x) := by
  intro p x
  cases p with
  | keygen => exact KeygenRefinement.keygen_queries_bounded x
  | sign => exact SignQueryBounds.sign_queries_bounded x
  | verify => exact VerifyQueries.verify_queries_bounded x

private theorem succeeds (h : Hash) (sk : SecretKey) (m : Message) (s : Spec.Sig)
    (given : Spec.v3SignStructF h sk m=some s) (fit : CompactLifetime.Fits s) :
    (evalWithAnswerFn h (submission.honest sk m)).success=true := by
  obtain ⟨b,encoded,accept⟩:=Honest.receipt h sk m s given fit
  have sg := (Compact2941.SignRefinement.sign_output h sk m).trans encoded
  have vr := (Compact2941.VerifyRun.summary VerifierPrelude.wireStart h m (Spec.v3KeygenF h sk) b).1
  rw [accept] at vr
  exact Honest.honestSuccess submission h sk m (Spec.v3KeygenF h sk) b (KeygenRefinement.keygen_output h sk) sg vr

theorem certificate : Certificate submission 587800 where
  admission := SaltImages.admission
  completeness := CompactLifetime.completeness submission queries succeeds
  compressionBudgets := Budgets.compact_compressionBudgets submission KeygenRefinement.keygen_output
    KeygenRefinement.keygen_compressions Compact2941.SignRefinement.sign_compressions queries
  verificationCycles := by intro h x;exact (Compact2941.VerifyRun.summary VerifierPrelude.wireStart h x.1 x.2.1 x.2.2).2.1
  verificationCycleLimit := by decide
  verificationCompressionLimit := by
    intro h input
    obtain ⟨m,pk,b⟩:=input
    have hc := (Compact2941.VerifyRun.summary VerifierPrelude.wireStart h m pk b).2.2
    change 5024*(evalWithAnswerFn h (SaltImages.submission.run .verify (m,pk,b))).compressions≤4121*2939
    omega
  security := PhysicalSecurity.secure VerifierPrelude.wireStart
  termination := by
    intro h p x
    cases p with
    | keygen => exact KeygenRefinement.keygen_cycles h x
    | sign => exact Compact2941.SignRefinement.sign_cycles h x.1 x.2
    | verify => exact lt_of_le_of_lt (Compact2941.VerifyRun.summary VerifierPrelude.wireStart h x.1 x.2.1 x.2.2).2.1 (by decide)

end ShrincsGolf.Challenge
#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate
