import ShrincsGolfCandidate.BigRung.GroupedSpec
import ShrincsGolfCandidate.BigRung.Image.GroupedImages
import ShrincsGolfCandidate.BigRung.Skeleton.Trace

namespace ShrincsGolfCandidate.BigRung.GroupedCertificate
open ShrincsGolf

abbrev submission := Image.groupedSubmission

/-- The public ABI output and the complete, ordered oracle trace for each image. -/
structure ProgramFacts (p : Program) : Prop where
  output : ∀ (h : Hash) (x : Input submission.sizes p),
    (evalWithAnswerFn h (submission.run p x)).output = evalWithAnswerFn h (GroupedSpec.programs p x)
  trace : ∀ (h : Hash) (x : Input submission.sizes p),
    Skeleton.queryTrace h (submission.run p x) = Skeleton.queryTrace h (GroupedSpec.programs p x)
  termination : ∀ (h : Hash) (x : Input submission.sizes p),
    (evalWithAnswerFn h (submission.run p x)).cycles < CYCLE_LIMIT

structure VerifierFacts : Prop extends ProgramFacts .verify where
  cycles : submission.VerificationCycles 661600

theorem verifierFacts_of
    (output : ∀ (h : Hash) (x : Input submission.sizes .verify),
      (evalWithAnswerFn h (submission.run .verify x)).output = evalWithAnswerFn h (GroupedSpec.programs .verify x))
    (trace : ∀ (h : Hash) (x : Input submission.sizes .verify),
      Skeleton.queryTrace h (submission.run .verify x) = Skeleton.queryTrace h (GroupedSpec.programs .verify x))
    (cycles : submission.VerificationCycles 661600) : VerifierFacts where
  output := output
  trace := trace
  termination h x := lt_of_le_of_lt (cycles h x) (by decide)
  cycles := cycles

theorem signature_bytes : submission.sizes.signature = 3308 := rfl
set_option maxRecDepth 10000 in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 8384 := Image.algorithm_bytes
theorem layout_offsets : submission.layout =
    { message := 0, secretKey := 32, publicKey := 64, signature := 2048 } := rfl

end ShrincsGolfCandidate.BigRung.GroupedCertificate
