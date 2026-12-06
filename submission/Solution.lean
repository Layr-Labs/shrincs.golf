import ShrincsGolf
import ShrincsGolfCandidate.Lib.FiniteTable
import ShrincsGolfCandidate.Cubic3S.Machine.Machine
import ShrincsGolfCandidate.Cubic3S.Budgets
import ShrincsGolfCandidate.Cubic3S.Security.Proj.IdealSecureFinal

namespace ShrincsGolf.Challenge

open ShrincsGolfCandidate.Cubic3S.Machine
open ShrincsGolfCandidate.Cubic3S.Machine.Images

def submission : ShrincsGolf.Submission := Images.submission

theorem signature_bytes : submission.sizes.signature = 2851 := rfl

theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 16, publicKey := 0, signature := 80 } := rfl

theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 13184 := by
  dsimp only [submission, Images.submission, Riscv.Image.byteSize,
    keygenImage, signImage, verifyImage]
  rw [List.length_nil, keygenCode_length, signCode_length, verifyCode_length, roData_length]

private theorem output_refines :
    ShrincsGolfCandidate.Cubic3S.Budgets.OutputRefines submission rfl := by
  intro h p inp
  change (evalWithAnswerFn h (Images.submission.run p inp)).output =
    Option.map id (evalWithAnswerFn h (ShrincsGolfCandidate.Cubic3S.Scheme.idealProgram p inp))
  rw [Option.map_id]
  exact machine_output_eq h p inp

theorem certificate : ShrincsGolf.Certificate submission 570200 where
  admission := submission_admission
  completeness :=
    ShrincsGolfCandidate.Cubic3S.Budgets.submission_completeness submission rfl output_refines
  compressionBudgets :=
    ShrincsGolfCandidate.Cubic3S.Budgets.submission_compressionBudgets
      submission rfl output_refines machine_compressions_eq
  verificationCycles := submission_verificationCycles
  verificationCycleLimit := submission_verificationCycleLimit
  verificationCompressionLimit := submission_verificationCompressionLimit
  security :=
    ShrincsGolfCandidate.Lib.FiniteTable.security_of_ideal
      ShrincsGolfCandidate.Cubic3S.Security.Proj.Final.ideal_secure_cubic3s
      machine_output_eq
      machine_calls_ge
  termination := submission_termination

end ShrincsGolf.Challenge
