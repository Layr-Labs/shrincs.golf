import ShrincsGolfCandidate.Bgs4.Machine.WidthImages
import ShrincsGolfCandidate.Bgs4.Machine.WidthKeygen
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthProject
open ShrincsGolf OracleComp OracleSpec Riscv Scheme Security.FiniteTable
set_option maxRecDepth 18000
theorem joined_keygen_image : WidthImages.submission.image .keygen=image := rfl
theorem joined_keygen (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (WidthImages.submission.run .keygen sk)).output=evalWithAnswerFn h (WidthProjected.keygen sk) ∧
    (evalWithAnswerFn h (WidthImages.submission.run .keygen sk)).cycles<CYCLE_LIMIT ∧
    (evalWithAnswerFn h (WidthImages.submission.run .keygen sk)).compressions=388607 ∧
    calls h (WidthImages.submission.run .keygen sk)=387327 :=
  submission_fields WidthImages.submission joined_keygen_image rfl h sk
#print axioms joined_keygen
end ShrincsGolfCandidate.Bgs4.Machine.WidthProject
