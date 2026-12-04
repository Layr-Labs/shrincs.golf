import ShrincsGolfCandidate.BigRung.Image.Admission
namespace ShrincsGolfCandidate.BigRung.Image
open ShrincsGolf
def groupedSubmission : Submission := ⟨⟨3307⟩, layout, image⟩
set_option maxRecDepth 10000 in
theorem groupedAdmission : groupedSubmission.Admission := by
  refine ⟨by decide, ?_⟩
  intro p
  cases p <;> decide +kernel
end ShrincsGolfCandidate.BigRung.Image
