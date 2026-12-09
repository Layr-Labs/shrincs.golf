import ShrincsGolfCandidate.S2795.Reduction
import ShrincsGolfCandidate.S2795.Budgets

/-!
# Certificate for any machine code that refines the ideal scheme (`Certificate.lean`)

Interface of the three programs: same outputs (`OutputRefines`), same compressions (`CompRefines`), at least as many hash calls
(`CallsDom`), admission, termination, and at most 557,800 verification cycles.
-/

namespace ShrincsGolfCandidate.S2795

open ShrincsGolf
open ShrincsGolfCandidate.S2795.Budgets ShrincsGolfCandidate.S2795.Transfer

set_option maxRecDepth 65536 in
theorem certificate_of_machine {layout : Layout} {image : Program → Riscv.Image} {C : Nat}
    (hadm : (sub95 layout image).Admission) (href : OutputRefines layout image) (hcomp : CompRefines layout image)
    (hcalls : CallsDom layout image) (hcyc : (sub95 layout image).VerificationCycles C) (hclim : C ≤ 557800)
    (hterm : (sub95 layout image).Termination) : ShrincsGolf.Certificate (sub95 layout image) C where
  admission := hadm
  completeness := submission_completeness href
  compressionBudgets := submission_compressionBudgets href hcomp
  verificationCycles := hcyc
  verificationCycleLimit := hclim
  verificationCompressionLimit := submission_verificationCompressionLimit hcomp
  security := submission_security_of_ideal layout image Security.ideal_secure href hcalls
  termination := hterm

end ShrincsGolfCandidate.S2795
