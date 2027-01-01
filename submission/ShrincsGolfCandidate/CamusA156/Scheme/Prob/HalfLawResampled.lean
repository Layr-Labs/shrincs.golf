-- SPDX-License-Identifier: Apache-2.0
import VCVio.EvalDist.Expectation
import VCVio.OracleComp.Constructions.SampleableType
set_option autoImplicit false
section
noncomputable section
namespace A156.HalfLaw.Resampled
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
theorem equal_averages {T : Type} {p q : ProbComp T} (h : 𝒮[p] = 𝒮[q])
    (f : T→ ℝ≥0∞) : expectedValue p f=expectedValue q f:=by
  refine expectedValue_congr (fun x => ?_) f
  rw [← probOutput_evalSPMF,h,probOutput_evalSPMF]
end A156.HalfLaw.Resampled
end
end
