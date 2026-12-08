import ShrincsGolfCandidate.M167_2832.OccLocalDataLMb
import ShrincsGolfCandidate.M167_2832.OccLocalDataLMa

/-! # `M167_2832` `M` `2^160` Local-Table Soundness Certificate (`OccLocalDataLM.lean`) -/

namespace ShrincsGolfCandidate.M167_2832.OccLocalDataL

/-- Exact cross-multiplied soundness of `locMArr160` (`728` cells). -/
theorem locGL160_cert_M :
    (List.range 7).all (fun v =>
      (List.range (7 - v)).all fun o =>
        (List.range (ZC + 1)).all fun u =>
          decide (locGLNum false v o u * (UNIT : Int) ≤
            (locGL160 false v o u : Int) * (locGLDen false v o u : Int))) = true := by
  rw [List.all_eq_true]
  intro v hv
  have hvlt : v < 7 := List.mem_range.mp hv
  by_cases h2 : v < 2
  · exact List.all_eq_true.mp locGL160_cert_Ma v (List.mem_range.mpr h2)
  · have h5 := List.all_eq_true.mp locGL160_cert_Mb (v - 2) (List.mem_range.mpr (by omega))
    simpa [show 2 + (v - 2) = v by omega] using h5

end ShrincsGolfCandidate.M167_2832.OccLocalDataL
