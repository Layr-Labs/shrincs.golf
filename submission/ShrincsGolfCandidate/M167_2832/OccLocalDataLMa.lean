import ShrincsGolfCandidate.M167_2832.OccLocalDataL0

/-! # `M167_2832` `M` `2^160` Local-Table Soundness Certificate — Part A (`v = 0..1`) -/

namespace ShrincsGolfCandidate.M167_2832.OccLocalDataL

theorem locGL160_cert_Ma :
    (List.range 2).all (fun v =>
      (List.range (7 - v)).all fun o =>
        (List.range (ZC + 1)).all fun u =>
          decide (locGLNum false v o u * (UNIT : Int) ≤
            (locGL160 false v o u : Int) * (locGLDen false v o u : Int))) = true := by
  decide +kernel

end ShrincsGolfCandidate.M167_2832.OccLocalDataL
