import ShrincsGolfCandidate.M167_2832.OccLocalDataL0a

/-! # `M167_2832` `0` `2^160` Local-Table Soundness Certificate — Part B (`v = 2..6`) -/

namespace ShrincsGolfCandidate.M167_2832.OccLocalDataL

theorem locGL160_cert_0b :
    (List.range 5).all (fun k =>
      let v := 2 + k
      (List.range (7 - v)).all fun o =>
        (List.range (ZC + 1)).all fun u =>
          decide (locGLNum true v o u * (UNIT : Int) ≤
            (locGL160 true v o u : Int) * (locGLDen true v o u : Int))) = true := by
  decide +kernel

end ShrincsGolfCandidate.M167_2832.OccLocalDataL
