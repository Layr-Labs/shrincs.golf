import ShrincsGolfCandidate.Match.CodeWSheet
import ShrincsGolfCandidate.Match.CodeWTP
import ShrincsGolfCandidate.Match.CodeWP0
import ShrincsGolfCandidate.Match.CodeWP1
import ShrincsGolfCandidate.Match.CodeWP17a
import ShrincsGolfCandidate.Match.CodeWP17b
import ShrincsGolfCandidate.Match.CodeWP19a
import ShrincsGolfCandidate.Match.CodeWP19b
import ShrincsGolfCandidate.Match.CodeWP21a
import ShrincsGolfCandidate.Match.CodeWP21b
import ShrincsGolfCandidate.Match.CodeWP22a
import ShrincsGolfCandidate.Match.CodeWP22b
import ShrincsGolfCandidate.Match.CodeWP23a
import ShrincsGolfCandidate.Match.CodeWP23b
import ShrincsGolfCandidate.Match.CodeWP24a
import ShrincsGolfCandidate.Match.CodeWP24b
import ShrincsGolfCandidate.Match.CodeWP25a
import ShrincsGolfCandidate.Match.CodeWP25b
import ShrincsGolfCandidate.Match.CodeWP26a
import ShrincsGolfCandidate.Match.CodeWP26b
import ShrincsGolfCandidate.Match.CodeWP27a
import ShrincsGolfCandidate.Match.CodeWP27b
import ShrincsGolfCandidate.Match.CodeWP28a
import ShrincsGolfCandidate.Match.CodeWP28b
/-! # The path tables (`CodeWPathAll.lean`): weighted middle code. -/
namespace PWF
open PWE (mA mB Ld)
open ShrincsGolfCandidate.CodeW
/-- All loads, from the certificates `CodeWP*.lean`. -/
theorem all28 : ∀ q ≤ 28, PathLe 16 q (Sheet.at2 Sheet.Hc 0 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 0 q / 2 ^ 165) ∧ PathLe 32 q (Sheet.at2 Sheet.Hc 1 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 1 q / 2 ^ 165) ∧
    PathLe 64 q (Sheet.at2 Sheet.Hc 2 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 2 q / 2 ^ 165) := by
  intro q hq
  interval_cases q
  · exact path3 PWE.ldA0 PWE.ldB0
  · exact path3 PWE.ldA1 PWE.ldB1
  · exact path3 PWE.ldA2 PWE.ldB2
  · exact path3 PWE.ldA3 PWE.ldB3
  · exact path3 PWE.ldA4 PWE.ldB4
  · exact path3 PWE.ldA5 PWE.ldB5
  · exact path3 PWE.ldA6 PWE.ldB6
  · exact path3 PWE.ldA7 PWE.ldB7
  · exact path3 PWE.ldA8 PWE.ldB8
  · exact path3 PWE.ldA9 PWE.ldB9
  · exact path3 PWE.ldA10 PWE.ldB10
  · exact path3 PWE.ldA11 PWE.ldB11
  · exact path3 PWE.ldA12 PWE.ldB12
  · exact path3 PWE.ldA13 PWE.ldB13
  · exact path3 PWE.ldA14 PWE.ldB14
  · exact path3 PWE.ldA15 PWE.ldB15
  · exact path3 PWE.ldA16 PWE.ldB16
  · exact path3 PWE.ldA17 PWE.ldB17
  · exact path3 PWE.ldA18 PWE.ldB18
  · exact path3 PWE.ldA19 PWE.ldB19
  · exact path3 PWE.ldA20 PWE.ldB20
  · exact path3 PWE.ldA21 PWE.ldB21
  · exact path3 PWE.ldA22 PWE.ldB22
  · exact path3 PWE.ldA23 PWE.ldB23
  · exact path3 PWE.ldA24 PWE.ldB24
  · exact path3 PWE.ldA25 PWE.ldB25
  · exact path3 PWE.ldA26 PWE.ldB26
  · exact path3 PWE.ldA27 PWE.ldB27
  · exact path3 PWE.ldA28 PWE.ldB28
theorem table_path_proof : (∀ q ≤ 28, PathLe 16 q (Sheet.at2 Sheet.Hc 0 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 0 q / 2 ^ 165)) ∧
    (∀ q ≤ 28, PathLe 32 q (Sheet.at2 Sheet.Hc 1 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 1 q / 2 ^ 165)) ∧
    ∀ q ≤ 28, PathLe 64 q (Sheet.at2 Sheet.Hc 2 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 2 q / 2 ^ 165) :=
  ⟨fun q hq => (all28 q hq).1, fun q hq => (all28 q hq).2.1, fun q hq => (all28 q hq).2.2⟩
end PWF
