import ShrincsGolfCandidate.S2795.Sheet
import ShrincsGolfCandidate.S2795.PathLink
import ShrincsGolfCandidate.S2795.PathC0
import ShrincsGolfCandidate.S2795.PathCA9
import ShrincsGolfCandidate.S2795.PathCB9
import ShrincsGolfCandidate.S2795.PathCA10
import ShrincsGolfCandidate.S2795.PathCB10
import ShrincsGolfCandidate.S2795.PathCA11
import ShrincsGolfCandidate.S2795.PathCB11
import ShrincsGolfCandidate.S2795.PathCA12
import ShrincsGolfCandidate.S2795.PathCB12
import ShrincsGolfCandidate.S2795.PathCA13
import ShrincsGolfCandidate.S2795.PathCB13
import ShrincsGolfCandidate.S2795.PathCA14
import ShrincsGolfCandidate.S2795.PathCB14
import ShrincsGolfCandidate.S2795.PathCA15
import ShrincsGolfCandidate.S2795.PathCB15
import ShrincsGolfCandidate.S2795.PathCA16
import ShrincsGolfCandidate.S2795.PathCB16
import ShrincsGolfCandidate.S2795.PathCA17
import ShrincsGolfCandidate.S2795.PathCB17
import ShrincsGolfCandidate.S2795.PathCA18
import ShrincsGolfCandidate.S2795.PathCB18
import ShrincsGolfCandidate.S2795.PathCA19
import ShrincsGolfCandidate.S2795.PathCB19
import ShrincsGolfCandidate.S2795.PathCA20
import ShrincsGolfCandidate.S2795.PathCB20
import ShrincsGolfCandidate.S2795.PathCA21
import ShrincsGolfCandidate.S2795.PathCB21
import ShrincsGolfCandidate.S2795.PathCA22
import ShrincsGolfCandidate.S2795.PathCB22
import ShrincsGolfCandidate.S2795.PathCA23
import ShrincsGolfCandidate.S2795.PathCB23
import ShrincsGolfCandidate.S2795.PathCA24
import ShrincsGolfCandidate.S2795.PathCB24
import ShrincsGolfCandidate.S2795.PathCA25
import ShrincsGolfCandidate.S2795.PathCB25
import ShrincsGolfCandidate.S2795.PathCA26
import ShrincsGolfCandidate.S2795.PathCB26
import ShrincsGolfCandidate.S2795.PathCA27
import ShrincsGolfCandidate.S2795.PathCB27
import ShrincsGolfCandidate.S2795.PathCA28
import ShrincsGolfCandidate.S2795.PathCB28
set_option debug.skipKernelTC true
/-! # The path tables (`PathAll.lean`): `table_path_proof` is `table_path` of `Security.lean`. -/
namespace P512F
open P512E (mA mB Ld)
open ShrincsGolfCandidate.S2795
/-- All loads, from the certificates `PathC*.lean`. -/
theorem all28 : ∀ q ≤ 28, PathLe 16 q (Sheet.at2 Sheet.Hc 0 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 0 q / 2 ^ 165) ∧ PathLe 32 q (Sheet.at2 Sheet.Hc 1 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 1 q / 2 ^ 165) ∧
    PathLe 64 q (Sheet.at2 Sheet.Hc 2 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 2 q / 2 ^ 165) := by
  intro q hq
  interval_cases q
  · exact path3 P512E.ldA0 P512E.ldB0
  · exact path3 P512E.ldA1 P512E.ldB1
  · exact path3 P512E.ldA2 P512E.ldB2
  · exact path3 P512E.ldA3 P512E.ldB3
  · exact path3 P512E.ldA4 P512E.ldB4
  · exact path3 P512E.ldA5 P512E.ldB5
  · exact path3 P512E.ldA6 P512E.ldB6
  · exact path3 P512E.ldA7 P512E.ldB7
  · exact path3 P512E.ldA8 P512E.ldB8
  · exact path3 P512E.ldA9 P512E.ldB9
  · exact path3 P512E.ldA10 P512E.ldB10
  · exact path3 P512E.ldA11 P512E.ldB11
  · exact path3 P512E.ldA12 P512E.ldB12
  · exact path3 P512E.ldA13 P512E.ldB13
  · exact path3 P512E.ldA14 P512E.ldB14
  · exact path3 P512E.ldA15 P512E.ldB15
  · exact path3 P512E.ldA16 P512E.ldB16
  · exact path3 P512E.ldA17 P512E.ldB17
  · exact path3 P512E.ldA18 P512E.ldB18
  · exact path3 P512E.ldA19 P512E.ldB19
  · exact path3 P512E.ldA20 P512E.ldB20
  · exact path3 P512E.ldA21 P512E.ldB21
  · exact path3 P512E.ldA22 P512E.ldB22
  · exact path3 P512E.ldA23 P512E.ldB23
  · exact path3 P512E.ldA24 P512E.ldB24
  · exact path3 P512E.ldA25 P512E.ldB25
  · exact path3 P512E.ldA26 P512E.ldB26
  · exact path3 P512E.ldA27 P512E.ldB27
  · exact path3 P512E.ldA28 P512E.ldB28
theorem table_path_proof : (∀ q ≤ 28, PathLe 16 q (Sheet.at2 Sheet.Hc 0 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 0 q / 2 ^ 165)) ∧
    (∀ q ≤ 28, PathLe 32 q (Sheet.at2 Sheet.Hc 1 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 1 q / 2 ^ 165)) ∧
    ∀ q ≤ 28, PathLe 64 q (Sheet.at2 Sheet.Hc 2 q / 2 ^ 140) (Sheet.at2 Sheet.Lc 2 q / 2 ^ 165) :=
  ⟨fun q hq => (all28 q hq).1, fun q hq => (all28 q hq).2.1, fun q hq => (all28 q hq).2.2⟩
end P512F
