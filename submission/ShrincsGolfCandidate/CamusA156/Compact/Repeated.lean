-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Caller

/-! Identify repeated regions using exact instruction equality. -/
set_option autoImplicit false
set_option maxRecDepth 160000
set_option maxHeartbeats 12000000
namespace A156.Shrink.Witness
open A156.Sign

def prior (p : Page) : Code := p.lines.flatMap (Line.src summaries)

theorem repeatedFirst : prior part07 = prior part01 := by
  apply eq_of_beq
  decide +kernel

theorem repeatedBody : prior part09 = prior part03 := by
  apply eq_of_beq
  decide +kernel

end A156.Shrink.Witness
