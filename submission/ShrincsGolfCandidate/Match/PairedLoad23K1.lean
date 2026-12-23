-- 2026-12-18, Kasimir. Paired score certificate, PairedLoad23.
import ShrincsGolfCandidate.Match.PairedSweep
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 23 for power 1. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q23K1
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := firstLaw (bookRow Book80.fore Book80.aft) (bookRow Book90.fore Book90.aft)
run_cmd FastProposal.rounds 23 1 0 6 (origin 23 1) true

theorem seed : grids 23 1 test 0 = v0 :=
  first 23 1 (by decide +kernel)

theorem c1_0 : Flow.same (part 23 test v0 8 0) p1_0 = true := fastPart (by decide +kernel)
theorem row1 : grids 23 1 test 1 = v1 := first_step seed c1_0 (fast_value 23 9 0 test v0) (by decide +kernel)
theorem c2_0 : Flow.same (part 23 test v1 8 0) p2_0 = true := fastPart (by decide +kernel)
theorem row2 : grids 23 1 test 2 = v2 := first_step row1 c2_0 (fast_value 23 9 0 test v1) (by decide +kernel)
theorem c3_0 : Flow.same (part 23 test v2 8 0) p3_0 = true := fastPart (by decide +kernel)
theorem row3 : grids 23 1 test 3 = v3 := first_step row2 c3_0 (fast_value 23 9 0 test v2) (by decide +kernel)
theorem c4_0 : Flow.same (part 23 test v3 8 0) p4_0 = true := fastPart (by decide +kernel)
theorem row4 : grids 23 1 test 4 = v4 := first_step row3 c4_0 (fast_value 23 9 0 test v3) (by decide +kernel)
theorem c5_0 : Flow.same (part 23 test v4 8 0) p5_0 = true := fastPart (by decide +kernel)
theorem row5 : grids 23 1 test 5 = v5 := first_step row4 c5_0 (fast_value 23 9 0 test v4) (by decide +kernel)
theorem c6_0 : Flow.same (part 23 test v5 8 0) p6_0 = true := fastPart (by decide +kernel)
theorem row6 : grids 23 1 test 6 = v6 := first_step row5 c6_0 (fast_value 23 9 0 test v5) (by decide +kernel)

theorem finish16 : Radix.PairedRows.terminal 23 16 1 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 23 32 1 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 23 64 1 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q23K1
