import ShrincsGolfCandidate.Match.PairedSweep
set_option debug.skipKernelTC true
-- 2026-12-18, Kasimir. Paired score certificate, PairedLoad26.
-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q26K1
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
noncomputable def test : Laws := firstLaw (bookRow Book80.fore Book80.aft) (bookRow Book90.fore Book90.aft)
run_cmd FastProposal.rounds 26 1 0 6 (origin 26 1) true
theorem seed : grids 26 1 test 0 = v0 :=
  first 26 1 (by decide +kernel)
theorem c1_0 : Flow.same (part 26 test v0 8 0) p1_0 = true := fastPart (by decide +kernel)
theorem row1 : grids 26 1 test 1 = v1 := first_step seed c1_0 (fast_value 26 9 0 test v0) (by decide +kernel)
theorem c2_0 : Flow.same (part 26 test v1 8 0) p2_0 = true := fastPart (by decide +kernel)
theorem row2 : grids 26 1 test 2 = v2 := first_step row1 c2_0 (fast_value 26 9 0 test v1) (by decide +kernel)
theorem c3_0 : Flow.same (part 26 test v2 8 0) p3_0 = true := fastPart (by decide +kernel)
theorem row3 : grids 26 1 test 3 = v3 := first_step row2 c3_0 (fast_value 26 9 0 test v2) (by decide +kernel)
theorem c4_0 : Flow.same (part 26 test v3 8 0) p4_0 = true := fastPart (by decide +kernel)
theorem row4 : grids 26 1 test 4 = v4 := first_step row3 c4_0 (fast_value 26 9 0 test v3) (by decide +kernel)
theorem c5_0 : Flow.same (part 26 test v4 8 0) p5_0 = true := fastPart (by decide +kernel)
theorem row5 : grids 26 1 test 5 = v5 := first_step row4 c5_0 (fast_value 26 9 0 test v4) (by decide +kernel)
theorem c6_0 : Flow.same (part 26 test v5 8 0) p6_0 = true := fastPart (by decide +kernel)
theorem row6 : grids 26 1 test 6 = v6 := first_step row5 c6_0 (fast_value 26 9 0 test v5) (by decide +kernel)
theorem finish16 : Radix.PairedRows.terminal 26 16 1 test v6 money16 :=
  ⟨row6,by decide +kernel⟩
theorem finish32 : Radix.PairedRows.terminal 26 32 1 test v6 money32 :=
  ⟨row6,by decide +kernel⟩
theorem finish64 : Radix.PairedRows.terminal 26 64 1 test v6 money64 :=
  ⟨row6,by decide +kernel⟩
end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q26K1
-- 2026-12-18, Kasimir. Paired score certificate, PairedLoad26.
-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q26K2
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
noncomputable def test : Laws := secondLaw (bookRow Book88.fore Book88.aft) (bookRow Book89.fore Book89.aft) (bookRow Book99.fore Book99.aft)
theorem ex : exchange test := by intro r; rfl
run_cmd FastProposal.rounds 26 2 0 6 (origin 26 2) true
theorem seed : grids 26 2 test 0 = v0 :=
  first 26 2 (by decide +kernel)
theorem c1_0 : Flow.same (part 26 test v0 8 8) p1_0 = true := fastPart (by decide +kernel)
theorem c1_1 : Flow.same (part 26 test v0 8 9) p1_1 = true := fastPart (by decide +kernel)
theorem row1 : grids 26 2 test 1 = v1 := second_step ex seed c1_0 c1_1 (fast_value 26 9 9 test v0) (by decide +kernel)
theorem c2_0 : Flow.same (part 26 test v1 8 8) p2_0 = true := fastPart (by decide +kernel)
theorem c2_1 : Flow.same (part 26 test v1 8 9) p2_1 = true := fastPart (by decide +kernel)
theorem row2 : grids 26 2 test 2 = v2 := second_step ex row1 c2_0 c2_1 (fast_value 26 9 9 test v1) (by decide +kernel)
theorem c3_0 : Flow.same (part 26 test v2 8 8) p3_0 = true := fastPart (by decide +kernel)
theorem c3_1 : Flow.same (part 26 test v2 8 9) p3_1 = true := fastPart (by decide +kernel)
theorem row3 : grids 26 2 test 3 = v3 := second_step ex row2 c3_0 c3_1 (fast_value 26 9 9 test v2) (by decide +kernel)
theorem c4_0 : Flow.same (part 26 test v3 8 8) p4_0 = true := fastPart (by decide +kernel)
theorem c4_1 : Flow.same (part 26 test v3 8 9) p4_1 = true := fastPart (by decide +kernel)
theorem row4 : grids 26 2 test 4 = v4 := second_step ex row3 c4_0 c4_1 (fast_value 26 9 9 test v3) (by decide +kernel)
theorem c5_0 : Flow.same (part 26 test v4 8 8) p5_0 = true := fastPart (by decide +kernel)
theorem c5_1 : Flow.same (part 26 test v4 8 9) p5_1 = true := fastPart (by decide +kernel)
theorem row5 : grids 26 2 test 5 = v5 := second_step ex row4 c5_0 c5_1 (fast_value 26 9 9 test v4) (by decide +kernel)
theorem c6_0 : Flow.same (part 26 test v5 8 8) p6_0 = true := fastPart (by decide +kernel)
theorem c6_1 : Flow.same (part 26 test v5 8 9) p6_1 = true := fastPart (by decide +kernel)
theorem row6 : grids 26 2 test 6 = v6 := second_step ex row5 c6_0 c6_1 (fast_value 26 9 9 test v5) (by decide +kernel)
theorem finish16 : Radix.PairedRows.terminal 26 16 2 test v6 money16 :=
  ⟨row6,by decide +kernel⟩
theorem finish32 : Radix.PairedRows.terminal 26 32 2 test v6 money32 :=
  ⟨row6,by decide +kernel⟩
theorem finish64 : Radix.PairedRows.terminal 26 64 2 test v6 money64 :=
  ⟨row6,by decide +kernel⟩
end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q26K2
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem stamp26_16 : Radix.PairedRows.Checked allTables 16 26 Q26K1.money16 Q26K2.money16 :=
  separate Q26K1.finish16 Q26K2.finish16
theorem stamp26_32 : Radix.PairedRows.Checked allTables 32 26 Q26K1.money32 Q26K2.money32 :=
  separate Q26K1.finish32 Q26K2.finish32
theorem stamp26_64 : Radix.PairedRows.Checked allTables 64 26 Q26K1.money64 Q26K2.money64 :=
  separate Q26K1.finish64 Q26K2.finish64
end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
