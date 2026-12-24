-- 2026-12-18, Kasimir. Paired score certificate, PairedLoad18.
import ShrincsGolfCandidate.Match.PairedSweep
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 18 for power 1. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q18K1
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := firstLaw (bookRow Book80.fore Book80.aft) (bookRow Book90.fore Book90.aft)
run_cmd FastProposal.rounds 18 1 0 6 (origin 18 1) false

theorem seed : grids 18 1 test 0 = v0 :=
  first 18 1 (by decide +kernel)

theorem row1 : grids 18 1 test 1 = v1 := Direct.gf seed (by decide +kernel)
theorem row2 : grids 18 1 test 2 = v2 := Direct.gf row1 (by decide +kernel)
theorem row3 : grids 18 1 test 3 = v3 := Direct.gf row2 (by decide +kernel)
theorem row4 : grids 18 1 test 4 = v4 := Direct.gf row3 (by decide +kernel)
theorem row5 : grids 18 1 test 5 = v5 := Direct.gf row4 (by decide +kernel)
theorem row6 : grids 18 1 test 6 = v6 := Direct.gf row5 (by decide +kernel)

theorem finish16 : Radix.PairedRows.terminal 18 16 1 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 18 32 1 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 18 64 1 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q18K1

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 18 for power 2. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q18K2
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := secondLaw (bookRow Book88.fore Book88.aft) (bookRow Book89.fore Book89.aft) (bookRow Book99.fore Book99.aft)
theorem ex : exchange test := by intro r; rfl
run_cmd FastProposal.rounds 18 2 0 6 (origin 18 2) false

theorem seed : grids 18 2 test 0 = v0 :=
  first 18 2 (by decide +kernel)

theorem row1 : grids 18 2 test 1 = v1 := square ex seed (fastSquare (by decide +kernel))
theorem row2 : grids 18 2 test 2 = v2 := square ex row1 (fastSquare (by decide +kernel))
theorem row3 : grids 18 2 test 3 = v3 := square ex row2 (fastSquare (by decide +kernel))
theorem row4 : grids 18 2 test 4 = v4 := square ex row3 (fastSquare (by decide +kernel))
theorem row5 : grids 18 2 test 5 = v5 := square ex row4 (fastSquare (by decide +kernel))
theorem row6 : grids 18 2 test 6 = v6 := square ex row5 (fastSquare (by decide +kernel))

theorem finish16 : Radix.PairedRows.terminal 18 16 2 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 18 32 2 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 18 64 2 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q18K2

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem stamp18_16 : Radix.PairedRows.Checked allTables 16 18 Q18K1.money16 Q18K2.money16 :=
  separate Q18K1.finish16 Q18K2.finish16
theorem stamp18_32 : Radix.PairedRows.Checked allTables 32 18 Q18K1.money32 Q18K2.money32 :=
  separate Q18K1.finish32 Q18K2.finish32
theorem stamp18_64 : Radix.PairedRows.Checked allTables 64 18 Q18K1.money64 Q18K2.money64 :=
  separate Q18K1.finish64 Q18K2.finish64

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
