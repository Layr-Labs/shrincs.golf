-- 2026-12-18, Kasimir. Paired score certificate, PairedLoad12.
import ShrincsGolfCandidate.Match.PairedSweep
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 12 for power 1. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q12K1
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := firstLaw (bookRow Book80.fore Book80.aft) (bookRow Book90.fore Book90.aft)
run_cmd FastProposal.rounds 12 1 0 6 (origin 12 1) false

theorem seed : grids 12 1 test 0 = v0 :=
  first 12 1 (by decide +kernel)

theorem row1 : grids 12 1 test 1 = v1 := Direct.gf seed (by decide +kernel)
theorem row2 : grids 12 1 test 2 = v2 := Direct.gf row1 (by decide +kernel)
theorem row3 : grids 12 1 test 3 = v3 := Direct.gf row2 (by decide +kernel)
theorem row4 : grids 12 1 test 4 = v4 := Direct.gf row3 (by decide +kernel)
theorem row5 : grids 12 1 test 5 = v5 := Direct.gf row4 (by decide +kernel)
theorem row6 : grids 12 1 test 6 = v6 := Direct.gf row5 (by decide +kernel)

theorem finish16 : Radix.PairedRows.terminal 12 16 1 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 12 32 1 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 12 64 1 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q12K1

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 12 for power 2. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q12K2
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := secondLaw (bookRow Book88.fore Book88.aft) (bookRow Book89.fore Book89.aft) (bookRow Book99.fore Book99.aft)
theorem ex : exchange test := by intro r; rfl
run_cmd FastProposal.rounds 12 2 0 6 (origin 12 2) false

theorem seed : grids 12 2 test 0 = v0 :=
  first 12 2 (by decide +kernel)

theorem row1 : grids 12 2 test 1 = v1 := square ex seed (fastSquare (by decide +kernel))
theorem row2 : grids 12 2 test 2 = v2 := square ex row1 (fastSquare (by decide +kernel))
theorem row3 : grids 12 2 test 3 = v3 := square ex row2 (fastSquare (by decide +kernel))
theorem row4 : grids 12 2 test 4 = v4 := square ex row3 (fastSquare (by decide +kernel))
theorem row5 : grids 12 2 test 5 = v5 := square ex row4 (fastSquare (by decide +kernel))
theorem row6 : grids 12 2 test 6 = v6 := square ex row5 (fastSquare (by decide +kernel))

theorem finish16 : Radix.PairedRows.terminal 12 16 2 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 12 32 2 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 12 64 2 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q12K2

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem stamp12_16 : Radix.PairedRows.Checked allTables 16 12 Q12K1.money16 Q12K2.money16 :=
  separate Q12K1.finish16 Q12K2.finish16
theorem stamp12_32 : Radix.PairedRows.Checked allTables 32 12 Q12K1.money32 Q12K2.money32 :=
  separate Q12K1.finish32 Q12K2.finish32
theorem stamp12_64 : Radix.PairedRows.Checked allTables 64 12 Q12K1.money64 Q12K2.money64 :=
  separate Q12K1.finish64 Q12K2.finish64

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- 2026-12-18, Kasimir. Paired score certificate, PairedLoad13.

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 13 for power 1. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q13K1
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := firstLaw (bookRow Book80.fore Book80.aft) (bookRow Book90.fore Book90.aft)
run_cmd FastProposal.rounds 13 1 0 6 (origin 13 1) false

theorem seed : grids 13 1 test 0 = v0 :=
  first 13 1 (by decide +kernel)

theorem row1 : grids 13 1 test 1 = v1 := Direct.gf seed (by decide +kernel)
theorem row2 : grids 13 1 test 2 = v2 := Direct.gf row1 (by decide +kernel)
theorem row3 : grids 13 1 test 3 = v3 := Direct.gf row2 (by decide +kernel)
theorem row4 : grids 13 1 test 4 = v4 := Direct.gf row3 (by decide +kernel)
theorem row5 : grids 13 1 test 5 = v5 := Direct.gf row4 (by decide +kernel)
theorem row6 : grids 13 1 test 6 = v6 := Direct.gf row5 (by decide +kernel)

theorem finish16 : Radix.PairedRows.terminal 13 16 1 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 13 32 1 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 13 64 1 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q13K1

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 13 for power 2. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q13K2
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := secondLaw (bookRow Book88.fore Book88.aft) (bookRow Book89.fore Book89.aft) (bookRow Book99.fore Book99.aft)
theorem ex : exchange test := by intro r; rfl
run_cmd FastProposal.rounds 13 2 0 6 (origin 13 2) false

theorem seed : grids 13 2 test 0 = v0 :=
  first 13 2 (by decide +kernel)

theorem row1 : grids 13 2 test 1 = v1 := square ex seed (fastSquare (by decide +kernel))
theorem row2 : grids 13 2 test 2 = v2 := square ex row1 (fastSquare (by decide +kernel))
theorem row3 : grids 13 2 test 3 = v3 := square ex row2 (fastSquare (by decide +kernel))
theorem row4 : grids 13 2 test 4 = v4 := square ex row3 (fastSquare (by decide +kernel))
theorem row5 : grids 13 2 test 5 = v5 := square ex row4 (fastSquare (by decide +kernel))
theorem row6 : grids 13 2 test 6 = v6 := square ex row5 (fastSquare (by decide +kernel))

theorem finish16 : Radix.PairedRows.terminal 13 16 2 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 13 32 2 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 13 64 2 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q13K2

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem stamp13_16 : Radix.PairedRows.Checked allTables 16 13 Q13K1.money16 Q13K2.money16 :=
  separate Q13K1.finish16 Q13K2.finish16
theorem stamp13_32 : Radix.PairedRows.Checked allTables 32 13 Q13K1.money32 Q13K2.money32 :=
  separate Q13K1.finish32 Q13K2.finish32
theorem stamp13_64 : Radix.PairedRows.Checked allTables 64 13 Q13K1.money64 Q13K2.money64 :=
  separate Q13K1.finish64 Q13K2.finish64

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
