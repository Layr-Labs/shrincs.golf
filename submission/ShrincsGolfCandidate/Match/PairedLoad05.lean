-- 2026-12-18, Kasimir. Paired score certificate, PairedLoad05.
import ShrincsGolfCandidate.Match.PairedSweep
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Paired score certificate, PairedLoad07.

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 7 for power 1. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q7K1
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := firstLaw (bookRow Book80.fore Book80.aft) (bookRow Book90.fore Book90.aft)
run_cmd FastProposal.rounds 7 1 0 6 (origin 7 1) false

theorem seed : grids 7 1 test 0 = v0 :=
  first 7 1 (by decide +kernel)

theorem row1 : grids 7 1 test 1 = v1 := Direct.gf seed (by decide +kernel)
theorem row2 : grids 7 1 test 2 = v2 := Direct.gf row1 (by decide +kernel)
theorem row3 : grids 7 1 test 3 = v3 := Direct.gf row2 (by decide +kernel)
theorem row4 : grids 7 1 test 4 = v4 := Direct.gf row3 (by decide +kernel)
theorem row5 : grids 7 1 test 5 = v5 := Direct.gf row4 (by decide +kernel)
theorem row6 : grids 7 1 test 6 = v6 := Direct.gf row5 (by decide +kernel)

theorem finish16 : Radix.PairedRows.terminal 7 16 1 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 7 32 1 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 7 64 1 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q7K1

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 7 for power 2. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q7K2
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := secondLaw (bookRow Book88.fore Book88.aft) (bookRow Book89.fore Book89.aft) (bookRow Book99.fore Book99.aft)
theorem ex : exchange test := by intro r; rfl
run_cmd FastProposal.rounds 7 2 0 6 (origin 7 2) false

theorem seed : grids 7 2 test 0 = v0 :=
  first 7 2 (by decide +kernel)

theorem row1 : grids 7 2 test 1 = v1 := square ex seed (fastSquare (by decide +kernel))
theorem row2 : grids 7 2 test 2 = v2 := square ex row1 (fastSquare (by decide +kernel))
theorem row3 : grids 7 2 test 3 = v3 := square ex row2 (fastSquare (by decide +kernel))
theorem row4 : grids 7 2 test 4 = v4 := square ex row3 (fastSquare (by decide +kernel))
theorem row5 : grids 7 2 test 5 = v5 := square ex row4 (fastSquare (by decide +kernel))
theorem row6 : grids 7 2 test 6 = v6 := square ex row5 (fastSquare (by decide +kernel))

theorem finish16 : Radix.PairedRows.terminal 7 16 2 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 7 32 2 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 7 64 2 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q7K2

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem stamp7_16 : Radix.PairedRows.Checked allTables 16 7 Q7K1.money16 Q7K2.money16 :=
  separate Q7K1.finish16 Q7K2.finish16
theorem stamp7_32 : Radix.PairedRows.Checked allTables 32 7 Q7K1.money32 Q7K2.money32 :=
  separate Q7K1.finish32 Q7K2.finish32
theorem stamp7_64 : Radix.PairedRows.Checked allTables 64 7 Q7K1.money64 Q7K2.money64 :=
  separate Q7K1.finish64 Q7K2.finish64

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- 2026-12-18, Kasimir. Paired score certificate, PairedLoad08.

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 8 for power 1. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q8K1
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := firstLaw (bookRow Book80.fore Book80.aft) (bookRow Book90.fore Book90.aft)
run_cmd FastProposal.rounds 8 1 0 6 (origin 8 1) false

theorem seed : grids 8 1 test 0 = v0 :=
  first 8 1 (by decide +kernel)

theorem row1 : grids 8 1 test 1 = v1 := Direct.gf seed (by decide +kernel)
theorem row2 : grids 8 1 test 2 = v2 := Direct.gf row1 (by decide +kernel)
theorem row3 : grids 8 1 test 3 = v3 := Direct.gf row2 (by decide +kernel)
theorem row4 : grids 8 1 test 4 = v4 := Direct.gf row3 (by decide +kernel)
theorem row5 : grids 8 1 test 5 = v5 := Direct.gf row4 (by decide +kernel)
theorem row6 : grids 8 1 test 6 = v6 := Direct.gf row5 (by decide +kernel)

theorem finish16 : Radix.PairedRows.terminal 8 16 1 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 8 32 1 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 8 64 1 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q8K1

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 8 for power 2. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q8K2
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := secondLaw (bookRow Book88.fore Book88.aft) (bookRow Book89.fore Book89.aft) (bookRow Book99.fore Book99.aft)
theorem ex : exchange test := by intro r; rfl
run_cmd FastProposal.rounds 8 2 0 6 (origin 8 2) false

theorem seed : grids 8 2 test 0 = v0 :=
  first 8 2 (by decide +kernel)

theorem row1 : grids 8 2 test 1 = v1 := square ex seed (fastSquare (by decide +kernel))
theorem row2 : grids 8 2 test 2 = v2 := square ex row1 (fastSquare (by decide +kernel))
theorem row3 : grids 8 2 test 3 = v3 := square ex row2 (fastSquare (by decide +kernel))
theorem row4 : grids 8 2 test 4 = v4 := square ex row3 (fastSquare (by decide +kernel))
theorem row5 : grids 8 2 test 5 = v5 := square ex row4 (fastSquare (by decide +kernel))
theorem row6 : grids 8 2 test 6 = v6 := square ex row5 (fastSquare (by decide +kernel))

theorem finish16 : Radix.PairedRows.terminal 8 16 2 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 8 32 2 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 8 64 2 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q8K2

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem stamp8_16 : Radix.PairedRows.Checked allTables 16 8 Q8K1.money16 Q8K2.money16 :=
  separate Q8K1.finish16 Q8K2.finish16
theorem stamp8_32 : Radix.PairedRows.Checked allTables 32 8 Q8K1.money32 Q8K2.money32 :=
  separate Q8K1.finish32 Q8K2.finish32
theorem stamp8_64 : Radix.PairedRows.Checked allTables 64 8 Q8K1.money64 Q8K2.money64 :=
  separate Q8K1.finish64 Q8K2.finish64

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
