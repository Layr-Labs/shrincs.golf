-- 2026-12-18, Kasimir. Paired score certificate, PairedLoad09.
import ShrincsGolfCandidate.Match.PairedSweep
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 9 for power 1. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q9K1
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := firstLaw (bookRow Book80.fore Book80.aft) (bookRow Book90.fore Book90.aft)
run_cmd FastProposal.rounds 9 1 0 6 (origin 9 1) false

theorem seed : grids 9 1 test 0 = v0 :=
  first 9 1 (by decide +kernel)

theorem row1 : grids 9 1 test 1 = v1 := Direct.gf seed (by decide +kernel)
theorem row2 : grids 9 1 test 2 = v2 := Direct.gf row1 (by decide +kernel)
theorem row3 : grids 9 1 test 3 = v3 := Direct.gf row2 (by decide +kernel)
theorem row4 : grids 9 1 test 4 = v4 := Direct.gf row3 (by decide +kernel)
theorem row5 : grids 9 1 test 5 = v5 := Direct.gf row4 (by decide +kernel)
theorem row6 : grids 9 1 test 6 = v6 := Direct.gf row5 (by decide +kernel)

theorem finish16 : Radix.PairedRows.terminal 9 16 1 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 9 32 1 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 9 64 1 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q9K1

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 9 for power 2. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q9K2
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := secondLaw (bookRow Book88.fore Book88.aft) (bookRow Book89.fore Book89.aft) (bookRow Book99.fore Book99.aft)
theorem ex : exchange test := by intro r; rfl
run_cmd FastProposal.rounds 9 2 0 6 (origin 9 2) false

theorem seed : grids 9 2 test 0 = v0 :=
  first 9 2 (by decide +kernel)

theorem row1 : grids 9 2 test 1 = v1 := square ex seed (fastSquare (by decide +kernel))
theorem row2 : grids 9 2 test 2 = v2 := square ex row1 (fastSquare (by decide +kernel))
theorem row3 : grids 9 2 test 3 = v3 := square ex row2 (fastSquare (by decide +kernel))
theorem row4 : grids 9 2 test 4 = v4 := square ex row3 (fastSquare (by decide +kernel))
theorem row5 : grids 9 2 test 5 = v5 := square ex row4 (fastSquare (by decide +kernel))
theorem row6 : grids 9 2 test 6 = v6 := square ex row5 (fastSquare (by decide +kernel))

theorem finish16 : Radix.PairedRows.terminal 9 16 2 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 9 32 2 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 9 64 2 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q9K2

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem stamp9_16 : Radix.PairedRows.Checked allTables 16 9 Q9K1.money16 Q9K2.money16 :=
  separate Q9K1.finish16 Q9K2.finish16
theorem stamp9_32 : Radix.PairedRows.Checked allTables 32 9 Q9K1.money32 Q9K2.money32 :=
  separate Q9K1.finish32 Q9K2.finish32
theorem stamp9_64 : Radix.PairedRows.Checked allTables 64 9 Q9K1.money64 Q9K2.money64 :=
  separate Q9K1.finish64 Q9K2.finish64

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- 2026-12-18, Kasimir. Paired score certificate, PairedLoad10.

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 10 for power 1. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q10K1
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := firstLaw (bookRow Book80.fore Book80.aft) (bookRow Book90.fore Book90.aft)
run_cmd FastProposal.rounds 10 1 0 6 (origin 10 1) false

theorem seed : grids 10 1 test 0 = v0 :=
  first 10 1 (by decide +kernel)

theorem row1 : grids 10 1 test 1 = v1 := Direct.gf seed (by decide +kernel)
theorem row2 : grids 10 1 test 2 = v2 := Direct.gf row1 (by decide +kernel)
theorem row3 : grids 10 1 test 3 = v3 := Direct.gf row2 (by decide +kernel)
theorem row4 : grids 10 1 test 4 = v4 := Direct.gf row3 (by decide +kernel)
theorem row5 : grids 10 1 test 5 = v5 := Direct.gf row4 (by decide +kernel)
theorem row6 : grids 10 1 test 6 = v6 := Direct.gf row5 (by decide +kernel)

theorem finish16 : Radix.PairedRows.terminal 10 16 1 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 10 32 1 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 10 64 1 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q10K1

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 10 for power 2. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q10K2
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := secondLaw (bookRow Book88.fore Book88.aft) (bookRow Book89.fore Book89.aft) (bookRow Book99.fore Book99.aft)
theorem ex : exchange test := by intro r; rfl
run_cmd FastProposal.rounds 10 2 0 6 (origin 10 2) false

theorem seed : grids 10 2 test 0 = v0 :=
  first 10 2 (by decide +kernel)

theorem row1 : grids 10 2 test 1 = v1 := square ex seed (fastSquare (by decide +kernel))
theorem row2 : grids 10 2 test 2 = v2 := square ex row1 (fastSquare (by decide +kernel))
theorem row3 : grids 10 2 test 3 = v3 := square ex row2 (fastSquare (by decide +kernel))
theorem row4 : grids 10 2 test 4 = v4 := square ex row3 (fastSquare (by decide +kernel))
theorem row5 : grids 10 2 test 5 = v5 := square ex row4 (fastSquare (by decide +kernel))
theorem row6 : grids 10 2 test 6 = v6 := square ex row5 (fastSquare (by decide +kernel))

theorem finish16 : Radix.PairedRows.terminal 10 16 2 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 10 32 2 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 10 64 2 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q10K2

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem stamp10_16 : Radix.PairedRows.Checked allTables 16 10 Q10K1.money16 Q10K2.money16 :=
  separate Q10K1.finish16 Q10K2.finish16
theorem stamp10_32 : Radix.PairedRows.Checked allTables 32 10 Q10K1.money32 Q10K2.money32 :=
  separate Q10K1.finish32 Q10K2.finish32
theorem stamp10_64 : Radix.PairedRows.Checked allTables 64 10 Q10K1.money64 Q10K2.money64 :=
  separate Q10K1.finish64 Q10K2.finish64

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- 2026-12-18, Kasimir. Paired score certificate, PairedLoad11.

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 11 for power 1. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q11K1
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := firstLaw (bookRow Book80.fore Book80.aft) (bookRow Book90.fore Book90.aft)
run_cmd FastProposal.rounds 11 1 0 6 (origin 11 1) false

theorem seed : grids 11 1 test 0 = v0 :=
  first 11 1 (by decide +kernel)

theorem row1 : grids 11 1 test 1 = v1 := Direct.gf seed (by decide +kernel)
theorem row2 : grids 11 1 test 2 = v2 := Direct.gf row1 (by decide +kernel)
theorem row3 : grids 11 1 test 3 = v3 := Direct.gf row2 (by decide +kernel)
theorem row4 : grids 11 1 test 4 = v4 := Direct.gf row3 (by decide +kernel)
theorem row5 : grids 11 1 test 5 = v5 := Direct.gf row4 (by decide +kernel)
theorem row6 : grids 11 1 test 6 = v6 := Direct.gf row5 (by decide +kernel)

theorem finish16 : Radix.PairedRows.terminal 11 16 1 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 11 32 1 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 11 64 1 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q11K1

-- 2026-12-18, Kasimir. Six pairs and three terminal route reads at
-- load 11 for power 2. Every stored numeral is checked before use.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q11K2
open Flow
open Radix.PairedRows (grids gather)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable def test : Laws := secondLaw (bookRow Book88.fore Book88.aft) (bookRow Book89.fore Book89.aft) (bookRow Book99.fore Book99.aft)
theorem ex : exchange test := by intro r; rfl
run_cmd FastProposal.rounds 11 2 0 6 (origin 11 2) false

theorem seed : grids 11 2 test 0 = v0 :=
  first 11 2 (by decide +kernel)

theorem row1 : grids 11 2 test 1 = v1 := square ex seed (fastSquare (by decide +kernel))
theorem row2 : grids 11 2 test 2 = v2 := square ex row1 (fastSquare (by decide +kernel))
theorem row3 : grids 11 2 test 3 = v3 := square ex row2 (fastSquare (by decide +kernel))
theorem row4 : grids 11 2 test 4 = v4 := square ex row3 (fastSquare (by decide +kernel))
theorem row5 : grids 11 2 test 5 = v5 := square ex row4 (fastSquare (by decide +kernel))
theorem row6 : grids 11 2 test 6 = v6 := square ex row5 (fastSquare (by decide +kernel))

theorem finish16 : Radix.PairedRows.terminal 11 16 2 test v6 money16 :=
  ⟨row6,by decide +kernel⟩

theorem finish32 : Radix.PairedRows.terminal 11 32 2 test v6 money32 :=
  ⟨row6,by decide +kernel⟩

theorem finish64 : Radix.PairedRows.terminal 11 64 2 test v6 money64 :=
  ⟨row6,by decide +kernel⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Q11K2

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem stamp11_16 : Radix.PairedRows.Checked allTables 16 11 Q11K1.money16 Q11K2.money16 :=
  separate Q11K1.finish16 Q11K2.finish16
theorem stamp11_32 : Radix.PairedRows.Checked allTables 32 11 Q11K1.money32 Q11K2.money32 :=
  separate Q11K1.finish32 Q11K2.finish32
theorem stamp11_64 : Radix.PairedRows.Checked allTables 64 11 Q11K1.money64 Q11K2.money64 :=
  separate Q11K1.finish64 Q11K2.finish64

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
