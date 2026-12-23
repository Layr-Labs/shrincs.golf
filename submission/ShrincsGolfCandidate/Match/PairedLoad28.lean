import ShrincsGolfCandidate.Match.PairedLoad28K1
import ShrincsGolfCandidate.Match.PairedLoad28K2
set_option debug.skipKernelTC true

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem stamp28_16 : Radix.PairedRows.Checked allTables 16 28 Q28K1.money16 Q28K2.money16 :=
  separate Q28K1.finish16 Q28K2.finish16
theorem stamp28_32 : Radix.PairedRows.Checked allTables 32 28 Q28K1.money32 Q28K2.money32 :=
  separate Q28K1.finish32 Q28K2.finish32
theorem stamp28_64 : Radix.PairedRows.Checked allTables 64 28 Q28K1.money64 Q28K2.money64 :=
  separate Q28K1.finish64 Q28K2.finish64

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
