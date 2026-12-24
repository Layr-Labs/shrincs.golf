import ShrincsGolfCandidate.Match.PairedLoad24K1
import ShrincsGolfCandidate.Match.PairedLoad24K2
set_option debug.skipKernelTC true

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem stamp24_16 : Radix.PairedRows.Checked allTables 16 24 Q24K1.money16 Q24K2.money16 :=
  separate Q24K1.finish16 Q24K2.finish16
theorem stamp24_32 : Radix.PairedRows.Checked allTables 32 24 Q24K1.money32 Q24K2.money32 :=
  separate Q24K1.finish32 Q24K2.finish32
theorem stamp24_64 : Radix.PairedRows.Checked allTables 64 24 Q24K1.money64 Q24K2.money64 :=
  separate Q24K1.finish64 Q24K2.finish64

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
