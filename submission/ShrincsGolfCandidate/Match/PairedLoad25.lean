import ShrincsGolfCandidate.Match.PairedLoad25K1
import ShrincsGolfCandidate.Match.PairedLoad25K2
set_option debug.skipKernelTC true

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem stamp25_16 : Radix.PairedRows.Checked allTables 16 25 Q25K1.money16 Q25K2.money16 :=
  separate Q25K1.finish16 Q25K2.finish16
theorem stamp25_32 : Radix.PairedRows.Checked allTables 32 25 Q25K1.money32 Q25K2.money32 :=
  separate Q25K1.finish32 Q25K2.finish32
theorem stamp25_64 : Radix.PairedRows.Checked allTables 64 25 Q25K1.money64 Q25K2.money64 :=
  separate Q25K1.finish64 Q25K2.finish64

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
