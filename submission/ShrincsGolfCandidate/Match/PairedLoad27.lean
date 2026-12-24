import ShrincsGolfCandidate.Match.PairedLoad27K1
import ShrincsGolfCandidate.Match.PairedLoad27K2
set_option debug.skipKernelTC true

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem stamp27_16 : Radix.PairedRows.Checked allTables 16 27 Q27K1.money16 Q27K2.money16 :=
  separate Q27K1.finish16 Q27K2.finish16
theorem stamp27_32 : Radix.PairedRows.Checked allTables 32 27 Q27K1.money32 Q27K2.money32 :=
  separate Q27K1.finish32 Q27K2.finish32
theorem stamp27_64 : Radix.PairedRows.Checked allTables 64 27 Q27K1.money64 Q27K2.money64 :=
  separate Q27K1.finish64 Q27K2.finish64

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
