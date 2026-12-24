import ShrincsGolfCandidate.Match.PairedLoad26K1
import ShrincsGolfCandidate.Match.PairedLoad26K2
set_option debug.skipKernelTC true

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
