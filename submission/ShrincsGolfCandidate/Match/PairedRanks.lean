-- 2026-12-18, Kasimir. Paired score certificate, PairedRanks.
import ShrincsGolfCandidate.Match.PairedBook1
import ShrincsGolfCandidate.Match.PairedBook2
import ShrincsGolfCandidate.Match.PairedLoad05
import ShrincsGolfCandidate.Match.PairedLoad09
import ShrincsGolfCandidate.Match.PairedLoad12
import ShrincsGolfCandidate.Match.PairedLoad14
import ShrincsGolfCandidate.Match.PairedLoad16
import ShrincsGolfCandidate.Match.PairedLoad17
import ShrincsGolfCandidate.Match.PairedLoad18
import ShrincsGolfCandidate.Match.PairedLoad19
import ShrincsGolfCandidate.Match.PairedLoad20
import ShrincsGolfCandidate.Match.PairedLoad21
import ShrincsGolfCandidate.Match.PairedLoad22
import ShrincsGolfCandidate.Match.PairedLoad23
import ShrincsGolfCandidate.Match.PairedLoad24
import ShrincsGolfCandidate.Match.PairedLoad25
import ShrincsGolfCandidate.Match.PairedLoad26
import ShrincsGolfCandidate.Match.PairedLoad27
import ShrincsGolfCandidate.Match.PairedLoad28

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem all_laws : Rules 1 allTables ∧ Rules 2 allTables :=
  combined Book80.law Book90.law Book88.law Book89.law Book99.law

theorem covers16 (q : ℕ) (l : 5 ≤ q) (h : q ≤ 28) :
  Radix.PairedRows.Checked allTables 16 q (readBoth 16 q).1 (readBoth 16 q).2 := by
  interval_cases q
  · exact stamp5_16
  · exact stamp6_16
  · exact stamp7_16
  · exact stamp8_16
  · exact stamp9_16
  · exact stamp10_16
  · exact stamp11_16
  · exact stamp12_16
  · exact stamp13_16
  · exact stamp14_16
  · exact stamp15_16
  · exact stamp16_16
  · exact stamp17_16
  · exact stamp18_16
  · exact stamp19_16
  · exact stamp20_16
  · exact stamp21_16
  · exact stamp22_16
  · exact stamp23_16
  · exact stamp24_16
  · exact stamp25_16
  · exact stamp26_16
  · exact stamp27_16
  · exact stamp28_16

theorem covers32 (q : ℕ) (l : 5 ≤ q) (h : q ≤ 28) :
  Radix.PairedRows.Checked allTables 32 q (readBoth 32 q).1 (readBoth 32 q).2 := by
  interval_cases q
  · exact stamp5_32
  · exact stamp6_32
  · exact stamp7_32
  · exact stamp8_32
  · exact stamp9_32
  · exact stamp10_32
  · exact stamp11_32
  · exact stamp12_32
  · exact stamp13_32
  · exact stamp14_32
  · exact stamp15_32
  · exact stamp16_32
  · exact stamp17_32
  · exact stamp18_32
  · exact stamp19_32
  · exact stamp20_32
  · exact stamp21_32
  · exact stamp22_32
  · exact stamp23_32
  · exact stamp24_32
  · exact stamp25_32
  · exact stamp26_32
  · exact stamp27_32
  · exact stamp28_32

theorem covers64 (q : ℕ) (l : 5 ≤ q) (h : q ≤ 28) :
  Radix.PairedRows.Checked allTables 64 q (readBoth 64 q).1 (readBoth 64 q).2 := by
  interval_cases q
  · exact stamp5_64
  · exact stamp6_64
  · exact stamp7_64
  · exact stamp8_64
  · exact stamp9_64
  · exact stamp10_64
  · exact stamp11_64
  · exact stamp12_64
  · exact stamp13_64
  · exact stamp14_64
  · exact stamp15_64
  · exact stamp16_64
  · exact stamp17_64
  · exact stamp18_64
  · exact stamp19_64
  · exact stamp20_64
  · exact stamp21_64
  · exact stamp22_64
  · exact stamp23_64
  · exact stamp24_64
  · exact stamp25_64
  · exact stamp26_64
  · exact stamp27_64
  · exact stamp28_64

theorem covers {U : ℕ} (hu : Lane.Route U) (q : ℕ) (l : 5 ≤ q) (h : q ≤ 28) :
    Radix.PairedRows.Checked allTables U q (readBoth U q).1 (readBoth U q).2 := by
  rcases hu with rfl|rfl|rfl
  · exact covers16 q l h
  · exact covers32 q l h
  · exact covers64 q l h

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- 2026-12-18, Kasimir. Both laws and all route observations.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

theorem measured : Measured readBoth :=
  ⟨allTables,all_laws,fun _ hu => covers hu⟩

end ShrincsGolfCandidate.J9.Stride91.Price.Batch
