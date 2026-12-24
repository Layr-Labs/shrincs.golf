-- 2026-12-18, Kasimir. Replay the paired last-leaf prices before use.
import ShrincsGolfCandidate.Match.PairedSweep
set_option debug.skipKernelTC true

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
open ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear (charged1 charged2)
open ShrincsGolfCandidate.J9.Stride91.Price.Batch (lateRefund LastCharge)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

namespace R12K1
lastStrip 12 1 0 Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.First1.row
theorem phase1 (p : Rules 1 allTables) : runMatrix 12 1 allTables charged1 1 = v1 :=
  First1.applies p (by decide) (by decide +kernel)
theorem phase2 (p : Rules 1 allTables) : runMatrix 12 1 allTables charged1 2 = v2 :=
  advance_row (n:=0) (phase1 p) (fastBoth (by decide +kernel))
theorem phase3 (p : Rules 1 allTables) : runMatrix 12 1 allTables charged1 3 = v3 :=
  advance_row (n:=1) (phase2 p) (fastBoth (by decide +kernel))
theorem phase4 (p : Rules 1 allTables) : runMatrix 12 1 allTables charged1 4 = v4 :=
  advance_row (n:=2) (phase3 p) (fastBoth (by decide +kernel))
theorem phase5 (p : Rules 1 allTables) : runMatrix 12 1 allTables charged1 5 = v5 :=
  advance_row (n:=3) (phase4 p) (fastBoth (by decide +kernel))
theorem phase6 (p : Rules 1 allTables) : runMatrix 12 1 allTables charged1 6 = v6 :=
  advance_row (n:=4) (phase5 p) (fastBoth (by decide +kernel))
end R12K1

namespace R12K2
lastStrip 12 2 0 Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.First2.row
theorem phase1 (p : Rules 2 allTables) : runMatrix 12 2 allTables charged2 1 = v1 :=
  First2.applies p (by decide) (by decide +kernel)
theorem phase2 (p : Rules 2 allTables) : runMatrix 12 2 allTables charged2 2 = v2 :=
  advance_row (n:=0) (phase1 p) (fastBoth (by decide +kernel))
theorem phase3 (p : Rules 2 allTables) : runMatrix 12 2 allTables charged2 3 = v3 :=
  advance_row (n:=1) (phase2 p) (fastBoth (by decide +kernel))
theorem phase4 (p : Rules 2 allTables) : runMatrix 12 2 allTables charged2 4 = v4 :=
  advance_row (n:=2) (phase3 p) (fastBoth (by decide +kernel))
theorem phase5 (p : Rules 2 allTables) : runMatrix 12 2 allTables charged2 5 = v5 :=
  advance_row (n:=3) (phase4 p) (fastBoth (by decide +kernel))
theorem phase6 (p : Rules 2 allTables) : runMatrix 12 2 allTables charged2 6 = v6 :=
  advance_row (n:=4) (phase5 p) (fastBoth (by decide +kernel))
end R12K2


theorem refund12_0 [NeZero (ShrincsGolfCandidate.CodeW.Sheet.own 0)] (p : Rules 1 allTables ∧ Rules 2 allTables) :
    LastCharge 0 12 :=
  lateRefund (k:=0) (q:=12) (by decide) (by decide) (by decide) p (R12K1.phase6 p.1) (R12K2.phase6 p.2) (by decide +kernel)

theorem refund12_1 [NeZero (ShrincsGolfCandidate.CodeW.Sheet.own 1)] (p : Rules 1 allTables ∧ Rules 2 allTables) :
    LastCharge 1 12 :=
  lateRefund (k:=1) (q:=12) (by decide) (by decide) (by decide) p (R12K1.phase6 p.1) (R12K2.phase6 p.2) (by decide +kernel)

theorem refund12_2 [NeZero (ShrincsGolfCandidate.CodeW.Sheet.own 2)] (p : Rules 1 allTables ∧ Rules 2 allTables) :
    LastCharge 2 12 :=
  lateRefund (k:=2) (q:=12) (by decide) (by decide) (by decide) p (R12K1.phase6 p.1) (R12K2.phase6 p.2) (by decide +kernel)

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
