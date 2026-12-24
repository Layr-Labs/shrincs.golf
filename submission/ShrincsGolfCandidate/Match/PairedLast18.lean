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

namespace R18K1
lastStrip 18 1 0 Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.First1.row
theorem phase1 (p : Rules 1 allTables) : runMatrix 18 1 allTables charged1 1 = v1 :=
  First1.applies p (by decide) (by decide +kernel)
theorem phase2 (p : Rules 1 allTables) : runMatrix 18 1 allTables charged1 2 = v2 :=
  advance_row (n:=0) (phase1 p) (fastBoth (by decide +kernel))
theorem phase3 (p : Rules 1 allTables) : runMatrix 18 1 allTables charged1 3 = v3 :=
  advance_row (n:=1) (phase2 p) (fastBoth (by decide +kernel))
theorem phase4 (p : Rules 1 allTables) : runMatrix 18 1 allTables charged1 4 = v4 :=
  advance_row (n:=2) (phase3 p) (fastBoth (by decide +kernel))
theorem phase5 (p : Rules 1 allTables) : runMatrix 18 1 allTables charged1 5 = v5 :=
  advance_row (n:=3) (phase4 p) (fastBoth (by decide +kernel))
theorem phase6 (p : Rules 1 allTables) : runMatrix 18 1 allTables charged1 6 = v6 :=
  advance_row (n:=4) (phase5 p) (fastBoth (by decide +kernel))
end R18K1

namespace R18K2
lastStrip 18 2 1 Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.First2.row
theorem phase1 (p : Rules 2 allTables) : runMatrix 18 2 allTables charged2 1 = v1 :=
  First2.applies p (by decide) (by decide +kernel)
theorem c2_0 : Flow.same (part 18 allTables v1 8 8) p2_0 = true := fastPart (by decide +kernel)
theorem c2_1 : Flow.same (part 18 allTables v1 8 9) p2_1 = true := fastPart (by decide +kernel)
theorem phase2 (p : Rules 2 allTables) : runMatrix 18 2 allTables charged2 2 = v2 :=
  second_piece (n:=0) all_exchange (phase1 p) c2_0 c2_1 (fast_value 18 9 9 allTables v1) (by decide +kernel)
theorem c3_0 : Flow.same (part 18 allTables v2 8 8) p3_0 = true := fastPart (by decide +kernel)
theorem c3_1 : Flow.same (part 18 allTables v2 8 9) p3_1 = true := fastPart (by decide +kernel)
theorem phase3 (p : Rules 2 allTables) : runMatrix 18 2 allTables charged2 3 = v3 :=
  second_piece (n:=1) all_exchange (phase2 p) c3_0 c3_1 (fast_value 18 9 9 allTables v2) (by decide +kernel)
theorem c4_0 : Flow.same (part 18 allTables v3 8 8) p4_0 = true := fastPart (by decide +kernel)
theorem c4_1 : Flow.same (part 18 allTables v3 8 9) p4_1 = true := fastPart (by decide +kernel)
theorem phase4 (p : Rules 2 allTables) : runMatrix 18 2 allTables charged2 4 = v4 :=
  second_piece (n:=2) all_exchange (phase3 p) c4_0 c4_1 (fast_value 18 9 9 allTables v3) (by decide +kernel)
theorem c5_0 : Flow.same (part 18 allTables v4 8 8) p5_0 = true := fastPart (by decide +kernel)
theorem c5_1 : Flow.same (part 18 allTables v4 8 9) p5_1 = true := fastPart (by decide +kernel)
theorem phase5 (p : Rules 2 allTables) : runMatrix 18 2 allTables charged2 5 = v5 :=
  second_piece (n:=3) all_exchange (phase4 p) c5_0 c5_1 (fast_value 18 9 9 allTables v4) (by decide +kernel)
theorem c6_0 : Flow.same (part 18 allTables v5 8 8) p6_0 = true := fastPart (by decide +kernel)
theorem c6_1 : Flow.same (part 18 allTables v5 8 9) p6_1 = true := fastPart (by decide +kernel)
theorem phase6 (p : Rules 2 allTables) : runMatrix 18 2 allTables charged2 6 = v6 :=
  second_piece (n:=4) all_exchange (phase5 p) c6_0 c6_1 (fast_value 18 9 9 allTables v5) (by decide +kernel)
end R18K2


theorem refund18_0 [NeZero (ShrincsGolfCandidate.CodeW.Sheet.own 0)] (p : Rules 1 allTables ∧ Rules 2 allTables) :
    LastCharge 0 18 :=
  lateRefund (k:=0) (q:=18) (by decide) (by decide) (by decide) p (R18K1.phase6 p.1) (R18K2.phase6 p.2) (by decide +kernel)

theorem refund18_1 [NeZero (ShrincsGolfCandidate.CodeW.Sheet.own 1)] (p : Rules 1 allTables ∧ Rules 2 allTables) :
    LastCharge 1 18 :=
  lateRefund (k:=1) (q:=18) (by decide) (by decide) (by decide) p (R18K1.phase6 p.1) (R18K2.phase6 p.2) (by decide +kernel)

theorem refund18_2 [NeZero (ShrincsGolfCandidate.CodeW.Sheet.own 2)] (p : Rules 1 allTables ∧ Rules 2 allTables) :
    LastCharge 2 18 :=
  lateRefund (k:=2) (q:=18) (by decide) (by decide) (by decide) p (R18K1.phase6 p.1) (R18K2.phase6 p.2) (by decide +kernel)

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last
