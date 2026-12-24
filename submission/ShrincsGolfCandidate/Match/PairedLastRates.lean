-- 2026-12-18, Kasimir. Verify every input for the last-leaf branch.
-- Candidate numerals use Pair54.Split.proofTable from S54W.Project
-- (PiHiker from matejbester PR 974). All comparisons are kernel proofs.
import ShrincsGolfCandidate.Match.PairedLastBook
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. All verified price matrices for one power.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

lateFees fees80 1 8 0
theorem fee80_0 : checkPiece fees80 (settled prepaidTable tables1 1) 8 0 0 = true := by decide +kernel
theorem fee80_1 : checkPiece fees80 (settled prepaidTable tables1 1) 8 0 1 = true := by decide +kernel
theorem fee80_2 : checkPiece fees80 (settled prepaidTable tables1 1) 8 0 2 = true := by decide +kernel
theorem fee80_3 : checkPiece fees80 (settled prepaidTable tables1 1) 8 0 3 = true := by decide +kernel
theorem fee80_4 : checkPiece fees80 (settled prepaidTable tables1 1) 8 0 4 = true := by decide +kernel
theorem fee80_5 : checkPiece fees80 (settled prepaidTable tables1 1) 8 0 5 = true := by decide +kernel
theorem fee80_6 : checkPiece fees80 (settled prepaidTable tables1 1) 8 0 6 = true := by decide +kernel
theorem agreement80 : Agrees fees80 (compiled tables1 1) 8 0 := by
  apply settle_grid prepaid_ok
  intro a ha
  interval_cases a
  · exact fee80_0
  · exact fee80_1
  · exact fee80_2
  · exact fee80_3
  · exact fee80_4
  · exact fee80_5
  · exact fee80_6
lateFees fees90 1 9 0
theorem fee90_0 : checkPiece fees90 (settled prepaidTable tables1 1) 9 0 0 = true := by decide +kernel
theorem fee90_1 : checkPiece fees90 (settled prepaidTable tables1 1) 9 0 1 = true := by decide +kernel
theorem fee90_2 : checkPiece fees90 (settled prepaidTable tables1 1) 9 0 2 = true := by decide +kernel
theorem fee90_3 : checkPiece fees90 (settled prepaidTable tables1 1) 9 0 3 = true := by decide +kernel
theorem fee90_4 : checkPiece fees90 (settled prepaidTable tables1 1) 9 0 4 = true := by decide +kernel
theorem fee90_5 : checkPiece fees90 (settled prepaidTable tables1 1) 9 0 5 = true := by decide +kernel
theorem fee90_6 : checkPiece fees90 (settled prepaidTable tables1 1) 9 0 6 = true := by decide +kernel
theorem agreement90 : Agrees fees90 (compiled tables1 1) 9 0 := by
  apply settle_grid prepaid_ok
  intro a ha
  interval_cases a
  · exact fee90_0
  · exact fee90_1
  · exact fee90_2
  · exact fee90_3
  · exact fee90_4
  · exact fee90_5
  · exact fee90_6
noncomputable def charged1 := keyed1 fees80 fees90
theorem fees_ready1 : Certified tagScore 1 charged1 :=
  cert_one (issued ready1) agreement80 agreement90
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear

-- 2026-12-18, Kasimir. All verified price matrices for one power.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
open Pair54 Pair54.Row.Live High.Cache High.Cache.Paired
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

lateFees fees88 2 8 8
theorem fee88_0 : checkPiece fees88 (settled prepaidTable tables2 2) 8 8 0 = true := by decide +kernel
theorem fee88_1 : checkPiece fees88 (settled prepaidTable tables2 2) 8 8 1 = true := by decide +kernel
theorem fee88_2 : checkPiece fees88 (settled prepaidTable tables2 2) 8 8 2 = true := by decide +kernel
theorem fee88_3 : checkPiece fees88 (settled prepaidTable tables2 2) 8 8 3 = true := by decide +kernel
theorem fee88_4 : checkPiece fees88 (settled prepaidTable tables2 2) 8 8 4 = true := by decide +kernel
theorem fee88_5 : checkPiece fees88 (settled prepaidTable tables2 2) 8 8 5 = true := by decide +kernel
theorem fee88_6 : checkPiece fees88 (settled prepaidTable tables2 2) 8 8 6 = true := by decide +kernel
theorem agreement88 : Agrees fees88 (compiled tables2 2) 8 8 := by
  apply settle_grid prepaid_ok
  intro a ha
  interval_cases a
  · exact fee88_0
  · exact fee88_1
  · exact fee88_2
  · exact fee88_3
  · exact fee88_4
  · exact fee88_5
  · exact fee88_6
lateFees fees89 2 8 9
theorem fee89_0 : checkPiece fees89 (settled prepaidTable tables2 2) 8 9 0 = true := by decide +kernel
theorem fee89_1 : checkPiece fees89 (settled prepaidTable tables2 2) 8 9 1 = true := by decide +kernel
theorem fee89_2 : checkPiece fees89 (settled prepaidTable tables2 2) 8 9 2 = true := by decide +kernel
theorem fee89_3 : checkPiece fees89 (settled prepaidTable tables2 2) 8 9 3 = true := by decide +kernel
theorem fee89_4 : checkPiece fees89 (settled prepaidTable tables2 2) 8 9 4 = true := by decide +kernel
theorem fee89_5 : checkPiece fees89 (settled prepaidTable tables2 2) 8 9 5 = true := by decide +kernel
theorem fee89_6 : checkPiece fees89 (settled prepaidTable tables2 2) 8 9 6 = true := by decide +kernel
theorem agreement89 : Agrees fees89 (compiled tables2 2) 8 9 := by
  apply settle_grid prepaid_ok
  intro a ha
  interval_cases a
  · exact fee89_0
  · exact fee89_1
  · exact fee89_2
  · exact fee89_3
  · exact fee89_4
  · exact fee89_5
  · exact fee89_6
lateFees fees98 2 9 8
theorem fee98_0 : checkPiece fees98 (settled prepaidTable tables2 2) 9 8 0 = true := by decide +kernel
theorem fee98_1 : checkPiece fees98 (settled prepaidTable tables2 2) 9 8 1 = true := by decide +kernel
theorem fee98_2 : checkPiece fees98 (settled prepaidTable tables2 2) 9 8 2 = true := by decide +kernel
theorem fee98_3 : checkPiece fees98 (settled prepaidTable tables2 2) 9 8 3 = true := by decide +kernel
theorem fee98_4 : checkPiece fees98 (settled prepaidTable tables2 2) 9 8 4 = true := by decide +kernel
theorem fee98_5 : checkPiece fees98 (settled prepaidTable tables2 2) 9 8 5 = true := by decide +kernel
theorem fee98_6 : checkPiece fees98 (settled prepaidTable tables2 2) 9 8 6 = true := by decide +kernel
theorem agreement98 : Agrees fees98 (compiled tables2 2) 9 8 := by
  apply settle_grid prepaid_ok
  intro a ha
  interval_cases a
  · exact fee98_0
  · exact fee98_1
  · exact fee98_2
  · exact fee98_3
  · exact fee98_4
  · exact fee98_5
  · exact fee98_6
lateFees fees99 2 9 9
theorem fee99_0 : checkPiece fees99 (settled prepaidTable tables2 2) 9 9 0 = true := by decide +kernel
theorem fee99_1 : checkPiece fees99 (settled prepaidTable tables2 2) 9 9 1 = true := by decide +kernel
theorem fee99_2 : checkPiece fees99 (settled prepaidTable tables2 2) 9 9 2 = true := by decide +kernel
theorem fee99_3 : checkPiece fees99 (settled prepaidTable tables2 2) 9 9 3 = true := by decide +kernel
theorem fee99_4 : checkPiece fees99 (settled prepaidTable tables2 2) 9 9 4 = true := by decide +kernel
theorem fee99_5 : checkPiece fees99 (settled prepaidTable tables2 2) 9 9 5 = true := by decide +kernel
theorem fee99_6 : checkPiece fees99 (settled prepaidTable tables2 2) 9 9 6 = true := by decide +kernel
theorem agreement99 : Agrees fees99 (compiled tables2 2) 9 9 := by
  apply settle_grid prepaid_ok
  intro a ha
  interval_cases a
  · exact fee99_0
  · exact fee99_1
  · exact fee99_2
  · exact fee99_3
  · exact fee99_4
  · exact fee99_5
  · exact fee99_6
noncomputable def charged2 := keyed2 fees88 fees89 fees98 fees99
theorem fees_ready2 : Certified tagScore 2 charged2 :=
  cert_two (issued ready2) agreement88 agreement89 agreement98 agreement99
end ShrincsGolfCandidate.CodeW.Paired.Line.Late.Rear
