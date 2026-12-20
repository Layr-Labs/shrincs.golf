-- 2026-12-18, Kasimir. Split the paired coverage proofs by load.
-- 2026-12-18, Kasimir. Added paired finite averages for this table.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.PairedRange9
import ShrincsGolfCandidate.Match.PairedRange13
import ShrincsGolfCandidate.Match.PairedRange16

-- 2026-12-18, Kasimir. Removed the independent high-load decisions.
-- The corresponding paired checks are in PairedGroupA through
-- PairedGroupD, PairedBands52 and PairedCarry52.

-- 2026-12-18, Kasimir. Check all five order patterns for the two moments.
-- Uses CodeWHighRows and CodeWHighPack by PiHiker and matejbester (#974).

namespace Pair54.Row.Live.High.Cache.Paired
open Flow Pack
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

theorem okB1 : frontOK 9 0 frontB = true := by decide +kernel
theorem okB2 : rearOK 9 0 rearB = true := by decide +kernel
theorem okAA1 : frontOK 8 8 frontAA = true := by decide +kernel
theorem okAA2 : rearOK 8 8 rearAA = true := by decide +kernel
theorem okAB1 : frontOK 8 9 frontAB = true := by decide +kernel
theorem okAB2 : rearOK 8 9 rearAB = true := by decide +kernel
theorem okBB1 : frontOK 9 9 frontBB = true := by decide +kernel
theorem okBB2 : rearOK 9 9 rearBB = true := by decide +kernel

/-- All five pairs meet the same per-cell and total rounding bounds. -/
structure Checked (e f : ℕ) (T U : Rows) : Prop where
  first : frontOK e f T = true
  second : rearOK e f U = true
  boundF : bounded 1 T = true
  boundR : rearBound U = true

theorem checkedA : Checked 8 0 frontA rearA := ⟨okA1, okA2, by decide +kernel, by decide +kernel⟩
theorem checkedB : Checked 9 0 frontB rearB := ⟨okB1, okB2, by decide +kernel, by decide +kernel⟩
theorem checkedAA : Checked 8 8 frontAA rearAA := ⟨okAA1, okAA2, by decide +kernel, by decide +kernel⟩
theorem checkedAB : Checked 8 9 frontAB rearAB := ⟨okAB1, okAB2, by decide +kernel, by decide +kernel⟩
theorem checkedBB : Checked 9 9 frontBB rearBB := ⟨okBB1, okBB2, by decide +kernel, by decide +kernel⟩

end Pair54.Row.Live.High.Cache.Paired
