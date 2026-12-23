-- Modified 2026-12-18 by Kasimir. Connect the six shared-order checks.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWJ9Bands
import ShrincsGolfCandidate.Match.PairedCarry52
import ShrincsGolfCandidate.Match.PairedGroupD
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Use monotonicity on the two sparse intervals,
-- and the exact first-moment check at each lower load.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live.High.Cache.Paired
open Routes.Joint
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

theorem at52 : Direct.Cap 52 := by
  intro i hi
  interval_cases i
  exacts [PathPass.price0,PathPass.price1,PathPass.price2]

theorem end_ok : EndPrices := by
  intro i hi q lo up
  rw [show CodeW.Sheet.own i = owners i by interval_cases i <;> rfl]
  by_cases a : q ≤ 38
  · rw [ends,if_pos a]
    interval_cases q
    exacts [
      Direct.Q29.cert i hi,
      Direct.Q30.cert i hi,
      Direct.Q31.cert i hi,
      Direct.Q32.cert i hi,
      Direct.Q33.cert i hi,
      Direct.Q34.cert i hi,
      Direct.Q35.cert i hi,
      Direct.Q36.cert i hi,
      Direct.Q37.cert i hi,
      Direct.Q38.cert i hi]
  by_cases b : q ≤ 43
  · rw [ends,if_neg a,if_pos b,show upper i q = upper i 43 by
      unfold upper; rw [if_neg a,if_pos b] <;> rfl]
    exact Direct.Q43.cert i hi
  rw [ends,if_neg a,if_neg b,show upper i q = upper i 52 by
    unfold upper; rw [if_neg a,if_neg b] <;> rfl]
  exact at52 i hi

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch
