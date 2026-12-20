import ShrincsGolfCandidate.Match.PairedAssembly
import ShrincsGolfCandidate.Match.PairedRanks
import ShrincsGolfCandidate.Match.PairedLast5
import ShrincsGolfCandidate.Match.PairedLast18
import ShrincsGolfCandidate.Match.PairedSweep11
import ShrincsGolfCandidate.Match.PairedSweep12
import ShrincsGolfCandidate.Match.PairedSweep13
import ShrincsGolfCandidate.Match.PairedSweep14
import ShrincsGolfCandidate.Match.PairedSweep15
import ShrincsGolfCandidate.Match.PairedSweep16
import ShrincsGolfCandidate.Match.PairedSweep17
import ShrincsGolfCandidate.Match.PairedSweep19
import ShrincsGolfCandidate.Match.PairedSweep20
import ShrincsGolfCandidate.Match.PairedHighRefunds

-- 2026-12-19, Kasimir. Discharge validity once for all final-step prices.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open ShrincsGolfCandidate.CodeW
set_option Elab.async false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

theorem final_paid (k : ℕ) (hk : k < 3) [NeZero (Sheet.own k)]
    (q : ℕ) (lo : 5 ≤ q) (hi : q ≤ 28) (hn : ¬(6 ≤ q ∧ q ≤ 10)) : Last k q := by
  interval_cases k
  · interval_cases q
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund5_0 all_laws
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund11_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund12_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund13_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund14_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund15_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund16_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund17_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund18_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund19_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund20_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund21_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund22_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund23_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund24_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund25_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund26_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund27_0 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund28_0 all_laws
  · interval_cases q
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund5_1 all_laws
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund11_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund12_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund13_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund14_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund15_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund16_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund17_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund18_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund19_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund20_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund21_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund22_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund23_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund24_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund25_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund26_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund27_1 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund28_1 all_laws
  · interval_cases q
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund5_2 all_laws
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · exact False.elim (hn (by decide))
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund11_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund12_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund13_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund14_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund15_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund16_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund17_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund18_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund19_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund20_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund21_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund22_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund23_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund24_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund25_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund26_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund27_2 all_laws
    · exact Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan.Last.refund28_2 all_laws

end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
