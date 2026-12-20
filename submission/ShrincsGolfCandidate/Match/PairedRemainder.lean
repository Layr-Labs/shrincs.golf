-- 2026-12-19, Kasimir. Apply the two certified low loads.
import ShrincsGolfCandidate.Match.PairedAssembly

import ShrincsGolfCandidate.Match.PairedShort
import ShrincsGolfCandidate.Match.PairedEntryScan

-- 2026-12-19, Kasimir. Apply the smaller common bounds below load seven.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Short
open Mean Pair54.Row Finset
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000

theorem q5u16 : products 16 5 ≤ (6500732990467 : ℚ) / 2^196 :=
  Opening.First.smallCheck (by unfold Pair54.Lane.Route; decide : Pair54.Lane.Route 16)
    Invoice.Fast.paid56 Computed.valid5 (w:=6500732990467) (by decide +kernel)

theorem q5u32 : products 32 5 ≤ (1195532228406 : ℚ) / 2^196 :=
  Opening.First.smallCheck (by unfold Pair54.Lane.Route; decide : Pair54.Lane.Route 32)
    Invoice.Fast.paid56 Computed.valid5 (w:=1195532228406) (by decide +kernel)

theorem q5u64 : products 64 5 ≤ (518019611415 : ℚ) / 2^196 :=
  Opening.First.smallCheck (by unfold Pair54.Lane.Route; decide : Pair54.Lane.Route 64)
    Invoice.Fast.paid56 Computed.valid5 (w:=518019611415) (by decide +kernel)

theorem q6u16 : products 16 6 ≤ (40374643226929 : ℚ) / 2^196 :=
  Opening.First.smallCheck (by unfold Pair54.Lane.Route; decide : Pair54.Lane.Route 16)
    Invoice.Fast.paid66 Computed.valid6 (w:=40374643226929) (by decide +kernel)

theorem q6u32 : products 32 6 ≤ (7017659134074 : ℚ) / 2^196 :=
  Opening.First.smallCheck (by unfold Pair54.Lane.Route; decide : Pair54.Lane.Route 32)
    Invoice.Fast.paid66 Computed.valid6 (w:=7017659134074) (by decide +kernel)

theorem q6u64 : products 64 6 ≤ (2617078829841 : ℚ) / 2^196 :=
  Opening.First.smallCheck (by unfold Pair54.Lane.Route; decide : Pair54.Lane.Route 64)
    Invoice.Fast.paid66 Computed.valid6 (w:=2617078829841) (by decide +kernel)

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Short

namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
open Pair54 Pair54.Row Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan (readBoth)
open ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.CodeW.Paired.Line
open ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Root
open Input KeyW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def UpperRows : Prop :=
  ∀ k < 3, ∀ [NeZero (Sheet.own k)], ∀ q, 7 ≤ q → q ≤ 28 → Gross k q

theorem all_gross (g : UpperRows) (k : ℕ) (hk : k < 3) [NeZero (Sheet.own k)]
    (q : ℕ) (lo : 5 ≤ q) (hi : q ≤ 28) : Gross k q := by
  by_cases big : 7 ≤ q
  · exact g k hk q big hi
  have cases : q = 5 ∨ q = 6 := by omega
  rcases cases with rfl | rfl
  · interval_cases k
    · exact ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Short.q5u16
    · exact ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Short.q5u32
    · exact ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Short.q5u64
  · interval_cases k
    · exact ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Short.q6u16
    · exact ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Short.q6u32
    · exact ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Short.q6u64

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
