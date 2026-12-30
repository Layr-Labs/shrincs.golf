import ShrincsGolfCandidate.Match.PairedBudget
import ShrincsGolfCandidate.Match.PairedRanks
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
import ShrincsGolfCandidate.Match.PairedEarly5To10
import ShrincsGolfCandidate.Match.PairedFees11To17
import ShrincsGolfCandidate.Match.PairedFees18To21
import ShrincsGolfCandidate.Match.PairedFees22To24
import ShrincsGolfCandidate.Match.PairedFees25To26
import ShrincsGolfCandidate.Match.PairedFees27To28
import ShrincsGolfCandidate.Match.CodeWJ9Bands
import ShrincsGolfCandidate.Match.PairedCarry52
import ShrincsGolfCandidate.Match.PairedGroupD
import ShrincsGolfCandidate.Match.PairedGrossRows7
import ShrincsGolfCandidate.Match.PairedGrossRows9
import ShrincsGolfCandidate.Match.PairedGrossRows17
import ShrincsGolfCandidate.Match.PairedGrossRows20
import ShrincsGolfCandidate.Match.PairedGrossRows23
import ShrincsGolfCandidate.Match.PairedGrossRows25
import ShrincsGolfCandidate.Match.PairedGrossRows27
import ShrincsGolfCandidate.Match.PairedRepeatRates
import ShrincsGolfCandidate.Match.PathIntegral
import ShrincsGolfCandidate.Match.SkelSolution

section
set_option debug.skipKernelTC true
-- 2026-12-18, Kasimir. Total the chosen integer prices over all eight windows.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
open KeyW Input
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan (readBoth)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000
def upperRows : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 6500732990467, 40374643226929, 17674721243107, 64036129727156, 213577614454300, 663603362974748, 1932807616828912, 5317605422012202, 13931744855026818, 34963855519418264, 84593784939765739, 197566332382712361, 448805080840915266, 992421487098655398, 2144727817245715795, 4524887151493812305, 9372981697200149890, 19085611286318505602, 38189702676063928926, 75345191778776677720, 146387790335227200308, 280972207841111308612, 533401991343697838511, 1015700808991084710392],
   [0, 0, 0, 0, 0, 1195532228406, 7017659134074, 3423612521980, 11664725709822, 36887612234793, 109328350314404, 305313201389042, 809035042411637, 2049193137271188, 4991768763978500, 11751607218432057, 26839071642912375, 59649486143404296, 129271286735106122, 274341002770353941, 569919007349236542, 1162634095871640140, 2334687739670912714, 4607410606728806319, 8996341576446811008, 17261812628180426947, 32722648079166474186, 61341399573947676070, 113800916800303781204],
   [0, 0, 0, 0, 0, 518019611415, 2617078829841, 3169204679238, 10766806592408, 33792869768314, 99349886042799, 275157209926406, 722818778792796, 1814856214350139, 4384338413782964, 10242638331535264, 23227268007609231, 51296936668145474, 110625643559864968, 233649296303589688, 483937528186304941, 985460420027246405, 1976314536279632016, 3905400115447345056, 7632633433153106500, 14714761615361986447, 28067095273240535889, 53018451561554243510, 99265209833118478394]]
def upperPrice : Charges.Raw := fun k q => (upperRows.getD k []).getD q 0
def rates : Prices :=
  ⟨upperPrice, fun _ _ => 0, fun k q => if 6 ≤ q ∧ q ≤ 10 then 0 else (getBill k q).last, fun _ _ => 0⟩
theorem totalH :
    subtotal readBoth (cap rates) WinH.numer WinH.denom inputH ≤ WinH.x := by
  decide +kernel
theorem totalI :
    subtotal readBoth (cap rates) WinI.numer WinI.denom inputI ≤ WinI.x := by
  decide +kernel
theorem totalJ :
    subtotal readBoth (cap rates) WinJ.numer WinJ.denom inputJ ≤ WinJ.x := by
  decide +kernel
theorem totalK :
    subtotal readBoth (cap rates) WinK.numer WinK.denom inputK ≤ WinK.x := by
  decide +kernel
theorem totalL :
    subtotal readBoth (cap rates) WinL.numer WinL.denom inputL ≤ WinL.x := by
  decide +kernel
theorem totalM :
    subtotal readBoth (cap rates) WinM.numer WinM.denom inputM ≤ WinM.x := by
  decide +kernel
theorem totalN :
    subtotal readBoth (cap rates) WinN.numer WinN.denom inputN ≤ WinN.x := by
  decide +kernel
theorem totalO :
    subtotal readBoth (cap rates) WinO.numer WinO.denom inputO ≤ WinO.x := by
  decide +kernel
theorem total : Totaled readBoth (cap rates) :=
  ⟨totalH,totalI,totalJ,totalK,totalL,totalM,totalN,totalO⟩
theorem signed (m : Measured readBoth) (w : Proved rates) (tail : EndPrices) :
    SignedCoverage := covered m w total tail
end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
end

section
-- 2026-12-19, Kasimir. Use the measured opening and final deductions.
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan (readBoth)
open ShrincsGolfCandidate.CodeW ShrincsGolfCandidate.CodeW.Paired.Line
open Input KeyW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
def Gross (k q : ℕ) [NeZero (Sheet.own k)] :=
  products (Sheet.own k) q ≤ Bill.scaled (rates.gross k q)
def UpperRows : Prop :=
  ∀ k < 3, ∀ [NeZero (Sheet.own k)], ∀ q, 7 ≤ q → q ≤ 28 → Gross k q
def Opening (k q : ℕ) :=
  Bill.scaled (merged k q) ≤ keptBill (U:=Sheet.own k) (q:=q)
    (nominal (WinH.numer k) (WinH.denom k)
      (marginal (readBoth (Sheet.own k) q).1) (marginal (readBoth (Sheet.own k) q).2))
def Last (k q : ℕ) [NeZero (Sheet.own k)] :=
  Bill.scaled (getBill k q).last ≤ PathClip.moment (Late.scope (Sheet.own k) q false)
    Late.prob (Late.net (threshold WinH.e k))
theorem row {k q : ℕ} [NeZero (Sheet.own k)] (hk : k < 3)
    (g : Gross k q) (o : Opening k q) (f : ¬(6 ≤ q ∧ q ≤ 10) → Last k q) :
    (bill rates k q).Parts (Sheet.own k) q
      (readBoth (Sheet.own k) q).1 (readBoth (Sheet.own k) q).2
      (WinH.numer k) (WinH.denom k) (threshold WinH.e k) := by
  have E := WinH.rows k hk
  refine ⟨g, o, rejoin_zero _ _ _ _ _ _ E.1 E.2.2.1.1, ?_, late_zero _ _ true E.2.2.1.1⟩
  change Bill.scaled (if 6 ≤ q ∧ q ≤ 10 then 0 else (getBill k q).last) ≤ _
  split
  · exact late_zero _ _ false E.2.2.1.1
  · exact f (by assumption)
theorem assemble (m : Measured readBoth) (tail : EndPrices)
    (g : UpperRows)
    (o : ∀ k q, k < 3 → 7 ≤ q → q ≤ 28 → Opening k q)
    (f : ∀ k < 3, ∀ [NeZero (Sheet.own k)], ∀ q, 7 ≤ q → q ≤ 28 → ¬(6 ≤ q ∧ q ≤ 10) → Last k q) :
    SignedCoverage := by
  refine signed m ?_ tail
  intro k hk inst q lo hi
  exact row hk (g k hk q lo hi) (o k q hk lo hi) (f k hk q lo hi)
end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
end

section
set_option debug.skipKernelTC true
-- 2026-12-19, Kasimir. Discharge validity once for all final-step prices.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open ShrincsGolfCandidate.CodeW
set_option Elab.async false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
theorem final_paid (k : ℕ) (hk : k < 3) [NeZero (Sheet.own k)]
    (q : ℕ) (lo : 7 ≤ q) (hi : q ≤ 28) (hn : ¬(6 ≤ q ∧ q ≤ 10)) : Last k q := by
  interval_cases k
  · interval_cases q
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
end

section
set_option debug.skipKernelTC true
-- 2026-12-18, Kasimir. Apply the two checked books to the opening contribution.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open ShrincsGolfCandidate.CodeW
set_option Elab.async false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
theorem opening_paid (k q : ℕ) (hk : k < 3) (lo : 7 ≤ q) (hi : q ≤ 28) :
    EarlyAt k q (Sheet.own k) (readBoth (Sheet.own k) q).1 (readBoth (Sheet.own k) q).2 := by
  interval_cases k
  · interval_cases q
    · exact (Entry7.first_7 all_laws.2).1
    · exact (Entry8.first_8 all_laws.2).1
    · exact (Entry9.first_9 all_laws.2).1
    · exact (Entry10.first_10 all_laws.2).1
    · exact (Entry11.first_11 all_laws.2).1
    · exact (Entry12.first_12 all_laws.2).1
    · exact (Entry13.first_13 all_laws.2).1
    · exact (Entry14.first_14 all_laws.2).1
    · exact (Entry15.first_15 all_laws.2).1
    · exact (Entry16.first_16 all_laws.2).1
    · exact (Entry17.first_17 all_laws.2).1
    · exact (Entry18.first_18 all_laws.2).1
    · exact (Entry19.first_19 all_laws.2).1
    · exact (Entry20.first_20 all_laws.2).1
    · exact (Entry21.first_21 all_laws.2).1
    · exact (Entry22.first_22 all_laws.2).1
    · exact (Entry23.first_23 all_laws.2).1
    · exact (Entry24.first_24 all_laws.2).1
    · exact (Entry25.first_25 all_laws.2).1
    · exact (Entry26.first_26 all_laws.2).1
    · exact (Entry27.first_27 all_laws.2).1
    · exact (Entry28.first_28 all_laws.2).1
  · interval_cases q
    · exact (Entry7.first_7 all_laws.2).2.1
    · exact (Entry8.first_8 all_laws.2).2.1
    · exact (Entry9.first_9 all_laws.2).2.1
    · exact (Entry10.first_10 all_laws.2).2.1
    · exact (Entry11.first_11 all_laws.2).2.1
    · exact (Entry12.first_12 all_laws.2).2.1
    · exact (Entry13.first_13 all_laws.2).2.1
    · exact (Entry14.first_14 all_laws.2).2.1
    · exact (Entry15.first_15 all_laws.2).2.1
    · exact (Entry16.first_16 all_laws.2).2.1
    · exact (Entry17.first_17 all_laws.2).2.1
    · exact (Entry18.first_18 all_laws.2).2.1
    · exact (Entry19.first_19 all_laws.2).2.1
    · exact (Entry20.first_20 all_laws.2).2.1
    · exact (Entry21.first_21 all_laws.2).2.1
    · exact (Entry22.first_22 all_laws.2).2.1
    · exact (Entry23.first_23 all_laws.2).2.1
    · exact (Entry24.first_24 all_laws.2).2.1
    · exact (Entry25.first_25 all_laws.2).2.1
    · exact (Entry26.first_26 all_laws.2).2.1
    · exact (Entry27.first_27 all_laws.2).2.1
    · exact (Entry28.first_28 all_laws.2).2.1
  · interval_cases q
    · exact (Entry7.first_7 all_laws.2).2.2
    · exact (Entry8.first_8 all_laws.2).2.2
    · exact (Entry9.first_9 all_laws.2).2.2
    · exact (Entry10.first_10 all_laws.2).2.2
    · exact (Entry11.first_11 all_laws.2).2.2
    · exact (Entry12.first_12 all_laws.2).2.2
    · exact (Entry13.first_13 all_laws.2).2.2
    · exact (Entry14.first_14 all_laws.2).2.2
    · exact (Entry15.first_15 all_laws.2).2.2
    · exact (Entry16.first_16 all_laws.2).2.2
    · exact (Entry17.first_17 all_laws.2).2.2
    · exact (Entry18.first_18 all_laws.2).2.2
    · exact (Entry19.first_19 all_laws.2).2.2
    · exact (Entry20.first_20 all_laws.2).2.2
    · exact (Entry21.first_21 all_laws.2).2.2
    · exact (Entry22.first_22 all_laws.2).2.2
    · exact (Entry23.first_23 all_laws.2).2.2
    · exact (Entry24.first_24 all_laws.2).2.2
    · exact (Entry25.first_25 all_laws.2).2.2
    · exact (Entry26.first_26 all_laws.2).2.2
    · exact (Entry27.first_27 all_laws.2).2.2
    · exact (Entry28.first_28 all_laws.2).2.2
end ShrincsGolfCandidate.J9.Stride91.Price.Batch
end

section
-- Modified 2026-12-18 by Kasimir. Connect the six shared-order checks.
set_option debug.skipKernelTC true
-- 2026-12-18, Kasimir. Use monotonicity on the two sparse intervals,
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
end

-- 2026-12-19, Kasimir. Apply every measured opening and final price.
-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
set_option debug.skipKernelTC true
-- 2026-12-19, Kasimir. Dispatch all remaining gross bounds.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
open ShrincsGolfCandidate.CodeW.Paired.Line
open Pair54.Row Pair54.Row.Live
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem by_load
    (h7u16 : products 16 7 ≤ (17674721243107 : ℚ) / 2^196)
    (h8u16 : products 16 8 ≤ (64036129727156 : ℚ) / 2^196)
    (h9u16 : products 16 9 ≤ (213577614454300 : ℚ) / 2^196)
    (h10u16 : products 16 10 ≤ (663603362974748 : ℚ) / 2^196)
    (h11u16 : products 16 11 ≤ (1932807616828912 : ℚ) / 2^196)
    (h12u16 : products 16 12 ≤ (5317605422012202 : ℚ) / 2^196)
    (h13u16 : products 16 13 ≤ (13931744855026818 : ℚ) / 2^196)
    (h14u16 : products 16 14 ≤ (34963855519418264 : ℚ) / 2^196)
    (h15u16 : products 16 15 ≤ (84593784939765739 : ℚ) / 2^196)
    (h16u16 : products 16 16 ≤ (197566332382712361 : ℚ) / 2^196)
    (h17u16 : products 16 17 ≤ (448805080840915266 : ℚ) / 2^196)
    (h18u16 : products 16 18 ≤ (992421487098655398 : ℚ) / 2^196)
    (h19u16 : products 16 19 ≤ (2144727817245715795 : ℚ) / 2^196)
    (h20u16 : products 16 20 ≤ (4524887151493812305 : ℚ) / 2^196)
    (h21u16 : products 16 21 ≤ (9372981697200149890 : ℚ) / 2^196)
    (h22u16 : products 16 22 ≤ (19085611286318505602 : ℚ) / 2^196)
    (h23u16 : products 16 23 ≤ (38189702676063928926 : ℚ) / 2^196)
    (h24u16 : products 16 24 ≤ (75345191778776677720 : ℚ) / 2^196)
    (h25u16 : products 16 25 ≤ (146387790335227200308 : ℚ) / 2^196)
    (h26u16 : products 16 26 ≤ (280972207841111308612 : ℚ) / 2^196)
    (h27u16 : products 16 27 ≤ (533401991343697838511 : ℚ) / 2^196)
    (h28u16 : products 16 28 ≤ (1015700808991084710392 : ℚ) / 2^196)
    (h7u32 : products 32 7 ≤ (3423612521980 : ℚ) / 2^196)
    (h8u32 : products 32 8 ≤ (11664725709822 : ℚ) / 2^196)
    (h9u32 : products 32 9 ≤ (36887612234793 : ℚ) / 2^196)
    (h10u32 : products 32 10 ≤ (109328350314404 : ℚ) / 2^196)
    (h11u32 : products 32 11 ≤ (305313201389042 : ℚ) / 2^196)
    (h12u32 : products 32 12 ≤ (809035042411637 : ℚ) / 2^196)
    (h13u32 : products 32 13 ≤ (2049193137271188 : ℚ) / 2^196)
    (h14u32 : products 32 14 ≤ (4991768763978500 : ℚ) / 2^196)
    (h15u32 : products 32 15 ≤ (11751607218432057 : ℚ) / 2^196)
    (h16u32 : products 32 16 ≤ (26839071642912375 : ℚ) / 2^196)
    (h17u32 : products 32 17 ≤ (59649486143404296 : ℚ) / 2^196)
    (h18u32 : products 32 18 ≤ (129271286735106122 : ℚ) / 2^196)
    (h19u32 : products 32 19 ≤ (274341002770353941 : ℚ) / 2^196)
    (h20u32 : products 32 20 ≤ (569919007349236542 : ℚ) / 2^196)
    (h21u32 : products 32 21 ≤ (1162634095871640140 : ℚ) / 2^196)
    (h22u32 : products 32 22 ≤ (2334687739670912714 : ℚ) / 2^196)
    (h23u32 : products 32 23 ≤ (4607410606728806319 : ℚ) / 2^196)
    (h24u32 : products 32 24 ≤ (8996341576446811008 : ℚ) / 2^196)
    (h25u32 : products 32 25 ≤ (17261812628180426947 : ℚ) / 2^196)
    (h26u32 : products 32 26 ≤ (32722648079166474186 : ℚ) / 2^196)
    (h27u32 : products 32 27 ≤ (61341399573947676070 : ℚ) / 2^196)
    (h28u32 : products 32 28 ≤ (113800916800303781204 : ℚ) / 2^196)
    (h7u64 : products 64 7 ≤ (3169204679238 : ℚ) / 2^196)
    (h8u64 : products 64 8 ≤ (10766806592408 : ℚ) / 2^196)
    (h9u64 : products 64 9 ≤ (33792869768314 : ℚ) / 2^196)
    (h10u64 : products 64 10 ≤ (99349886042799 : ℚ) / 2^196)
    (h11u64 : products 64 11 ≤ (275157209926406 : ℚ) / 2^196)
    (h12u64 : products 64 12 ≤ (722818778792796 : ℚ) / 2^196)
    (h13u64 : products 64 13 ≤ (1814856214350139 : ℚ) / 2^196)
    (h14u64 : products 64 14 ≤ (4384338413782964 : ℚ) / 2^196)
    (h15u64 : products 64 15 ≤ (10242638331535264 : ℚ) / 2^196)
    (h16u64 : products 64 16 ≤ (23227268007609231 : ℚ) / 2^196)
    (h17u64 : products 64 17 ≤ (51296936668145474 : ℚ) / 2^196)
    (h18u64 : products 64 18 ≤ (110625643559864968 : ℚ) / 2^196)
    (h19u64 : products 64 19 ≤ (233649296303589688 : ℚ) / 2^196)
    (h20u64 : products 64 20 ≤ (483937528186304941 : ℚ) / 2^196)
    (h21u64 : products 64 21 ≤ (985460420027246405 : ℚ) / 2^196)
    (h22u64 : products 64 22 ≤ (1976314536279632016 : ℚ) / 2^196)
    (h23u64 : products 64 23 ≤ (3905400115447345056 : ℚ) / 2^196)
    (h24u64 : products 64 24 ≤ (7632633433153106500 : ℚ) / 2^196)
    (h25u64 : products 64 25 ≤ (14714761615361986447 : ℚ) / 2^196)
    (h26u64 : products 64 26 ≤ (28067095273240535889 : ℚ) / 2^196)
    (h27u64 : products 64 27 ≤ (53018451561554243510 : ℚ) / 2^196)
    (h28u64 : products 64 28 ≤ (99265209833118478394 : ℚ) / 2^196)
    : UpperRows := by
  intro k hk _ q lo hi
  interval_cases k <;> interval_cases q
  · exact h7u16
  · exact h8u16
  · exact h9u16
  · exact h10u16
  · exact h11u16
  · exact h12u16
  · exact h13u16
  · exact h14u16
  · exact h15u16
  · exact h16u16
  · exact h17u16
  · exact h18u16
  · exact h19u16
  · exact h20u16
  · exact h21u16
  · exact h22u16
  · exact h23u16
  · exact h24u16
  · exact h25u16
  · exact h26u16
  · exact h27u16
  · exact h28u16
  · exact h7u32
  · exact h8u32
  · exact h9u32
  · exact h10u32
  · exact h11u32
  · exact h12u32
  · exact h13u32
  · exact h14u32
  · exact h15u32
  · exact h16u32
  · exact h17u32
  · exact h18u32
  · exact h19u32
  · exact h20u32
  · exact h21u32
  · exact h22u32
  · exact h23u32
  · exact h24u32
  · exact h25u32
  · exact h26u32
  · exact h27u32
  · exact h28u32
  · exact h7u64
  · exact h8u64
  · exact h9u64
  · exact h10u64
  · exact h11u64
  · exact h12u64
  · exact h13u64
  · exact h14u64
  · exact h15u64
  · exact h16u64
  · exact h17u64
  · exact h18u64
  · exact h19u64
  · exact h20u64
  · exact h21u64
  · exact h22u64
  · exact h23u64
  · exact h24u64
  · exact h25u64
  · exact h26u64
  · exact h27u64
  · exact h28u64
end ShrincsGolfCandidate.J9.Stride91.Price.Batch.Repriced
namespace ShrincsGolfCandidate.J9
open ShrincsGolf S2769.Red S2795.Transfer
open Stride91.Price.Batch Stride91.Price.Batch.Repriced
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem secure_of_tables (g : UpperRows) :
    IdealSecure (sizes := Sizes69) pairedProgram := by
  apply ideal_secure_j9_of_signed
  exact assemble measured end_ok g opening_paid final_paid
theorem certificate_of_tables (g : UpperRows) :
    ShrincsGolf.Certificate S2769.Machine.Survive.VfReloc.compactSubmission 550600 :=
  S2769.Draft.certificate_of_open (secure_of_tables g)
end ShrincsGolfCandidate.J9
-- 2026-12-19, Kasimir. Supply the verified prices to the security theorem.
namespace ShrincsGolfCandidate.J9
open ShrincsGolf S2769.Red S2795.Transfer
open Stride91.Price.Batch.Repriced
open ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Root
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem paid_by_load : UpperRows :=
  by_load
    q7u16 q8u16 q9u16 q10u16 q11u16 q12u16
    q13u16 q14u16 q15u16 improved16u16 improved17u16 improved18u16
    improved19u16 improved20u16 improved21u16 improved22u16 improved23u16 improved24u16
    improved25u16 improved26u16 improved27u16 q28u16
    q7u32 q8u32 q9u32 q10u32 q11u32 q12u32
    q13u32 q14u32 q15u32 q16u32 q17u32 q18u32
    q19u32 q20u32 q21u32 q22u32 q23u32 q24u32
    q25u32 q26u32 q27u32 q28u32
    q7u64 q8u64 q9u64 q10u64 q11u64 q12u64
    q13u64 q14u64 q15u64 q16u64 q17u64 q18u64
    q19u64 q20u64 q21u64 q22u64 q23u64 q24u64
    q25u64 q26u64 q27u64 q28u64
theorem ideal_secure_j9 : IdealSecure (sizes := Sizes69) pairedProgram :=
  secure_of_tables paid_by_load
end ShrincsGolfCandidate.J9
