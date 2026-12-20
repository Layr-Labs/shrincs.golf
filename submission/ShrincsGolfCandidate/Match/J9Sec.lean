-- 2026-12-19, Kasimir. Apply every measured opening and final price.
import ShrincsGolfCandidate.Match.PairedRemainder
import ShrincsGolfCandidate.Match.PairedOpeningPaid
import ShrincsGolfCandidate.Match.PairedFinalPaid
import ShrincsGolfCandidate.Match.PairedGrossRows7
import ShrincsGolfCandidate.Match.PairedGrossRows9
import ShrincsGolfCandidate.Match.PairedGrossRows17
import ShrincsGolfCandidate.Match.PairedGrossRows20
import ShrincsGolfCandidate.Match.PairedGrossRows23
import ShrincsGolfCandidate.Match.PairedGrossRows25
import ShrincsGolfCandidate.Match.PairedGrossRows27
import ShrincsGolfCandidate.Match.PairedRepeatRates
-- Modified 2026-12-18 by Kasimir for the paired digest law and encoded program.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.CodeWJ9Prices
import ShrincsGolfCandidate.Match.PathIntegral
import ShrincsGolfCandidate.Match.SkelSolution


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
open Stride91.Price.Batch
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan (readBoth)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Apply the checked prices for loads 29 through 52, together with the
two remaining finite families of inequalities at loads 5 through 28. -/
theorem Stride91.winBillJ9Signed (m : Measured readBoth) (w : Witnesses) :
    Stride91.SignedCoverage := route_coverage m end_ok w

theorem ideal_secure_j9_of_rows (m : Measured readBoth) (w : Witnesses) :
    IdealSecure (sizes := Sizes69) pairedProgram :=
  ideal_secure_j9_of_signed (Stride91.winBillJ9Signed m w)

theorem certificate_of_rows (m : Measured readBoth) (w : Witnesses) :
    ShrincsGolf.Certificate S2769.Machine.Survive.submission69 550600 :=
  S2769.Draft.certificate_of_open (ideal_secure_j9_of_rows m w)

end ShrincsGolfCandidate.J9

namespace ShrincsGolfCandidate.J9
open ShrincsGolf S2769.Red S2795.Transfer
open Stride91.Price.Batch Stride91.Price.Batch.Repriced
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem secure_of_tables (g : UpperRows) :
    IdealSecure (sizes := Sizes69) pairedProgram := by
  apply ideal_secure_j9_of_signed
  exact assemble measured end_ok (all_gross g) opening_paid final_paid

theorem certificate_of_tables (g : UpperRows) :
    ShrincsGolf.Certificate S2769.Machine.Survive.submission69 550600 :=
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
