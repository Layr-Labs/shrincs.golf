import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedEntry16
import ShrincsGolfCandidate.Match.PairedEntryPrice
import ShrincsGolfCandidate.Match.PairedSharedRules
import ShrincsGolfCandidate.Match.PairedEntry18
import ShrincsGolfCandidate.Match.PairedEntry19

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 16.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step166 leaf16 16

theorem verified16 : Verified 16 step166 leaf16 :=
  Plan.leaf_verified (leafCuts%[5,7,9,11,12,13])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 16.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf16 first16 16

theorem signed16 : Signed 16 leaf16 first16 :=
  leafCuts%[6,11,15]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 16.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf16 single16 rates16 16

theorem checked16 : Board.Valid 16 leaf16 rates16 Computed.batch16 :=
  leafCuts%[8]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 16.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates16 diag16 16

theorem confirmed16 : Ridge.Valid 16 rates16 diag16 :=
  leafCuts%[4,7,9,10,11,12,13,14,15]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Second distinct-root contribution for load 16.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step166 reserve16 16

theorem tableCheck16 : Y.Plan.Witness 16 Invoice.Fast.step166 reserve16 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

theorem y16u16 (T : Computed.Book) : group 16 16 2
    (meeting 16 (Rated.listed 16 16 Invoice.Fast.step166 Rated.leaf16 T) 16) * 2^196 ≤
    79924024860543546 * (16 * (64^16 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=16) tableCheck16 (.inl rfl) (by decide) Rated.leaf16 T _ ?_
  decide +kernel

theorem y16u32 (T : Computed.Book) : group 32 16 2
    (meeting 32 (Rated.listed 16 32 Invoice.Fast.step166 Rated.leaf16 T) 16) * 2^196 ≤
    7723025017487870 * (32 * (64^16 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=32) tableCheck16 (.inr (.inl rfl)) (by decide) Rated.leaf16 T _ ?_
  decide +kernel

theorem y16u64 (T : Computed.Book) : group 64 16 2
    (meeting 64 (Rated.listed 16 64 Invoice.Fast.step166 Rated.leaf16 T) 16) * 2^196 ≤
    1632604014601414 * (64 * (64^16 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=64) tableCheck16 (.inr (.inr rfl)) (by decide) Rated.leaf16 T _ ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 17.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step176 leaf17 17

theorem verified17 : Verified 17 step176 leaf17 :=
  Plan.leaf_verified (leafCuts%[5,7,9,11,12,13])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 17.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf17 first17 17

theorem signed17 : Signed 17 leaf17 first17 :=
  leafCuts%[6,11,15]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 17.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf17 single17 rates17 17

theorem checked17 : Board.Valid 17 leaf17 rates17 Computed.batch17 :=
  leafCuts%[8,14]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 17.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates17 diag17 17

theorem confirmed17 : Ridge.Valid 17 rates17 diag17 :=
  leafCuts%[4,7,9,10,11,12,13,14,15]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Second distinct-root contribution for load 17.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step176 reserve17 17

theorem tableCheck17 : Y.Plan.Witness 17 Invoice.Fast.step176 reserve17 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

theorem y17u16 (T : Computed.Book) : group 16 17 2
    (meeting 16 (Rated.listed 17 16 Invoice.Fast.step176 Rated.leaf17 T) 17) * 2^196 ≤
    183008549074119302 * (16 * (64^17 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=16) tableCheck17 (.inl rfl) (by decide) Rated.leaf17 T _ ?_
  decide +kernel

theorem y17u32 (T : Computed.Book) : group 32 17 2
    (meeting 32 (Rated.listed 17 32 Invoice.Fast.step176 Rated.leaf17 T) 17) * 2^196 ≤
    17393242211061771 * (32 * (64^17 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=32) tableCheck17 (.inr (.inl rfl)) (by decide) Rated.leaf17 T _ ?_
  decide +kernel

theorem y17u64 (T : Computed.Book) : group 64 17 2
    (meeting 64 (Rated.listed 17 64 Invoice.Fast.step176 Rated.leaf17 T) 17) * 2^196 ≤
    3672155021213453 * (64 * (64^17 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=64) tableCheck17 (.inr (.inr rfl)) (by decide) Rated.leaf17 T _ ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 18.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step186 leaf18 18

theorem verified18 : Verified 18 step186 leaf18 :=
  Plan.leaf_verified (leafCuts%[4,6,8,9,10,11,12,13,17])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 18.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf18 first18 18

theorem signed18 : Signed 18 leaf18 first18 :=
  leafCuts%[7,12,16]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 18.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf18 single18 rates18 18

theorem checked18 : Board.Valid 18 leaf18 rates18 Computed.batch18 :=
  leafCuts%[8,14]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 18.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates18 diag18 18

theorem confirmed18 : Ridge.Valid 18 rates18 diag18 :=
  leafCuts%[3,5,7,8,9,10,11,12,13,14,15,16,17,18]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Second distinct-root contribution for load 18.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step186 reserve18 18

theorem tableCheck18 : Y.Plan.Witness 18 Invoice.Fast.step186 reserve18 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

theorem y18u16 (T : Computed.Book) : group 16 18 2
    (meeting 16 (Rated.listed 18 16 Invoice.Fast.step186 Rated.leaf18 T) 18) * 2^196 ≤
    406290957623149493 * (16 * (64^18 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=16) tableCheck18 (.inl rfl) (by decide) Rated.leaf18 T _ ?_
  decide +kernel

theorem y18u32 (T : Computed.Book) : group 32 18 2
    (meeting 32 (Rated.listed 18 32 Invoice.Fast.step186 Rated.leaf18 T) 18) * 2^196 ≤
    38072084339275677 * (32 * (64^18 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=32) tableCheck18 (.inr (.inl rfl)) (by decide) Rated.leaf18 T _ ?_
  decide +kernel

theorem y18u64 (T : Computed.Book) : group 64 18 2
    (meeting 64 (Rated.listed 18 64 Invoice.Fast.step186 Rated.leaf18 T) 18) * 2^196 ≤
    8034949923537591 * (64 * (64^18 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=64) tableCheck18 (.inr (.inr rfl)) (by decide) Rated.leaf18 T _ ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 19.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step196 leaf19 19

theorem verified19 : Verified 19 step196 leaf19 :=
  Plan.leaf_verified (leafCuts%[4,6,8,9,10,11,12,13,17])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 19.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf19 first19 19

theorem signed19 : Signed 19 leaf19 first19 :=
  leafCuts%[7,12,16,19]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 19.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf19 single19 rates19 19

theorem checked19 : Board.Valid 19 leaf19 rates19 Computed.batch19 :=
  leafCuts%[8,14]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 19.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates19 diag19 19

theorem confirmed19 : Ridge.Valid 19 rates19 diag19 :=
  leafCuts%[3,5,7,8,9,10,11,12,13,14,15,16,17,18,19]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Second distinct-root contribution for load 19.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step196 reserve19 19

theorem tableCheck19 : Y.Plan.Witness 19 Invoice.Fast.step196 reserve19 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

theorem y19u16 (T : Computed.Book) : group 16 19 2
    (meeting 16 (Rated.listed 19 16 Invoice.Fast.step196 Rated.leaf19 T) 19) * 2^196 ≤
    876749075288261070 * (16 * (64^19 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=16) tableCheck19 (.inl rfl) (by decide) Rated.leaf19 T _ ?_
  decide +kernel

theorem y19u32 (T : Computed.Book) : group 32 19 2
    (meeting 32 (Rated.listed 19 32 Invoice.Fast.step196 Rated.leaf19 T) 19) * 2^196 ≤
    81177330660149863 * (32 * (64^19 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=32) tableCheck19 (.inr (.inl rfl)) (by decide) Rated.leaf19 T _ ?_
  decide +kernel

theorem y19u64 (T : Computed.Book) : group 64 19 2
    (meeting 64 (Rated.listed 19 64 Invoice.Fast.step196 Rated.leaf19 T) 19) * 2^196 ≤
    17138721920001764 * (64 * (64^19 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=64) tableCheck19 (.inr (.inr rfl)) (by decide) Rated.leaf19 T _ ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
