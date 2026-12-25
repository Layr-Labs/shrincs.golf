import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedEntry7
import ShrincsGolfCandidate.Match.PairedEntryPrice
import ShrincsGolfCandidate.Match.PairedSharedRules
import ShrincsGolfCandidate.Match.PairedEntry11
import ShrincsGolfCandidate.Match.PairedEntry14
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 9.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step96 leaf9 9

theorem verified9 : Verified 9 step96 leaf9 :=
  Plan.leaf_verified (leafCuts%[6])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 9.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf9 first9 9

theorem signed9 : Signed 9 leaf9 first9 :=
  leafCuts%[]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 9.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf9 single9 rates9 9

theorem checked9 : Board.Valid 9 leaf9 rates9 Computed.batch9 :=
  leafCuts%[]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 9.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates9 diag9 9

theorem confirmed9 : Ridge.Valid 9 rates9 diag9 :=
  leafCuts%[5,8]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Second distinct-root contribution for load 9.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step96 reserve9 9

theorem tableCheck9 : Y.Plan.Witness 9 Invoice.Fast.step96 reserve9 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

theorem y9u16 (T : Computed.Book) : group 16 9 2
    (meeting 16 (Rated.listed 9 16 Invoice.Fast.step96 Rated.leaf9 T) 9) * 2^196 ≤
    68582316935665 * (16 * (64^9 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=16) tableCheck9 (.inl rfl) (by decide) Rated.leaf9 T _ ?_
  decide +kernel

theorem y9u32 (T : Computed.Book) : group 32 9 2
    (meeting 32 (Rated.listed 9 32 Invoice.Fast.step96 Rated.leaf9 T) 9) * 2^196 ≤
    8290148118236 * (32 * (64^9 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=32) tableCheck9 (.inr (.inl rfl)) (by decide) Rated.leaf9 T _ ?_
  decide +kernel

theorem y9u64 (T : Computed.Book) : group 64 9 2
    (meeting 64 (Rated.listed 9 64 Invoice.Fast.step96 Rated.leaf9 T) 9) * 2^196 ≤
    1858535868220 * (64 * (64^9 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=64) tableCheck9 (.inr (.inr rfl)) (by decide) Rated.leaf9 T _ ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 10.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step106 leaf10 10

theorem verified10 : Verified 10 step106 leaf10 :=
  Plan.leaf_verified (leafCuts%[5,7,9])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 10.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf10 first10 10

theorem signed10 : Signed 10 leaf10 first10 :=
  leafCuts%[7]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 10.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf10 single10 rates10 10

theorem checked10 : Board.Valid 10 leaf10 rates10 Computed.batch10 :=
  leafCuts%[8]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 10.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates10 diag10 10

theorem confirmed10 : Ridge.Valid 10 rates10 diag10 :=
  leafCuts%[5,8]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Second distinct-root contribution for load 10.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step106 reserve10 10

theorem tableCheck10 : Y.Plan.Witness 10 Invoice.Fast.step106 reserve10 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

theorem y10u16 (T : Computed.Book) : group 16 10 2
    (meeting 16 (Rated.listed 10 16 Invoice.Fast.step106 Rated.leaf10 T) 10) * 2^196 ≤
    226352437726549 * (16 * (64^10 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=16) tableCheck10 (.inl rfl) (by decide) Rated.leaf10 T _ ?_
  decide +kernel

theorem y10u32 (T : Computed.Book) : group 32 10 2
    (meeting 32 (Rated.listed 10 32 Invoice.Fast.step106 Rated.leaf10 T) 10) * 2^196 ≤
    26052333711926 * (32 * (64^10 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=32) tableCheck10 (.inr (.inl rfl)) (by decide) Rated.leaf10 T _ ?_
  decide +kernel

theorem y10u64 (T : Computed.Book) : group 64 10 2
    (meeting 64 (Rated.listed 10 64 Invoice.Fast.step106 Rated.leaf10 T) 10) * 2^196 ≤
    5739266527885 * (64 * (64^10 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=64) tableCheck10 (.inr (.inr rfl)) (by decide) Rated.leaf10 T _ ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 11.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step116 leaf11 11

theorem verified11 : Verified 11 step116 leaf11 :=
  Plan.leaf_verified (leafCuts%[5,7,9,11])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 11.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf11 first11 11

theorem signed11 : Signed 11 leaf11 first11 :=
  leafCuts%[7]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 11.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf11 single11 rates11 11

theorem checked11 : Board.Valid 11 leaf11 rates11 Computed.batch11 :=
  leafCuts%[8]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 11.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates11 diag11 11

theorem confirmed11 : Ridge.Valid 11 rates11 diag11 :=
  leafCuts%[5,8,11]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Second distinct-root contribution for load 11.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step116 reserve11 11

theorem tableCheck11 : Y.Plan.Witness 11 Invoice.Fast.step116 reserve11 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

theorem y11u16 (T : Computed.Book) : group 16 11 2
    (meeting 16 (Rated.listed 11 16 Invoice.Fast.step116 Rated.leaf11 T) 11) * 2^196 ≤
    690866282267353 * (16 * (64^11 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=16) tableCheck11 (.inl rfl) (by decide) Rated.leaf11 T _ ?_
  decide +kernel

theorem y11u32 (T : Computed.Book) : group 32 11 2
    (meeting 32 (Rated.listed 11 32 Invoice.Fast.step116 Rated.leaf11 T) 11) * 2^196 ≤
    76291259411174 * (32 * (64^11 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=32) tableCheck11 (.inr (.inl rfl)) (by decide) Rated.leaf11 T _ ?_
  decide +kernel

theorem y11u64 (T : Computed.Book) : group 64 11 2
    (meeting 64 (Rated.listed 11 64 Invoice.Fast.step116 Rated.leaf11 T) 11) * 2^196 ≤
    16588663028318 * (64 * (64^11 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=64) tableCheck11 (.inr (.inr rfl)) (by decide) Rated.leaf11 T _ ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 12.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step126 leaf12 12

theorem verified12 : Verified 12 step126 leaf12 :=
  Plan.leaf_verified (leafCuts%[5,7,9,11,12])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 12.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf12 first12 12

theorem signed12 : Signed 12 leaf12 first12 :=
  leafCuts%[7]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 12.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf12 single12 rates12 12

theorem checked12 : Board.Valid 12 leaf12 rates12 Computed.batch12 :=
  leafCuts%[8]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 12.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates12 diag12 12

theorem confirmed12 : Ridge.Valid 12 rates12 diag12 :=
  leafCuts%[5,8,11]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Second distinct-root contribution for load 12.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step126 reserve12 12

theorem tableCheck12 : Y.Plan.Witness 12 Invoice.Fast.step126 reserve12 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

theorem y12u16 (T : Computed.Book) : group 16 12 2
    (meeting 16 (Rated.listed 12 16 Invoice.Fast.step126 Rated.leaf12 T) 12) * 2^196 ≤
    1973918945658261 * (16 * (64^12 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=16) tableCheck12 (.inl rfl) (by decide) Rated.leaf12 T _ ?_
  decide +kernel

theorem y12u32 (T : Computed.Book) : group 32 12 2
    (meeting 32 (Rated.listed 12 32 Invoice.Fast.step126 Rated.leaf12 T) 12) * 2^196 ≤
    210415148239834 * (32 * (64^12 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=32) tableCheck12 (.inr (.inl rfl)) (by decide) Rated.leaf12 T _ ?_
  decide +kernel

theorem y12u64 (T : Computed.Book) : group 64 12 2
    (meeting 64 (Rated.listed 12 64 Invoice.Fast.step126 Rated.leaf12 T) 12) * 2^196 ≤
    45308210771886 * (64 * (64^12 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=64) tableCheck12 (.inr (.inr rfl)) (by decide) Rated.leaf12 T _ ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 13.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step136 leaf13 13

theorem verified13 : Verified 13 step136 leaf13 :=
  Plan.leaf_verified (leafCuts%[5,7,9,11,12])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 13.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf13 first13 13

theorem signed13 : Signed 13 leaf13 first13 :=
  leafCuts%[7]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 13.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf13 single13 rates13 13

theorem checked13 : Board.Valid 13 leaf13 rates13 Computed.batch13 :=
  leafCuts%[8]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 13.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates13 diag13 13

theorem confirmed13 : Ridge.Valid 13 rates13 diag13 :=
  leafCuts%[5,8,11]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Second distinct-root contribution for load 13.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step136 reserve13 13

theorem tableCheck13 : Y.Plan.Witness 13 Invoice.Fast.step136 reserve13 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

theorem y13u16 (T : Computed.Book) : group 16 13 2
    (meeting 16 (Rated.listed 13 16 Invoice.Fast.step136 Rated.leaf13 T) 13) * 2^196 ≤
    5329668446110646 * (16 * (64^13 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=16) tableCheck13 (.inl rfl) (by decide) Rated.leaf13 T _ ?_
  decide +kernel

theorem y13u32 (T : Computed.Book) : group 32 13 2
    (meeting 32 (Rated.listed 13 32 Invoice.Fast.step136 Rated.leaf13 T) 13) * 2^196 ≤
    551178111447547 * (32 * (64^13 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=32) tableCheck13 (.inr (.inl rfl)) (by decide) Rated.leaf13 T _ ?_
  decide +kernel

theorem y13u64 (T : Computed.Book) : group 64 13 2
    (meeting 64 (Rated.listed 13 64 Invoice.Fast.step136 Rated.leaf13 T) 13) * 2^196 ≤
    117830077691056 * (64 * (64^13 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=64) tableCheck13 (.inr (.inr rfl)) (by decide) Rated.leaf13 T _ ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 14.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step146 leaf14 14

theorem verified14 : Verified 14 step146 leaf14 :=
  Plan.leaf_verified (leafCuts%[5,7,9,11,12,13])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 14.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf14 first14 14

theorem signed14 : Signed 14 leaf14 first14 :=
  leafCuts%[6,11]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 14.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf14 single14 rates14 14

theorem checked14 : Board.Valid 14 leaf14 rates14 Computed.batch14 :=
  leafCuts%[8,14]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 14.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates14 diag14 14

theorem confirmed14 : Ridge.Valid 14 rates14 diag14 :=
  leafCuts%[4,7,9,10,11,12,13,14]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Second distinct-root contribution for load 14.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step146 reserve14 14

theorem tableCheck14 : Y.Plan.Witness 14 Invoice.Fast.step146 reserve14 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

theorem y14u16 (T : Computed.Book) : group 16 14 2
    (meeting 16 (Rated.listed 14 16 Invoice.Fast.step146 Rated.leaf14 T) 14) * 2^196 ≤
    13700388558835661 * (16 * (64^14 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=16) tableCheck14 (.inl rfl) (by decide) Rated.leaf14 T _ ?_
  decide +kernel

theorem y14u32 (T : Computed.Book) : group 32 14 2
    (meeting 32 (Rated.listed 14 32 Invoice.Fast.step146 Rated.leaf14 T) 14) * 2^196 ≤
    1380381818239424 * (32 * (64^14 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=32) tableCheck14 (.inr (.inl rfl)) (by decide) Rated.leaf14 T _ ?_
  decide +kernel

theorem y14u64 (T : Computed.Book) : group 64 14 2
    (meeting 64 (Rated.listed 14 64 Invoice.Fast.step146 Rated.leaf14 T) 14) * 2^196 ≤
    293556294312437 * (64 * (64^14 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=64) tableCheck14 (.inr (.inr rfl)) (by decide) Rated.leaf14 T _ ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both coincident leaf charges at load 15.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 170000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step156 leaf15 15

theorem verified15 : Verified 15 step156 leaf15 :=
  Plan.leaf_verified (leafCuts%[5,7,9,11,12,13])

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the five initial active-count sums at load 15.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

initialBook leaf15 first15 15

theorem signed15 : Signed 15 leaf15 first15 :=
  leafCuts%[6,11,15]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check the two common rate tables at load 15.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

rateBook leaf15 single15 rates15 15

theorem checked15 : Board.Valid 15 leaf15 rates15 Computed.batch15 :=
  leafCuts%[8,14]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Check all diagonal moments and common charges at load 15.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

momentBook rates15 diag15 15

theorem confirmed15 : Ridge.Valid 15 rates15 diag15 :=
  leafCuts%[4,7,9,10,11,12,13,14,15]

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

-- 2026-12-19, Kasimir. Second distinct-root contribution for load 15.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step156 reserve15 15

theorem tableCheck15 : Y.Plan.Witness 15 Invoice.Fast.step156 reserve15 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

theorem y15u16 (T : Computed.Book) : group 16 15 2
    (meeting 16 (Rated.listed 15 16 Invoice.Fast.step156 Rated.leaf15 T) 15) * 2^196 ≤
    33729917114586198 * (16 * (64^15 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=16) tableCheck15 (.inl rfl) (by decide) Rated.leaf15 T _ ?_
  decide +kernel

theorem y15u32 (T : Computed.Book) : group 32 15 2
    (meeting 32 (Rated.listed 15 32 Invoice.Fast.step156 Rated.leaf15 T) 15) * 2^196 ≤
    3322942827527500 * (32 * (64^15 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=32) tableCheck15 (.inr (.inl rfl)) (by decide) Rated.leaf15 T _ ?_
  decide +kernel

theorem y15u64 (T : Computed.Book) : group 64 15 2
    (meeting 64 (Rated.listed 15 64 Invoice.Fast.step156 Rated.leaf15 T) 15) * 2^196 ≤
    704099831176124 * (64 * (64^15 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=64) tableCheck15 (.inr (.inr rfl)) (by decide) Rated.leaf15 T _ ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
