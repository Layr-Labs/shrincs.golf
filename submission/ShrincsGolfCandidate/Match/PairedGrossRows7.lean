import ShrincsGolfCandidate.Match.PairedEntry7
import ShrincsGolfCandidate.Match.PairedClassRates
import ShrincsGolfCandidate.Match.PairedSharedRules
import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedEntryPrice
import ShrincsGolfCandidate.Match.PairedOffset

-- 2026-12-19, Kasimir. Full opening comparison at load 7.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step76 leaf7 7
initialBook leaf7 first7 7
rateBook leaf7 single7 rates7 7
momentBook rates7 diag7 7
shiftBook rates7 shifted7 7

theorem verified7 : Verified 7 step76 leaf7 :=
  Plan.leaf_verified (leafCuts%[5])

theorem signed7 : Signed 7 leaf7 first7 :=
  leafCuts%[]

theorem checked7 : Board.Valid 7 leaf7 rates7 Computed.batch7 :=
  leafCuts%[]

theorem confirmed7 : Ridge.Valid 7 rates7 diag7 :=
  leafCuts%[4]

theorem distinct7u16 : Pocket.Verified 7 16 rates7 shifted7 :=
  ⟨leafCuts%[],by decide +kernel⟩

theorem distinct7u32 : Pocket.Verified 7 32 rates7 shifted7 :=
  ⟨leafCuts%[],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step76 reserve7 7

theorem tableCheck7 : Y.Plan.Witness 7 Invoice.Fast.step76 reserve7 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i7u16 : Rated.Plan.subtotal 16 7 Rated.first7 * 2^196 ≤
    12085983302377 * (16 * (64^7 * Fixed.two)) := by decide +kernel

theorem y7u16 (T : Computed.Book) : group 16 7 2
    (meeting 16 (Rated.listed 7 16 Invoice.Fast.step76 Rated.leaf7 T) 7) * 2^196 ≤
    4624768582208 * (16 * (64^7 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=16) tableCheck7 (.inl rfl) (by decide) Rated.leaf7 T _ ?_
  decide +kernel

theorem h7u16 : Ridge.wide 7 16 Rated.diag7 * 2^196 ≤
    93293809160 * (16 * (64^7 * Fixed.two)) := by decide +kernel

theorem f7u16 : Ridge.narrow 7 16 Rated.rates7 * 2^196 ≤
    106628593810 * (16 * (64^7 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct7u16
  rw [show Pocket.price 7 16 Rated.shifted7 = 106628593810 by decide +kernel] at E
  exact E

theorem i7u32 : Rated.Plan.subtotal 32 7 Rated.first7 * 2^196 ≤
    2628717716644 * (32 * (64^7 * Fixed.two)) := by decide +kernel

theorem y7u32 (T : Computed.Book) : group 32 7 2
    (meeting 32 (Rated.listed 7 32 Invoice.Fast.step76 Rated.leaf7 T) 7) * 2^196 ≤
    637384179213 * (32 * (64^7 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=32) tableCheck7 (.inr (.inl rfl)) (by decide) Rated.leaf7 T _ ?_
  decide +kernel

theorem h7u32 : Ridge.wide 7 32 Rated.diag7 * 2^196 ≤
    13536207960 * (32 * (64^7 * Fixed.two)) := by decide +kernel

theorem f7u32 : Ridge.narrow 7 32 Rated.rates7 * 2^196 ≤
    18087768438 * (32 * (64^7 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct7u32
  rw [show Pocket.price 7 32 Rated.shifted7 = 18087768438 by decide +kernel] at E
  exact E

theorem i7u64 : Rated.Plan.subtotal 64 7 Rated.first7 * 2^196 ≤
    2703031290344 * (64 * (64^7 * Fixed.two)) := by decide +kernel

theorem y7u64 (T : Computed.Book) : group 64 7 2
    (meeting 64 (Rated.listed 7 64 Invoice.Fast.step76 Rated.leaf7 T) 7) * 2^196 ≤
    151152136648 * (64 * (64^7 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=64) tableCheck7 (.inr (.inr rfl)) (by decide) Rated.leaf7 T _ ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book7u16 := Projection.Reflect.page 7 16 Rated.leaf7 Computed.batch7

theorem block7u16b0 : book7u16.Paid 0 8 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block7u16b8 : book7u16.Paid 8 24 762714017710 := by
  exact Projection.Fast.Page.check (i:=8) (n:=16) (by decide +kernel) (by decide +kernel)

theorem block7u16b24 : book7u16.Paid 24 64 1332937840 := by
  exact Projection.Fast.Page.check (i:=24) (n:=40) (by decide +kernel) (by decide +kernel)

theorem j7u16 :
    jointPrice 7 16 Rated.leaf7 Computed.batch7 * 2^196 ≤
      764046955552 * (16 * (64^7 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) ((block7u16b0.add block7u16b8).add block7u16b24) ?_
  decide +kernel

noncomputable def book7u32 := Projection.Reflect.page 7 32 Rated.leaf7 Computed.batch7

theorem block7u32b0 : book7u32.Paid 0 8 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block7u32b8 : book7u32.Paid 8 24 125840287134 := by
  exact Projection.Fast.Page.check (i:=8) (n:=16) (by decide +kernel) (by decide +kernel)

theorem block7u32b24 : book7u32.Paid 24 64 46362589 := by
  exact Projection.Fast.Page.check (i:=24) (n:=40) (by decide +kernel) (by decide +kernel)

theorem j7u32 :
    jointPrice 7 32 Rated.leaf7 Computed.batch7 * 2^196 ≤
      125886649725 * (32 * (64^7 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) ((block7u32b0.add block7u32b8).add block7u32b24) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Root
open Opening Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem q7u16 : products 16 7 ≤ (17674721243107 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid76 Rated.verified7 Computed.valid7 Rated.checked7
    Rated.confirmed7 Rated.signed7 i7u16 (y7u16 Computed.batch7)
    h7u16 f7u16 j7u16 (by decide +kernel)

theorem q7u32 : products 32 7 ≤ (3423612521980 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid76 Rated.verified7 Computed.valid7 Rated.checked7
    Rated.confirmed7 Rated.signed7 i7u32 (y7u32 Computed.batch7)
    h7u32 f7u32 j7u32 (by decide +kernel)

theorem q7u64 : products 64 7 ≤ (3169204679238 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid76 Rated.verified7 Computed.valid7 Rated.checked7
    Rated.confirmed7 Rated.signed7 i7u64 (y7u64 Computed.batch7)
    h7u32 f7u32 j7u32 (by decide +kernel)

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Root

-- 2026-12-19, Kasimir. Full opening comparison at load 8.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated
open Invoice.Fast Plan
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

leafBook step86 leaf8 8
initialBook leaf8 first8 8
rateBook leaf8 single8 rates8 8
momentBook rates8 diag8 8
shiftBook rates8 shifted8 8

theorem verified8 : Verified 8 step86 leaf8 :=
  Plan.leaf_verified (leafCuts%[5])

theorem signed8 : Signed 8 leaf8 first8 :=
  leafCuts%[]

theorem checked8 : Board.Valid 8 leaf8 rates8 Computed.batch8 :=
  leafCuts%[]

theorem confirmed8 : Ridge.Valid 8 rates8 diag8 :=
  leafCuts%[4]

theorem distinct8u16 : Pocket.Verified 8 16 rates8 shifted8 :=
  ⟨leafCuts%[],by decide +kernel⟩

theorem distinct8u32 : Pocket.Verified 8 32 rates8 shifted8 :=
  ⟨leafCuts%[],by decide +kernel⟩

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step86 reserve8 8

theorem tableCheck8 : Y.Plan.Witness 8 Invoice.Fast.step86 reserve8 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i8u16 : Rated.Plan.subtotal 16 8 Rated.first8 * 2^196 ≤
    41040167746819 * (16 * (64^8 * Fixed.two)) := by decide +kernel

theorem y8u16 (T : Computed.Book) : group 16 8 2
    (meeting 16 (Rated.listed 8 16 Invoice.Fast.step86 Rated.leaf8 T) 8) * 2^196 ≤
    18903984807905 * (16 * (64^8 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=16) tableCheck8 (.inl rfl) (by decide) Rated.leaf8 T _ ?_
  decide +kernel

theorem h8u16 : Ridge.wide 8 16 Rated.diag8 * 2^196 ≤
    369540239146 * (16 * (64^8 * Fixed.two)) := by decide +kernel

theorem f8u16 : Ridge.narrow 8 16 Rated.rates8 * 2^196 ≤
    501324100644 * (16 * (64^8 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct8u16
  rw [show Pocket.price 8 16 Rated.shifted8 = 501324100644 by decide +kernel] at E
  exact E

theorem i8u32 : Rated.Plan.subtotal 32 8 Rated.first8 * 2^196 ≤
    8612850831466 * (32 * (64^8 * Fixed.two)) := by decide +kernel

theorem y8u32 (T : Computed.Book) : group 32 8 2
    (meeting 32 (Rated.listed 8 32 Invoice.Fast.step86 Rated.leaf8 T) 8) * 2^196 ≤
    2423635866253 * (32 * (64^8 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=32) tableCheck8 (.inr (.inl rfl)) (by decide) Rated.leaf8 T _ ?_
  decide +kernel

theorem h8u32 : Ridge.wide 8 32 Rated.diag8 * 2^196 ≤
    50328345977 * (32 * (64^8 * Fixed.two)) := by decide +kernel

theorem f8u32 : Ridge.narrow 8 32 Rated.rates8 * 2^196 ≤
    79684676112 * (32 * (64^8 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct8u32
  rw [show Pocket.price 8 32 Rated.shifted8 = 79684676112 by decide +kernel] at E
  exact E

theorem i8u64 : Rated.Plan.subtotal 64 8 Rated.first8 * 2^196 ≤
    8953982567267 * (64 * (64^8 * Fixed.two)) := by decide +kernel

theorem y8u64 (T : Computed.Book) : group 64 8 2
    (meeting 64 (Rated.listed 8 64 Invoice.Fast.step86 Rated.leaf8 T) 8) * 2^196 ≤
    556346000935 * (64 * (64^8 * Fixed.two)) := by
  refine Y.Plan.fast_price (U:=64) tableCheck8 (.inr (.inr rfl)) (by decide) Rated.leaf8 T _ ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book8u16 := Projection.Reflect.page 8 16 Rated.leaf8 Computed.batch8

theorem block8u16b0 : book8u16.Paid 0 8 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block8u16b8 : book8u16.Paid 8 24 3210250726298 := by
  exact Projection.Fast.Page.check (i:=8) (n:=16) (by decide +kernel) (by decide +kernel)

theorem block8u16b24 : book8u16.Paid 24 64 10862106342 := by
  exact Projection.Fast.Page.check (i:=24) (n:=40) (by decide +kernel) (by decide +kernel)

theorem j8u16 :
    jointPrice 8 16 Rated.leaf8 Computed.batch8 * 2^196 ≤
      3221112832642 * (16 * (64^8 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) ((block8u16b0.add block8u16b8).add block8u16b24) ?_
  decide +kernel

noncomputable def book8u32 := Projection.Reflect.page 8 32 Rated.leaf8 Computed.batch8

theorem block8u32b0 : book8u32.Paid 0 8 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block8u32b8 : book8u32.Paid 8 24 497856528991 := by
  exact Projection.Fast.Page.check (i:=8) (n:=16) (by decide +kernel) (by decide +kernel)

theorem block8u32b24 : book8u32.Paid 24 64 369461021 := by
  exact Projection.Fast.Page.check (i:=24) (n:=40) (by decide +kernel) (by decide +kernel)

theorem j8u32 :
    jointPrice 8 32 Rated.leaf8 Computed.batch8 * 2^196 ≤
      498225990014 * (32 * (64^8 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) ((block8u32b0.add block8u32b8).add block8u32b24) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Root
open Opening Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem q8u16 : products 16 8 ≤ (64036129727156 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid86 Rated.verified8 Computed.valid8 Rated.checked8
    Rated.confirmed8 Rated.signed8 i8u16 (y8u16 Computed.batch8)
    h8u16 f8u16 j8u16 (by decide +kernel)

theorem q8u32 : products 32 8 ≤ (11664725709822 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid86 Rated.verified8 Computed.valid8 Rated.checked8
    Rated.confirmed8 Rated.signed8 i8u32 (y8u32 Computed.batch8)
    h8u32 f8u32 j8u32 (by decide +kernel)

theorem q8u64 : products 64 8 ≤ (10766806592408 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid86 Rated.verified8 Computed.valid8 Rated.checked8
    Rated.confirmed8 Rated.signed8 i8u64 (y8u64 Computed.batch8)
    h8u32 f8u32 j8u32 (by decide +kernel)

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Root
