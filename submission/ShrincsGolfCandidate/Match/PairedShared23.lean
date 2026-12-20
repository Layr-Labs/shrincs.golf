import ShrincsGolfCandidate.Match.PairedSharedCuts
import ShrincsGolfCandidate.Match.PairedQuoted23

-- 2026-12-19, Kasimir. Second distinct-root contribution for load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step236 reserve23 23

theorem tableCheck23 : Y.Plan.Witness 23 Invoice.Fast.step236 reserve23 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

theorem slice23u16x0 : Y.Pack.Covered 16 23
    (Y.Plan.cached 23 16 Invoice.Fast.step236 Rated.leaf23 reserve23) 0 4 14988328649210103996 :=
  ⟨by decide, by decide +kernel⟩

theorem slice23u16x4 : Y.Pack.Covered 16 23
    (Y.Plan.cached 23 16 Invoice.Fast.step236 Rated.leaf23 reserve23) 4 24 67271757037844532 :=
  ⟨by decide, by decide +kernel⟩

theorem y23u16 (T : Computed.Book) : group 16 23 2
    (meeting 16 (Rated.listed 23 16 Invoice.Fast.step236 Rated.leaf23 T) 23) * 2^196 ≤
    15055600406247948528 * (16 * (64^23 * Fixed.two)) := by
  refine Y.Plan.covered_price (U:=16) tableCheck23 (.inl rfl) (by decide) Rated.leaf23 T _
    (slice23u16x0.add slice23u16x4) ?_
  decide +kernel

theorem slice23u32x0 : Y.Pack.Covered 32 23
    (Y.Plan.cached 23 32 Invoice.Fast.step236 Rated.leaf23 reserve23) 0 4 1350894972283289837 :=
  ⟨by decide, by decide +kernel⟩

theorem slice23u32x4 : Y.Pack.Covered 32 23
    (Y.Plan.cached 23 32 Invoice.Fast.step236 Rated.leaf23 reserve23) 4 24 1907064021190292 :=
  ⟨by decide, by decide +kernel⟩

theorem y23u32 (T : Computed.Book) : group 32 23 2
    (meeting 32 (Rated.listed 23 32 Invoice.Fast.step236 Rated.leaf23 T) 23) * 2^196 ≤
    1352802036304480129 * (32 * (64^23 * Fixed.two)) := by
  refine Y.Plan.covered_price (U:=32) tableCheck23 (.inr (.inl rfl)) (by decide) Rated.leaf23 T _
    (slice23u32x0.add slice23u32x4) ?_
  decide +kernel

theorem slice23u64x0 : Y.Pack.Covered 64 23
    (Y.Plan.cached 23 64 Invoice.Fast.step236 Rated.leaf23 reserve23) 0 4 287173339478137301 :=
  ⟨by decide, by decide +kernel⟩

theorem slice23u64x4 : Y.Pack.Covered 64 23
    (Y.Plan.cached 23 64 Invoice.Fast.step236 Rated.leaf23 reserve23) 4 24 495324120401807 :=
  ⟨by decide, by decide +kernel⟩

theorem y23u64 (T : Computed.Book) : group 64 23 2
    (meeting 64 (Rated.listed 23 64 Invoice.Fast.step236 Rated.leaf23 T) 23) * 2^196 ≤
    287668663598539108 * (64 * (64^23 * Fixed.two)) := by
  refine Y.Plan.covered_price (U:=64) tableCheck23 (.inr (.inr rfl)) (by decide) Rated.leaf23 T _
    (slice23u64x0.add slice23u64x4) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Second distinct-root contribution for load 24.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

commonBook step246 reserve24 24

theorem tableCheck24 : Y.Plan.Witness 24 Invoice.Fast.step246 reserve24 := by
  intro U h n k
  rcases h with rfl|rfl <;> interval_cases n <;> decide +kernel

theorem slice24u16x0 : Y.Pack.Covered 16 24
    (Y.Plan.cached 24 16 Invoice.Fast.step246 Rated.leaf24 reserve24) 0 4 29042985524590701433 :=
  ⟨by decide, by decide +kernel⟩

theorem slice24u16x4 : Y.Pack.Covered 16 24
    (Y.Plan.cached 24 16 Invoice.Fast.step246 Rated.leaf24 reserve24) 4 25 142285322890406439 :=
  ⟨by decide, by decide +kernel⟩

theorem y24u16 (T : Computed.Book) : group 16 24 2
    (meeting 16 (Rated.listed 24 16 Invoice.Fast.step246 Rated.leaf24 T) 24) * 2^196 ≤
    29185270847481107872 * (16 * (64^24 * Fixed.two)) := by
  refine Y.Plan.covered_price (U:=16) tableCheck24 (.inl rfl) (by decide) Rated.leaf24 T _
    (slice24u16x0.add slice24u16x4) ?_
  decide +kernel

theorem slice24u32x0 : Y.Pack.Covered 32 24
    (Y.Plan.cached 24 32 Invoice.Fast.step246 Rated.leaf24 reserve24) 0 4 2608522642604173271 :=
  ⟨by decide, by decide +kernel⟩

theorem slice24u32x4 : Y.Pack.Covered 32 24
    (Y.Plan.cached 24 32 Invoice.Fast.step246 Rated.leaf24 reserve24) 4 25 4027544394854332 :=
  ⟨by decide, by decide +kernel⟩

theorem y24u32 (T : Computed.Book) : group 32 24 2
    (meeting 32 (Rated.listed 24 32 Invoice.Fast.step246 Rated.leaf24 T) 24) * 2^196 ≤
    2612550186999027603 * (32 * (64^24 * Fixed.two)) := by
  refine Y.Plan.covered_price (U:=32) tableCheck24 (.inr (.inl rfl)) (by decide) Rated.leaf24 T _
    (slice24u32x0.add slice24u32x4) ?_
  decide +kernel

theorem slice24u64x0 : Y.Pack.Covered 64 24
    (Y.Plan.cached 24 64 Invoice.Fast.step246 Rated.leaf24 reserve24) 0 4 556092669462567095 :=
  ⟨by decide, by decide +kernel⟩

theorem slice24u64x4 : Y.Pack.Covered 64 24
    (Y.Plan.cached 24 64 Invoice.Fast.step246 Rated.leaf24 reserve24) 4 25 1050297995767443 :=
  ⟨by decide, by decide +kernel⟩

theorem y24u64 (T : Computed.Book) : group 64 24 2
    (meeting 64 (Rated.listed 24 64 Invoice.Fast.step246 Rated.leaf24 T) 24) * 2^196 ≤
    557142967458334538 * (64 * (64^24 * Fixed.two)) := by
  refine Y.Plan.covered_price (U:=64) tableCheck24 (.inr (.inr rfl)) (by decide) Rated.leaf24 T _
    (slice24u64x0.add slice24u64x4) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
