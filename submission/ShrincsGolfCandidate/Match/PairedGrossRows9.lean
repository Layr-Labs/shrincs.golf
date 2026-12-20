import ShrincsGolfCandidate.Match.PairedClassRates
import ShrincsGolfCandidate.Match.PairedQuoted9
import ShrincsGolfCandidate.Match.PairedShift9
import ShrincsGolfCandidate.Match.PairedEntry7
import ShrincsGolfCandidate.Match.PairedEntry11
import ShrincsGolfCandidate.Match.PairedEntry14
import ShrincsGolfCandidate.Match.PairedMargin
import ShrincsGolfCandidate.Match.PairedMarginRules

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 9.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i9u16 : Rated.Plan.subtotal 16 9 Rated.first9 * 2^196 ≤
    129093595017869 * (16 * (64^9 * Fixed.two)) := by decide +kernel

theorem i9u32 : Rated.Plan.subtotal 32 9 Rated.first9 * 2^196 ≤
    26273109198996 * (32 * (64^9 * Fixed.two)) := by decide +kernel

theorem i9u64 : Rated.Plan.subtotal 64 9 Rated.first9 * 2^196 ≤
    27285624064972 * (64 * (64^9 * Fixed.two)) := by decide +kernel

theorem h9u16 : Ridge.wide 9 16 Rated.diag9 * 2^196 ≤
    1520292520556 * (16 * (64^9 * Fixed.two)) := by decide +kernel

theorem h9u32 : Ridge.wide 9 32 Rated.diag9 * 2^196 ≤
    201753744590 * (32 * (64^9 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 9.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f9u16 : Ridge.narrow 9 16 Rated.rates9 * 2^196 ≤
    2300513599408 * (16 * (64^9 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct9u16
  rw [show Pocket.price 9 16 Rated.shifted9 = 2300513599408 by decide +kernel] at E
  exact E

theorem f9u32 : Ridge.narrow 9 32 Rated.rates9 * 2^196 ≤
    352667199165 * (32 * (64^9 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct9u32
  rw [show Pocket.price 9 32 Rated.shifted9 = 352667199165 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 9.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book9u16 := Projection.Fast.page 9 16 Rated.leaf9 Computed.batch9

theorem block9u16b0 : book9u16.Paid 0 8 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u16b8 : book9u16.Paid 8 16 3852286672174 := by
  exact Projection.Fast.Page.check (i:=8) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u16b16 : book9u16.Paid 16 24 7782850561820 := by
  exact Projection.Fast.Page.check (i:=16) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u16b24 : book9u16.Paid 24 32 415077965150 := by
  exact Projection.Fast.Page.check (i:=24) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u16b32 : book9u16.Paid 32 40 30543035881 := by
  exact Projection.Fast.Page.check (i:=32) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u16b40 : book9u16.Paid 40 48 137862909 := by
  exact Projection.Fast.Page.check (i:=40) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u16b48 : book9u16.Paid 48 56 282639 := by
  exact Projection.Fast.Page.check (i:=48) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u16b56 : book9u16.Paid 56 64 227 := by
  exact Projection.Fast.Page.check (i:=56) (n:=8) (by decide +kernel) (by decide +kernel)

theorem j9u16 :
    jointPrice 9 16 Rated.leaf9 Computed.batch9 * 2^196 ≤
      12080896380802 * (16 * (64^9 * Fixed.two)) := by
  refine Projection.Fast.close (U:=16) (.inl rfl) (((((((block9u16b0.add block9u16b8).add block9u16b16).add block9u16b24).add block9u16b32).add block9u16b40).add block9u16b48).add block9u16b56) ?_
  decide +kernel

noncomputable def book9u32 := Projection.Fast.page 9 32 Rated.leaf9 Computed.batch9

theorem block9u32b0 : book9u32.Paid 0 8 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u32b8 : book9u32.Paid 8 16 683583915090 := by
  exact Projection.Fast.Page.check (i:=8) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u32b16 : book9u32.Paid 16 24 1057262836104 := by
  exact Projection.Fast.Page.check (i:=16) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u32b24 : book9u32.Paid 24 32 28011763726 := by
  exact Projection.Fast.Page.check (i:=24) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u32b32 : book9u32.Paid 32 40 1072884861 := by
  exact Projection.Fast.Page.check (i:=32) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u32b40 : book9u32.Paid 40 48 2571058 := by
  exact Projection.Fast.Page.check (i:=40) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u32b48 : book9u32.Paid 48 56 2963 := by
  exact Projection.Fast.Page.check (i:=48) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block9u32b56 : book9u32.Paid 56 64 2 := by
  exact Projection.Fast.Page.check (i:=56) (n:=8) (by decide +kernel) (by decide +kernel)

theorem j9u32 :
    jointPrice 9 32 Rated.leaf9 Computed.batch9 * 2^196 ≤
      1769933973806 * (32 * (64^9 * Fixed.two)) := by
  refine Projection.Fast.close (U:=32) (.inr rfl) (((((((block9u32b0.add block9u32b8).add block9u32b16).add block9u32b24).add block9u32b32).add block9u32b40).add block9u32b48).add block9u32b56) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 9.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q9u16 : products 16 9 ≤ (213577614454300 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid96 Rated.verified9 Computed.valid9 Rated.checked9
    Rated.confirmed9 Rated.signed9 i9u16 (y9u16 Computed.batch9)
    h9u16 f9u16 j9u16 (by decide +kernel)

theorem q9u32 : products 32 9 ≤ (36887612234793 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid96 Rated.verified9 Computed.valid9 Rated.checked9
    Rated.confirmed9 Rated.signed9 i9u32 (y9u32 Computed.batch9)
    h9u32 f9u32 j9u32 (by decide +kernel)

theorem q9u64 : products 64 9 ≤ (33792869768314 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid96 Rated.verified9 Computed.valid9 Rated.checked9
    Rated.confirmed9 Rated.signed9 i9u64 (y9u64 Computed.batch9)
    h9u32 f9u32 j9u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 10.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i10u16 : Rated.Plan.subtotal 16 10 Rated.first10 * 2^196 ≤
    379813436126726 * (16 * (64^10 * Fixed.two)) := by decide +kernel

theorem i10u32 : Rated.Plan.subtotal 32 10 Rated.first10 * 2^196 ≤
    75265652705937 * (32 * (64^10 * Fixed.two)) := by decide +kernel

theorem i10u64 : Rated.Plan.subtotal 64 10 Rated.first10 * 2^196 ≤
    77589891721832 * (64 * (64^10 * Fixed.two)) := by decide +kernel

theorem h10u16 : Ridge.wide 10 16 Rated.diag10 * 2^196 ≤
    6001301224941 * (16 * (64^10 * Fixed.two)) := by decide +kernel

theorem h10u32 : Ridge.wide 10 32 Rated.diag10 * 2^196 ≤
    755506135812 * (32 * (64^10 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 10.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f10u16 : Ridge.narrow 10 16 Rated.rates10 * 2^196 ≤
    10171935747423 * (16 * (64^10 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct10u16
  rw [show Pocket.price 10 16 Rated.shifted10 = 10171935747423 by decide +kernel] at E
  exact E

theorem f10u32 : Ridge.narrow 10 32 Rated.rates10 * 2^196 ≤
    1490935278646 * (32 * (64^10 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct10u32
  rw [show Pocket.price 10 32 Rated.shifted10 = 1490935278646 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 10.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book10u16 := Projection.Reflect.page 10 16 Rated.leaf10 Computed.batch10

theorem block10u16b0 : book10u16.Paid 0 4 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=4) (by decide +kernel) (by decide +kernel)

theorem block10u16b4 : book10u16.Paid 4 13 21396659106337 := by
  exact Projection.Fast.Page.check (i:=4) (n:=9) (by decide +kernel) (by decide +kernel)

theorem block10u16b13 : book10u16.Paid 13 39 19867593042670 := by
  exact Projection.Fast.Page.check (i:=13) (n:=26) (by decide +kernel) (by decide +kernel)

theorem block10u16b39 : book10u16.Paid 39 64 100 := by
  exact Projection.Fast.Page.check (i:=39) (n:=25) (by decide +kernel) (by decide +kernel)

theorem j10u16 :
    jointPrice 10 16 Rated.leaf10 Computed.batch10 * 2^196 ≤
      41264252149109 * (16 * (64^10 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) (((block10u16b0.add block10u16b4).add block10u16b13).add block10u16b39) ?_
  decide +kernel

noncomputable def book10u32 := Projection.Reflect.page 10 32 Rated.leaf10 Computed.batch10

theorem block10u32b0 : book10u32.Paid 0 4 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=4) (by decide +kernel) (by decide +kernel)

theorem block10u32b4 : book10u32.Paid 4 13 3473833538601 := by
  exact Projection.Fast.Page.check (i:=4) (n:=9) (by decide +kernel) (by decide +kernel)

theorem block10u32b13 : book10u32.Paid 13 39 2290088943479 := by
  exact Projection.Fast.Page.check (i:=13) (n:=26) (by decide +kernel) (by decide +kernel)

theorem block10u32b39 : book10u32.Paid 39 64 1 := by
  exact Projection.Fast.Page.check (i:=39) (n:=25) (by decide +kernel) (by decide +kernel)

theorem j10u32 :
    jointPrice 10 32 Rated.leaf10 Computed.batch10 * 2^196 ≤
      5763922482083 * (32 * (64^10 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) (((block10u32b0.add block10u32b4).add block10u32b13).add block10u32b39) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 10.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q10u16 : products 16 10 ≤ (663603362974748 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid106 Rated.verified10 Computed.valid10 Rated.checked10
    Rated.confirmed10 Rated.signed10 i10u16 (y10u16 Computed.batch10)
    h10u16 f10u16 j10u16 (by decide +kernel)

theorem q10u32 : products 32 10 ≤ (109328350314404 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid106 Rated.verified10 Computed.valid10 Rated.checked10
    Rated.confirmed10 Rated.signed10 i10u32 (y10u32 Computed.batch10)
    h10u32 f10u32 j10u32 (by decide +kernel)

theorem q10u64 : products 64 10 ≤ (99349886042799 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid106 Rated.verified10 Computed.valid10 Rated.checked10
    Rated.confirmed10 Rated.signed10 i10u64 (y10u64 Computed.batch10)
    h10u32 f10u32 j10u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 11.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i11u16 : Rated.Plan.subtotal 16 11 Rated.first11 * 2^196 ≤
    1052430839862687 * (16 * (64^11 * Fixed.two)) := by decide +kernel

theorem i11u32 : Rated.Plan.subtotal 32 11 Rated.first11 * 2^196 ≤
    203737668442608 * (32 * (64^11 * Fixed.two)) := by decide +kernel

theorem i11u64 : Rated.Plan.subtotal 64 11 Rated.first11 * 2^196 ≤
    207999999827568 * (64 * (64^11 * Fixed.two)) := by decide +kernel

theorem h11u16 : Ridge.wide 11 16 Rated.diag11 * 2^196 ≤
    20634482590782 * (16 * (64^11 * Fixed.two)) := by decide +kernel

theorem h11u32 : Ridge.wide 11 32 Rated.diag11 * 2^196 ≤
    2436517425629 * (32 * (64^11 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 11.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f11u16 : Ridge.narrow 11 16 Rated.rates11 * 2^196 ≤
    38405310396073 * (16 * (64^11 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct11u16
  rw [show Pocket.price 11 16 Rated.shifted11 = 38405310396073 by decide +kernel] at E
  exact E

theorem f11u32 : Ridge.narrow 11 32 Rated.rates11 * 2^196 ≤
    5382740406407 * (32 * (64^11 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct11u32
  rw [show Pocket.price 11 32 Rated.shifted11 = 5382740406407 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 11.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book11u16 := Projection.Reflect.page 11 16 Rated.leaf11 Computed.batch11

theorem block11u16b0 : book11u16.Paid 0 3 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=3) (by decide +kernel) (by decide +kernel)

theorem block11u16b3 : book11u16.Paid 3 10 11621788032053 := by
  exact Projection.Fast.Page.check (i:=3) (n:=7) (by decide +kernel) (by decide +kernel)

theorem block11u16b10 : book11u16.Paid 10 20 116708888158114 := by
  exact Projection.Fast.Page.check (i:=10) (n:=10) (by decide +kernel) (by decide +kernel)

theorem block11u16b20 : book11u16.Paid 20 64 2140025521848 := by
  exact Projection.Fast.Page.check (i:=20) (n:=44) (by decide +kernel) (by decide +kernel)

theorem j11u16 :
    jointPrice 11 16 Rated.leaf11 Computed.batch11 * 2^196 ≤
      130470701712017 * (16 * (64^11 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) (((block11u16b0.add block11u16b3).add block11u16b10).add block11u16b20) ?_
  decide +kernel

noncomputable def book11u32 := Projection.Reflect.page 11 32 Rated.leaf11 Computed.batch11

theorem block11u32b0 : book11u32.Paid 0 3 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=3) (by decide +kernel) (by decide +kernel)

theorem block11u32b3 : book11u32.Paid 3 10 2293234373121 := by
  exact Projection.Fast.Page.check (i:=3) (n:=7) (by decide +kernel) (by decide +kernel)

theorem block11u32b10 : book11u32.Paid 10 20 15103801332443 := by
  exact Projection.Fast.Page.check (i:=10) (n:=10) (by decide +kernel) (by decide +kernel)

theorem block11u32b20 : book11u32.Paid 20 64 67979997658 := by
  exact Projection.Fast.Page.check (i:=20) (n:=44) (by decide +kernel) (by decide +kernel)

theorem j11u32 :
    jointPrice 11 32 Rated.leaf11 Computed.batch11 * 2^196 ≤
      17465015703224 * (32 * (64^11 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) (((block11u32b0.add block11u32b3).add block11u32b10).add block11u32b20) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 11.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q11u16 : products 16 11 ≤ (1932807616828912 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid116 Rated.verified11 Computed.valid11 Rated.checked11
    Rated.confirmed11 Rated.signed11 i11u16 (y11u16 Computed.batch11)
    h11u16 f11u16 j11u16 (by decide +kernel)

theorem q11u32 : products 32 11 ≤ (305313201389042 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid116 Rated.verified11 Computed.valid11 Rated.checked11
    Rated.confirmed11 Rated.signed11 i11u32 (y11u32 Computed.batch11)
    h11u32 f11u32 j11u32 (by decide +kernel)

theorem q11u64 : products 64 11 ≤ (275157209926406 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid116 Rated.verified11 Computed.valid11 Rated.checked11
    Rated.confirmed11 Rated.signed11 i11u64 (y11u64 Computed.batch11)
    h11u32 f11u32 j11u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 12.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i12u16 : Rated.Plan.subtotal 16 12 Rated.first12 * 2^196 ≤
    2767839145240928 * (16 * (64^12 * Fixed.two)) := by decide +kernel

theorem i12u32 : Rated.Plan.subtotal 32 12 Rated.first12 * 2^196 ≤
    524877444063442 * (32 * (64^12 * Fixed.two)) := by decide +kernel

theorem i12u64 : Rated.Plan.subtotal 64 12 Rated.first12 * 2^196 ≤
    530025667804188 * (64 * (64^12 * Fixed.two)) := by decide +kernel

theorem h12u16 : Ridge.wide 12 16 Rated.diag12 * 2^196 ≤
    63436442054151 * (16 * (64^12 * Fixed.two)) := by decide +kernel

theorem h12u32 : Ridge.wide 12 32 Rated.diag12 * 2^196 ≤
    6970065379862 * (32 * (64^12 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 12.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f12u16 : Ridge.narrow 12 16 Rated.rates12 * 2^196 ≤
    125837084967018 * (16 * (64^12 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct12u16
  rw [show Pocket.price 12 16 Rated.shifted12 = 125837084967018 by decide +kernel] at E
  exact E

theorem f12u32 : Ridge.narrow 12 32 Rated.rates12 * 2^196 ≤
    16974005129929 * (32 * (64^12 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct12u32
  rw [show Pocket.price 12 32 Rated.shifted12 = 16974005129929 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 12.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book12u16 := Projection.Reflect.page 12 16 Rated.leaf12 Computed.batch12

theorem block12u16b0 : book12u16.Paid 0 2 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block12u16b2 : book12u16.Paid 2 6 1 := by
  exact Projection.Fast.Page.check (i:=2) (n:=4) (by decide +kernel) (by decide +kernel)

theorem block12u16b6 : book12u16.Paid 6 12 188817590249860 := by
  exact Projection.Fast.Page.check (i:=6) (n:=6) (by decide +kernel) (by decide +kernel)

theorem block12u16b12 : book12u16.Paid 12 22 192917770533427 := by
  exact Projection.Fast.Page.check (i:=12) (n:=10) (by decide +kernel) (by decide +kernel)

theorem block12u16b22 : book12u16.Paid 22 64 4838443308554 := by
  exact Projection.Fast.Page.check (i:=22) (n:=42) (by decide +kernel) (by decide +kernel)

theorem j12u16 :
    jointPrice 12 16 Rated.leaf12 Computed.batch12 * 2^196 ≤
      386573804091844 * (16 * (64^12 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) ((((block12u16b0.add block12u16b2).add block12u16b6).add block12u16b12).add block12u16b22) ?_
  decide +kernel

noncomputable def book12u32 := Projection.Reflect.page 12 32 Rated.leaf12 Computed.batch12

theorem block12u32b0 : book12u32.Paid 0 2 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block12u32b2 : book12u32.Paid 2 6 1 := by
  exact Projection.Fast.Page.check (i:=2) (n:=4) (by decide +kernel) (by decide +kernel)

theorem block12u32b6 : book12u32.Paid 6 12 28536490930966 := by
  exact Projection.Fast.Page.check (i:=6) (n:=6) (by decide +kernel) (by decide +kernel)

theorem block12u32b12 : book12u32.Paid 12 22 21108521564327 := by
  exact Projection.Fast.Page.check (i:=12) (n:=10) (by decide +kernel) (by decide +kernel)

theorem block12u32b22 : book12u32.Paid 22 64 153367103274 := by
  exact Projection.Fast.Page.check (i:=22) (n:=42) (by decide +kernel) (by decide +kernel)

theorem j12u32 :
    jointPrice 12 32 Rated.leaf12 Computed.batch12 * 2^196 ≤
      49798379598570 * (32 * (64^12 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) ((((block12u32b0.add block12u32b2).add block12u32b6).add block12u32b12).add block12u32b22) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 12.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q12u16 : products 16 12 ≤ (5317605422012202 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid126 Rated.verified12 Computed.valid12 Rated.checked12
    Rated.confirmed12 Rated.signed12 i12u16 (y12u16 Computed.batch12)
    h12u16 f12u16 j12u16 (by decide +kernel)

theorem q12u32 : products 32 12 ≤ (809035042411637 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid126 Rated.verified12 Computed.valid12 Rated.checked12
    Rated.confirmed12 Rated.signed12 i12u32 (y12u32 Computed.batch12)
    h12u32 f12u32 j12u32 (by decide +kernel)

theorem q12u64 : products 64 12 ≤ (722818778792796 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid126 Rated.verified12 Computed.valid12 Rated.checked12
    Rated.confirmed12 Rated.signed12 i12u64 (y12u64 Computed.batch12)
    h12u32 f12u32 j12u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 13.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i13u16 : Rated.Plan.subtotal 16 13 Rated.first13 * 2^196 ≤
    6959211001212193 * (16 * (64^13 * Fixed.two)) := by decide +kernel

theorem i13u32 : Rated.Plan.subtotal 32 13 Rated.first13 * 2^196 ≤
    1295733938829599 * (32 * (64^13 * Fixed.two)) := by decide +kernel

theorem i13u64 : Rated.Plan.subtotal 64 13 Rated.first13 * 2^196 ≤
    1292463962670999 * (64 * (64^13 * Fixed.two)) := by decide +kernel

theorem h13u16 : Ridge.wide 13 16 Rated.diag13 * 2^196 ≤
    183491596601469 * (16 * (64^13 * Fixed.two)) := by decide +kernel

theorem h13u32 : Ridge.wide 13 32 Rated.diag13 * 2^196 ≤
    18464821469232 * (32 * (64^13 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 13.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f13u16 : Ridge.narrow 13 16 Rated.rates13 * 2^196 ≤
    375738874886679 * (16 * (64^13 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct13u16
  rw [show Pocket.price 13 16 Rated.shifted13 = 375738874886679 by decide +kernel] at E
  exact E

theorem f13u32 : Ridge.narrow 13 32 Rated.rates13 * 2^196 ≤
    49006054753674 * (32 * (64^13 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct13u32
  rw [show Pocket.price 13 32 Rated.shifted13 = 49006054753674 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 13.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book13u16 := Projection.Reflect.page 13 16 Rated.leaf13 Computed.batch13

theorem block13u16b0 : book13u16.Paid 0 1 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block13u16b1 : book13u16.Paid 1 3 1 := by
  exact Projection.Fast.Page.check (i:=1) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block13u16b3 : book13u16.Paid 3 7 1 := by
  exact Projection.Fast.Page.check (i:=3) (n:=4) (by decide +kernel) (by decide +kernel)

theorem block13u16b7 : book13u16.Paid 7 11 486441646546780 := by
  exact Projection.Fast.Page.check (i:=7) (n:=4) (by decide +kernel) (by decide +kernel)

theorem block13u16b11 : book13u16.Paid 11 18 36097285060818 := by
  exact Projection.Fast.Page.check (i:=11) (n:=7) (by decide +kernel) (by decide +kernel)

theorem block13u16b18 : book13u16.Paid 18 27 544744661603253 := by
  exact Projection.Fast.Page.check (i:=18) (n:=9) (by decide +kernel) (by decide +kernel)

theorem block13u16b27 : book13u16.Paid 27 64 16351343004976 := by
  exact Projection.Fast.Page.check (i:=27) (n:=37) (by decide +kernel) (by decide +kernel)

theorem j13u16 :
    jointPrice 13 16 Rated.leaf13 Computed.batch13 * 2^196 ≤
      1083634936215831 * (16 * (64^13 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) ((((((block13u16b0.add block13u16b1).add block13u16b3).add block13u16b7).add block13u16b11).add block13u16b18).add block13u16b27) ?_
  decide +kernel

noncomputable def book13u32 := Projection.Reflect.page 13 32 Rated.leaf13 Computed.batch13

theorem block13u32b0 : book13u32.Paid 0 1 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block13u32b1 : book13u32.Paid 1 3 1 := by
  exact Projection.Fast.Page.check (i:=1) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block13u32b3 : book13u32.Paid 3 7 1 := by
  exact Projection.Fast.Page.check (i:=3) (n:=4) (by decide +kernel) (by decide +kernel)

theorem block13u32b7 : book13u32.Paid 7 11 73336224433542 := by
  exact Projection.Fast.Page.check (i:=7) (n:=4) (by decide +kernel) (by decide +kernel)

theorem block13u32b11 : book13u32.Paid 11 18 2549855341798 := by
  exact Projection.Fast.Page.check (i:=11) (n:=7) (by decide +kernel) (by decide +kernel)

theorem block13u32b18 : book13u32.Paid 18 27 58412967355825 := by
  exact Projection.Fast.Page.check (i:=18) (n:=9) (by decide +kernel) (by decide +kernel)

theorem block13u32b27 : book13u32.Paid 27 64 511163639967 := by
  exact Projection.Fast.Page.check (i:=27) (n:=37) (by decide +kernel) (by decide +kernel)

theorem j13u32 :
    jointPrice 13 32 Rated.leaf13 Computed.batch13 * 2^196 ≤
      134810210771136 * (32 * (64^13 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) ((((((block13u32b0.add block13u32b1).add block13u32b3).add block13u32b7).add block13u32b11).add block13u32b18).add block13u32b27) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 13.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q13u16 : products 16 13 ≤ (13931744855026818 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid136 Rated.verified13 Computed.valid13 Rated.checked13
    Rated.confirmed13 Rated.signed13 i13u16 (y13u16 Computed.batch13)
    h13u16 f13u16 j13u16 (by decide +kernel)

theorem q13u32 : products 32 13 ≤ (2049193137271188 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid136 Rated.verified13 Computed.valid13 Rated.checked13
    Rated.confirmed13 Rated.signed13 i13u32 (y13u32 Computed.batch13)
    h13u32 f13u32 j13u32 (by decide +kernel)

theorem q13u64 : products 64 13 ≤ (1814856214350139 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid136 Rated.verified13 Computed.valid13 Rated.checked13
    Rated.confirmed13 Rated.signed13 i13u64 (y13u64 Computed.batch13)
    h13u32 f13u32 j13u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 14.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i14u16 : Rated.Plan.subtotal 16 14 Rated.first14 * 2^196 ≤
    16826740527039692 * (16 * (64^14 * Fixed.two)) := by decide +kernel

theorem i14u32 : Rated.Plan.subtotal 32 14 Rated.first14 * 2^196 ≤
    3082097910166515 * (32 * (64^14 * Fixed.two)) := by decide +kernel

theorem i14u64 : Rated.Plan.subtotal 64 14 Rated.first14 * 2^196 ≤
    3032204048325405 * (64 * (64^14 * Fixed.two)) := by decide +kernel

theorem h14u16 : Ridge.wide 14 16 Rated.diag14 * 2^196 ≤
    517831976168097 * (16 * (64^14 * Fixed.two)) := by decide +kernel

theorem h14u32 : Ridge.wide 14 32 Rated.diag14 * 2^196 ≤
    46665857651181 * (32 * (64^14 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 14.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f14u16 : Ridge.narrow 14 16 Rated.rates14 * 2^196 ≤
    1056012453759832 * (16 * (64^14 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct14u16
  rw [show Pocket.price 14 16 Rated.shifted14 = 1056012453759832 by decide +kernel] at E
  exact E

theorem f14u32 : Ridge.narrow 14 32 Rated.rates14 * 2^196 ≤
    133648432986901 * (32 * (64^14 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct14u32
  rw [show Pocket.price 14 32 Rated.shifted14 = 133648432986901 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 14.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book14u16 := Projection.Reflect.page 14 16 Rated.leaf14 Computed.batch14

theorem block14u16b0 : book14u16.Paid 0 1 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block14u16b1 : book14u16.Paid 1 2 1 := by
  exact Projection.Fast.Page.check (i:=1) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block14u16b2 : book14u16.Paid 2 4 1 := by
  exact Projection.Fast.Page.check (i:=2) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block14u16b4 : book14u16.Paid 4 9 1 := by
  exact Projection.Fast.Page.check (i:=4) (n:=5) (by decide +kernel) (by decide +kernel)

theorem block14u16b9 : book14u16.Paid 9 11 1265704670259464 := by
  exact Projection.Fast.Page.check (i:=9) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block14u16b11 : book14u16.Paid 11 18 104843388280691 := by
  exact Projection.Fast.Page.check (i:=11) (n:=7) (by decide +kernel) (by decide +kernel)

theorem block14u16b18 : book14u16.Paid 18 23 1474109664774763 := by
  exact Projection.Fast.Page.check (i:=18) (n:=5) (by decide +kernel) (by decide +kernel)

theorem block14u16b23 : book14u16.Paid 23 45 51151914265486 := by
  exact Projection.Fast.Page.check (i:=23) (n:=22) (by decide +kernel) (by decide +kernel)

theorem block14u16b45 : book14u16.Paid 45 64 970206 := by
  exact Projection.Fast.Page.check (i:=45) (n:=19) (by decide +kernel) (by decide +kernel)

theorem j14u16 :
    jointPrice 14 16 Rated.leaf14 Computed.batch14 * 2^196 ≤
      2895809638550615 * (16 * (64^14 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) ((((((((block14u16b0.add block14u16b1).add block14u16b2).add block14u16b4).add block14u16b9).add block14u16b11).add block14u16b18).add block14u16b23).add block14u16b45) ?_
  decide +kernel

noncomputable def book14u32 := Projection.Reflect.page 14 32 Rated.leaf14 Computed.batch14

theorem block14u32b0 : book14u32.Paid 0 1 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block14u32b1 : book14u32.Paid 1 2 1 := by
  exact Projection.Fast.Page.check (i:=1) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block14u32b2 : book14u32.Paid 2 4 1 := by
  exact Projection.Fast.Page.check (i:=2) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block14u32b4 : book14u32.Paid 4 9 1 := by
  exact Projection.Fast.Page.check (i:=4) (n:=5) (by decide +kernel) (by decide +kernel)

theorem block14u32b9 : book14u32.Paid 9 11 185849979642277 := by
  exact Projection.Fast.Page.check (i:=9) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block14u32b11 : book14u32.Paid 11 18 7164270465091 := by
  exact Projection.Fast.Page.check (i:=11) (n:=7) (by decide +kernel) (by decide +kernel)

theorem block14u32b18 : book14u32.Paid 18 23 154381527647724 := by
  exact Projection.Fast.Page.check (i:=18) (n:=5) (by decide +kernel) (by decide +kernel)

theorem block14u32b23 : book14u32.Paid 23 45 1578967177290 := by
  exact Projection.Fast.Page.check (i:=23) (n:=22) (by decide +kernel) (by decide +kernel)

theorem block14u32b45 : book14u32.Paid 45 64 2092 := by
  exact Projection.Fast.Page.check (i:=45) (n:=19) (by decide +kernel) (by decide +kernel)

theorem j14u32 :
    jointPrice 14 32 Rated.leaf14 Computed.batch14 * 2^196 ≤
      348974744934479 * (32 * (64^14 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) ((((((((block14u32b0.add block14u32b1).add block14u32b2).add block14u32b4).add block14u32b9).add block14u32b11).add block14u32b18).add block14u32b23).add block14u32b45) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 14.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem v14a9b5d2c0h6 : Margin.Ledger 14 2
    (Margin.task 14 Rated.rates14 Rated.diag14 9 5 2) 0 6 16403767933763 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v14a9b5d2c6h12 : Margin.Ledger 14 2
    (Margin.task 14 Rated.rates14 Rated.diag14 9 5 2) 6 12 611863486994 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v14a9b5d3c0h6 : Margin.Ledger 14 3
    (Margin.task 14 Rated.rates14 Rated.diag14 9 5 3) 0 6 15379992189050 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v14a9b5d3c6h12 : Margin.Ledger 14 3
    (Margin.task 14 Rated.rates14 Rated.diag14 9 5 3) 6 12 532011325826 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v14u16 :
    32927634935633 * (16 * (64^14 * Fixed.two)) ≤
      Margin.rebate 14 16 (Board.rate 14 Rated.rates14 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed14
    (v14a9b5d2c0h6.add v14a9b5d2c6h12)
    (v14a9b5d3c0h6.add v14a9b5d3c6h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 14.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q14u16 : products 16 14 ≤ (34963855519418264 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_rebate (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid146 Rated.verified14 Computed.valid14 Rated.checked14
    Rated.confirmed14 Rated.signed14 i14u16 (y14u16 Computed.batch14)
    h14u16 f14u16 j14u16 v14u16 (by decide +kernel)

theorem q14u32 : products 32 14 ≤ (4991768763978500 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid146 Rated.verified14 Computed.valid14 Rated.checked14
    Rated.confirmed14 Rated.signed14 i14u32 (y14u32 Computed.batch14)
    h14u32 f14u32 j14u32 (by decide +kernel)

theorem q14u64 : products 64 14 ≤ (4384338413782964 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid146 Rated.verified14 Computed.valid14 Rated.checked14
    Rated.confirmed14 Rated.signed14 i14u64 (y14u64 Computed.batch14)
    h14u32 f14u32 j14u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 15.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i15u16 : Rated.Plan.subtotal 16 15 Rated.first15 * 2^196 ≤
    39316653212104137 * (16 * (64^15 * Fixed.two)) := by decide +kernel

theorem i15u32 : Rated.Plan.subtotal 32 15 Rated.first15 * 2^196 ≤
    7096539799840938 * (32 * (64^15 * Fixed.two)) := by decide +kernel

theorem i15u64 : Rated.Plan.subtotal 64 15 Rated.first15 * 2^196 ≤
    6874289318231902 * (64 * (64^15 * Fixed.two)) := by decide +kernel

theorem h15u16 : Ridge.wide 15 16 Rated.diag15 * 2^196 ≤
    1451033608702142 * (16 * (64^15 * Fixed.two)) := by decide +kernel

theorem h15u32 : Ridge.wide 15 32 Rated.diag15 * 2^196 ≤
    113960633384921 * (32 * (64^15 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 15.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f15u16 : Ridge.narrow 15 16 Rated.rates15 * 2^196 ≤
    2836317704121174 * (16 * (64^15 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct15u16
  rw [show Pocket.price 15 16 Rated.shifted15 = 2836317704121174 by decide +kernel] at E
  exact E

theorem f15u32 : Ridge.narrow 15 32 Rated.rates15 * 2^196 ≤
    349255807040969 * (32 * (64^15 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct15u32
  rw [show Pocket.price 15 32 Rated.shifted15 = 349255807040969 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 15.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book15u16 := Projection.Reflect.page 15 16 Rated.leaf15 Computed.batch15

theorem block15u16b0 : book15u16.Paid 0 1 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block15u16b1 : book15u16.Paid 1 2 1 := by
  exact Projection.Fast.Page.check (i:=1) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block15u16b2 : book15u16.Paid 2 4 1 := by
  exact Projection.Fast.Page.check (i:=2) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block15u16b4 : book15u16.Paid 4 7 1 := by
  exact Projection.Fast.Page.check (i:=4) (n:=3) (by decide +kernel) (by decide +kernel)

theorem block15u16b7 : book15u16.Paid 7 10 549335358107789 := by
  exact Projection.Fast.Page.check (i:=7) (n:=3) (by decide +kernel) (by decide +kernel)

theorem block15u16b10 : book15u16.Paid 10 12 2853604481760195 := by
  exact Projection.Fast.Page.check (i:=10) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block15u16b12 : book15u16.Paid 12 18 52315481299786 := by
  exact Projection.Fast.Page.check (i:=12) (n:=6) (by decide +kernel) (by decide +kernel)

theorem block15u16b18 : book15u16.Paid 18 21 3816741633503758 := by
  exact Projection.Fast.Page.check (i:=18) (n:=3) (by decide +kernel) (by decide +kernel)

theorem block15u16b21 : book15u16.Paid 21 30 151041661771079 := by
  exact Projection.Fast.Page.check (i:=21) (n:=9) (by decide +kernel) (by decide +kernel)

theorem block15u16b30 : book15u16.Paid 30 64 57784500219 := by
  exact Projection.Fast.Page.check (i:=30) (n:=34) (by decide +kernel) (by decide +kernel)

theorem j15u16 :
    jointPrice 15 16 Rated.leaf15 Computed.batch15 * 2^196 ≤
      7423096400942831 * (16 * (64^15 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) (((((((((block15u16b0.add block15u16b1).add block15u16b2).add block15u16b4).add block15u16b7).add block15u16b10).add block15u16b12).add block15u16b18).add block15u16b21).add block15u16b30) ?_
  decide +kernel

noncomputable def book15u32 := Projection.Reflect.page 15 32 Rated.leaf15 Computed.batch15

theorem block15u32b0 : book15u32.Paid 0 1 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block15u32b1 : book15u32.Paid 1 2 1 := by
  exact Projection.Fast.Page.check (i:=1) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block15u32b2 : book15u32.Paid 2 4 1 := by
  exact Projection.Fast.Page.check (i:=2) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block15u32b4 : book15u32.Paid 4 7 1 := by
  exact Projection.Fast.Page.check (i:=4) (n:=3) (by decide +kernel) (by decide +kernel)

theorem block15u32b7 : book15u32.Paid 7 10 94508314448219 := by
  exact Projection.Fast.Page.check (i:=7) (n:=3) (by decide +kernel) (by decide +kernel)

theorem block15u32b10 : book15u32.Paid 10 12 376856650849939 := by
  exact Projection.Fast.Page.check (i:=10) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block15u32b12 : book15u32.Paid 12 18 1690001498032 := by
  exact Projection.Fast.Page.check (i:=12) (n:=6) (by decide +kernel) (by decide +kernel)

theorem block15u32b18 : book15u32.Paid 18 21 391260616739726 := by
  exact Projection.Fast.Page.check (i:=18) (n:=3) (by decide +kernel) (by decide +kernel)

theorem block15u32b21 : book15u32.Paid 21 30 4592085594170 := by
  exact Projection.Fast.Page.check (i:=21) (n:=9) (by decide +kernel) (by decide +kernel)

theorem block15u32b30 : book15u32.Paid 30 64 481507638 := by
  exact Projection.Fast.Page.check (i:=30) (n:=34) (by decide +kernel) (by decide +kernel)

theorem j15u32 :
    jointPrice 15 32 Rated.leaf15 Computed.batch15 * 2^196 ≤
      868908150637729 * (32 * (64^15 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) (((((((((block15u32b0.add block15u32b1).add block15u32b2).add block15u32b4).add block15u32b7).add block15u32b10).add block15u32b12).add block15u32b18).add block15u32b21).add block15u32b30) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 15.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem v15a9b5d2c0h6 : Margin.Ledger 15 2
    (Margin.task 15 Rated.rates15 Rated.diag15 9 5 2) 0 6 79414044249845 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v15a9b5d2c6h12 : Margin.Ledger 15 2
    (Margin.task 15 Rated.rates15 Rated.diag15 9 5 2) 6 12 3659824963652 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v15a9b5d3c0h6 : Margin.Ledger 15 3
    (Margin.task 15 Rated.rates15 Rated.diag15 9 5 3) 0 6 76837210932694 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v15a9b5d3c6h12 : Margin.Ledger 15 3
    (Margin.task 15 Rated.rates15 Rated.diag15 9 5 3) 6 12 3322020544552 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v15u16 :
    163233100690743 * (16 * (64^15 * Fixed.two)) ≤
      Margin.rebate 15 16 (Board.rate 15 Rated.rates15 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed15
    (v15a9b5d2c0h6.add v15a9b5d2c6h12)
    (v15a9b5d3c0h6.add v15a9b5d3c6h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 15.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q15u16 : products 16 15 ≤ (84593784939765739 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_rebate (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid156 Rated.verified15 Computed.valid15 Rated.checked15
    Rated.confirmed15 Rated.signed15 i15u16 (y15u16 Computed.batch15)
    h15u16 f15u16 j15u16 v15u16 (by decide +kernel)

theorem q15u32 : products 32 15 ≤ (11751607218432057 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid156 Rated.verified15 Computed.valid15 Rated.checked15
    Rated.confirmed15 Rated.signed15 i15u32 (y15u32 Computed.batch15)
    h15u32 f15u32 j15u32 (by decide +kernel)

theorem q15u64 : products 64 15 ≤ (10242638331535264 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid156 Rated.verified15 Computed.valid15 Rated.checked15
    Rated.confirmed15 Rated.signed15 i15u64 (y15u64 Computed.batch15)
    h15u32 f15u32 j15u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
