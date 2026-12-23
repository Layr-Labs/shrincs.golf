import ShrincsGolfCandidate.Match.PairedClassRates
import ShrincsGolfCandidate.Match.PairedQuoted25
import ShrincsGolfCandidate.Match.PairedShift25
import ShrincsGolfCandidate.Match.PairedShared25
import ShrincsGolfCandidate.Match.PairedClassHigh
import ShrincsGolfCandidate.Match.PairedEntry25
import ShrincsGolfCandidate.Match.PairedMargin
import ShrincsGolfCandidate.Match.PairedMarginRules
import ShrincsGolfCandidate.Match.PairedDistant
import ShrincsGolfCandidate.Match.PairedEntry26
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Both endpoints and each price are checked by the kernel.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

macro "paySlice25 " nm:ident book:ident i:num j:num k:num w:num : command =>
  `(theorem $nm : Projection.Fast.Page.Paid $book $i $j $w := by
       rootLong $book $i $k)

macro "creditSlice25 " nm:ident op:ident q:num r:ident t:ident
    m:num n:num d:num i:num j:num w:num : command =>
  `(theorem $nm : Margin.Ledger $q $d ($op $q $r $t $m $n $d) $i $j $w :=
       Margin.Ledger.check (by decide +kernel) (by decide +kernel))

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 25.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i25u16 : Rated.Plan.subtotal 16 25 Rated.first25 * 2^196 ≤
    53554583260107052327 * (16 * (64^25 * Fixed.two)) := by decide +kernel

theorem i25u32 : Rated.Plan.subtotal 32 25 Rated.first25 * 2^196 ≤
    8842915951775452937 * (32 * (64^25 * Fixed.two)) := by decide +kernel

theorem i25u64 : Rated.Plan.subtotal 64 25 Rated.first25 * 2^196 ≤
    6742037427292910847 * (64 * (64^25 * Fixed.two)) := by decide +kernel

theorem h25u16 : Ridge.wide 25 16 Rated.diag25 * 2^196 ≤
    22768814413183241396 * (16 * (64^25 * Fixed.two)) := by decide +kernel

theorem h25u32 : Ridge.wide 25 32 Rated.diag25 * 2^196 ≤
    299649875982607566 * (32 * (64^25 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 25.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f25u16 : Ridge.narrow 25 16 Rated.rates25 * 2^196 ≤
    10899329959683697578 * (16 * (64^25 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct25u16
  rw [show Pocket.price 25 16 Rated.shifted25 = 10899329959683697578 by decide +kernel] at E
  exact E

theorem f25u32 : Ridge.narrow 25 32 Rated.rates25 * 2^196 ≤
    1134574121968872634 * (32 * (64^25 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct25u32
  rw [show Pocket.price 25 32 Rated.shifted25 = 1134574121968872634 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 25.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book25u16 := Projection.Reflect.longPage 25 16 Rated.leaf25 Computed.batch25
rootBook book25u16

paySlice25 block25u16b0 book25u16 0 1 1 1
paySlice25 block25u16b1 book25u16 1 2 1 5142
paySlice25 block25u16b2 book25u16 2 3 1 3781
paySlice25 block25u16b3 book25u16 3 4 1 127
paySlice25 block25u16b4 book25u16 4 5 1 2
paySlice25 block25u16b5 book25u16 5 6 1 1
paySlice25 block25u16b6 book25u16 6 7 1 1
paySlice25 block25u16b7 book25u16 7 9 2 1
paySlice25 block25u16b9 book25u16 9 10 1 1272896314424199419
paySlice25 block25u16b10 book25u16 10 11 1 6277351100191814952
paySlice25 block25u16b11 book25u16 11 12 1 1106661011525026045
paySlice25 block25u16b12 book25u16 12 13 1 314191036673284288
paySlice25 block25u16b13 book25u16 13 14 1 7334168520811966
paySlice25 block25u16b14 book25u16 14 15 1 98522808628973
paySlice25 block25u16b15 book25u16 15 18 3 616179104991
paySlice25 block25u16b18 book25u16 18 19 1 7793677887736557156
paySlice25 block25u16b19 book25u16 19 20 1 2525053710418408214
paySlice25 block25u16b20 book25u16 20 21 1 516870894548213433
paySlice25 block25u16b21 book25u16 21 22 1 11851442404884330
paySlice25 block25u16b22 book25u16 22 23 1 161089607885928
paySlice25 block25u16b23 book25u16 23 27 4 1042342628358
paySlice25 block25u16b27 book25u16 27 28 1 670368065966774392
paySlice25 block25u16b28 book25u16 28 29 1 53583409684169559
paySlice25 block25u16b29 book25u16 29 30 1 1195136153458074
paySlice25 block25u16b30 book25u16 30 31 1 16170921575629
paySlice25 block25u16b31 book25u16 31 36 5 101955319912
paySlice25 block25u16b36 book25u16 36 37 1 1034814549905928
paySlice25 block25u16b37 book25u16 37 38 1 45368744512836
paySlice25 block25u16b38 book25u16 38 39 1 591325852816
paySlice25 block25u16b39 book25u16 39 45 6 3620526498
paySlice25 block25u16b45 book25u16 45 46 1 476147944430
paySlice25 block25u16b46 book25u16 46 54 8 12016192797
paySlice25 block25u16b54 book25u16 54 64 10 73233315
theorem j25u16 :
    jointPrice 25 16 Rated.leaf25 Computed.batch25 * 2^196 ≤
      20552392988540923296 * (16 * (64^25 * Fixed.two)) := by
  refine Projection.Reflect.settle (U:=16) (.inl rfl) ((((((((((((((((((((((((((((((((block25u16b0.add block25u16b1).add block25u16b2).add block25u16b3).add block25u16b4).add block25u16b5).add block25u16b6).add block25u16b7).add block25u16b9).add block25u16b10).add block25u16b11).add block25u16b12).add block25u16b13).add block25u16b14).add block25u16b15).add block25u16b18).add block25u16b19).add block25u16b20).add block25u16b21).add block25u16b22).add block25u16b23).add block25u16b27).add block25u16b28).add block25u16b29).add block25u16b30).add block25u16b31).add block25u16b36).add block25u16b37).add block25u16b38).add block25u16b39).add block25u16b45).add block25u16b46).add block25u16b54) ?_
  decide +kernel

noncomputable def book25u32 := Projection.Reflect.longPage 25 32 Rated.leaf25 Computed.batch25
rootBook book25u32

paySlice25 block25u32b0 book25u32 0 1 1 1
paySlice25 block25u32b1 book25u32 1 2 1 3199
paySlice25 block25u32b2 book25u32 2 3 1 2157
paySlice25 block25u32b3 book25u32 3 4 1 40
paySlice25 block25u32b4 book25u32 4 5 1 1
paySlice25 block25u32b5 book25u32 5 6 1 1
paySlice25 block25u32b6 book25u32 6 7 1 1
paySlice25 block25u32b7 book25u32 7 9 2 1
paySlice25 block25u32b9 book25u32 9 10 1 181600178339062797
paySlice25 block25u32b10 book25u32 10 11 1 761125145074073197
paySlice25 block25u32b11 book25u32 11 12 1 72252199318387394
paySlice25 block25u32b12 book25u32 12 13 1 9191816047599172
paySlice25 block25u32b13 book25u32 13 14 1 118412188221484
paySlice25 block25u32b14 book25u32 14 15 1 951000478121
paySlice25 block25u32b15 book25u32 15 18 3 3994505853
paySlice25 block25u32b18 book25u32 18 19 1 814997878192409352
paySlice25 block25u32b19 book25u32 19 20 1 146152799473298965
paySlice25 block25u32b20 book25u32 20 21 1 14752877468091101
paySlice25 block25u32b21 book25u32 21 22 1 185712921146746
paySlice25 block25u32b22 book25u32 22 23 1 1480655661557
paySlice25 block25u32b23 book25u32 23 27 4 6441826092
paySlice25 block25u32b27 book25u32 27 28 1 19957814914581912
paySlice25 block25u32b28 book25u32 28 29 1 850451028630486
paySlice25 block25u32b29 book25u32 29 30 1 10186363794573
paySlice25 block25u32b30 book25u32 30 31 1 80151867830
paySlice25 block25u32b31 book25u32 31 36 5 336351823
paySlice25 block25u32b36 book25u32 36 37 1 8574071526361
paySlice25 block25u32b37 book25u32 37 38 1 200154270578
paySlice25 block25u32b38 book25u32 38 39 1 1497884650
paySlice25 block25u32b39 book25u32 39 45 6 6029617
paySlice25 block25u32b45 book25u32 45 46 1 1104640631
paySlice25 block25u32b46 book25u32 46 54 8 15723814
paySlice25 block25u32b54 book25u32 54 64 10 53041
theorem j25u32 :
    jointPrice 25 32 Rated.leaf25 Computed.batch25 * 2^196 ≤
      2021206770760122549 * (32 * (64^25 * Fixed.two)) := by
  refine Projection.Reflect.settle (U:=32) (.inr rfl) ((((((((((((((((((((((((((((((((block25u32b0.add block25u32b1).add block25u32b2).add block25u32b3).add block25u32b4).add block25u32b5).add block25u32b6).add block25u32b7).add block25u32b9).add block25u32b10).add block25u32b11).add block25u32b12).add block25u32b13).add block25u32b14).add block25u32b15).add block25u32b18).add block25u32b19).add block25u32b20).add block25u32b21).add block25u32b22).add block25u32b23).add block25u32b27).add block25u32b28).add block25u32b29).add block25u32b30).add block25u32b31).add block25u32b36).add block25u32b37).add block25u32b38).add block25u32b39).add block25u32b45).add block25u32b46).add block25u32b54) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 25.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice25 v25a9b5d2c0h4 Margin.task 25 Rated.rates25 Rated.diag25 9 5 2 0 4 4151648807966011540
creditSlice25 v25a9b5d2c4h5 Margin.task 25 Rated.rates25 Rated.diag25 9 5 2 4 5 1135840176181513689
creditSlice25 v25a9b5d2c5h6 Margin.task 25 Rated.rates25 Rated.diag25 9 5 2 5 6 331158674061878035
creditSlice25 v25a9b5d2c6h10 Margin.task 25 Rated.rates25 Rated.diag25 9 5 2 6 10 579845395421740451
creditSlice25 v25a9b5d2c10h11 Margin.task 25 Rated.rates25 Rated.diag25 9 5 2 10 11 141508120087611194
creditSlice25 v25a9b5d2c11h12 Margin.task 25 Rated.rates25 Rated.diag25 9 5 2 11 12 37964164213386287
creditSlice25 v25a9b5d3c0h4 Margin.task 25 Rated.rates25 Rated.diag25 9 5 3 0 4 4700157018997834042
creditSlice25 v25a9b5d3c4h5 Margin.task 25 Rated.rates25 Rated.diag25 9 5 3 4 5 1311821320451773565
creditSlice25 v25a9b5d3c5h6 Margin.task 25 Rated.rates25 Rated.diag25 9 5 3 5 6 379857580714622844
creditSlice25 v25a9b5d3c6h10 Margin.task 25 Rated.rates25 Rated.diag25 9 5 3 6 10 633735506647793989
creditSlice25 v25a9b5d3c10h11 Margin.task 25 Rated.rates25 Rated.diag25 9 5 3 10 11 159672011284737228
creditSlice25 v25a9b5d3c11h12 Margin.task 25 Rated.rates25 Rated.diag25 9 5 3 11 12 42719605767271587
theorem v25u16 :
    13605928381796174451 * (16 * (64^25 * Fixed.two)) ≤
      Margin.rebate 25 16 (Board.rate 25 Rated.rates25 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed25
    (((((v25a9b5d2c0h4.add v25a9b5d2c4h5).add v25a9b5d2c5h6).add v25a9b5d2c6h10).add v25a9b5d2c10h11).add v25a9b5d2c11h12)
    (((((v25a9b5d3c0h4.add v25a9b5d3c4h5).add v25a9b5d3c5h6).add v25a9b5d3c6h10).add v25a9b5d3c10h11).add v25a9b5d3c11h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root different-residue credit at load 25.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice25 u25a9b5d2c0h4 Distant.task 25 Rated.rates25 Rated.diag25 9 5 2 0 4 593669231915949948
creditSlice25 u25a9b5d2c4h5 Distant.task 25 Rated.rates25 Rated.diag25 9 5 2 4 5 137080660376545508
creditSlice25 u25a9b5d2c5h6 Distant.task 25 Rated.rates25 Rated.diag25 9 5 2 5 6 25733500688516094
creditSlice25 u25a9b5d2c6h10 Distant.task 25 Rated.rates25 Rated.diag25 9 5 2 6 10 44979172374862099
creditSlice25 u25a9b5d2c10h11 Distant.task 25 Rated.rates25 Rated.diag25 9 5 2 10 11 2690037225104052
creditSlice25 u25a9b5d2c11h12 Distant.task 25 Rated.rates25 Rated.diag25 9 5 2 11 12 12245918894816
creditSlice25 u25a9b5d3c0h4 Distant.task 25 Rated.rates25 Rated.diag25 9 5 3 0 4 656258641639648182
creditSlice25 u25a9b5d3c4h5 Distant.task 25 Rated.rates25 Rated.diag25 9 5 3 4 5 195946631041917289
creditSlice25 u25a9b5d3c5h6 Distant.task 25 Rated.rates25 Rated.diag25 9 5 3 5 6 58357432101605240
creditSlice25 u25a9b5d3c6h10 Distant.task 25 Rated.rates25 Rated.diag25 9 5 3 6 10 89833470255296424
creditSlice25 u25a9b5d3c10h11 Distant.task 25 Rated.rates25 Rated.diag25 9 5 3 10 11 24180690944203064
creditSlice25 u25a9b5d3c11h12 Distant.task 25 Rated.rates25 Rated.diag25 9 5 3 11 12 6647135559491569
theorem u25u16 :
    1835388850042034285 * (16 * (64^25 * Fixed.two)) ≤
      Distant.rebate 25 16 (Board.rate 25 Rated.rates25 16 true) * 2^196 := by
  have M := Distant.finish (L:=9) (K:=5) Rated.confirmed25
    (((((u25a9b5d2c0h4.add u25a9b5d2c4h5).add u25a9b5d2c5h6).add u25a9b5d2c6h10).add u25a9b5d2c10h11).add u25a9b5d2c11h12)
    (((((u25a9b5d3c0h4.add u25a9b5d3c4h5).add u25a9b5d3c5h6).add u25a9b5d3c6h10).add u25a9b5d3c10h11).add u25a9b5d3c11h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 25.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q25u16 : products 16 25 ≤ (147923501893093916864 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_both (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid256 Rated.verified25 Computed.valid25 Rated.checked25
    Rated.confirmed25 Rated.signed25 i25u16 (y25u16 Computed.batch25)
    h25u16 f25u16 j25u16 v25u16 u25u16 (by decide +kernel)

theorem q25u32 : products 32 25 ≤ (17261812628180426947 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid256 Rated.verified25 Computed.valid25 Rated.checked25
    Rated.confirmed25 Rated.signed25 i25u32 (y25u32 Computed.batch25)
    h25u32 f25u32 j25u32 (by decide +kernel)

theorem q25u64 : products 64 25 ≤ (14714761615361986447 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid256 Rated.verified25 Computed.valid25 Rated.checked25
    Rated.confirmed25 Rated.signed25 i25u64 (y25u64 Computed.batch25)
    h25u32 f25u32 j25u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 26.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i26u16 : Rated.Plan.subtotal 16 26 Rated.first26 * 2^196 ≤
    100521322433662488348 * (16 * (64^26 * Fixed.two)) := by decide +kernel

theorem i26u32 : Rated.Plan.subtotal 32 26 Rated.first26 * 2^196 ≤
    16511549460481140212 * (32 * (64^26 * Fixed.two)) := by decide +kernel

theorem i26u64 : Rated.Plan.subtotal 64 26 Rated.first26 * 2^196 ≤
    12238446170313894417 * (64 * (64^26 * Fixed.two)) := by decide +kernel

theorem h26u16 : Ridge.wide 26 16 Rated.diag26 * 2^196 ≤
    52937200563631094876 * (16 * (64^26 * Fixed.two)) := by decide +kernel

theorem h26u32 : Ridge.wide 26 32 Rated.diag26 * 2^196 ≤
    619901357997609998 * (32 * (64^26 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 26.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f26u16 : Ridge.narrow 26 16 Rated.rates26 * 2^196 ≤
    22203234027563995652 * (16 * (64^26 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct26u16
  rw [show Pocket.price 26 16 Rated.shifted26 = 22203234027563995652 by decide +kernel] at E
  exact E

theorem f26u32 : Ridge.narrow 26 32 Rated.rates26 * 2^196 ≤
    2290476517893716795 * (32 * (64^26 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct26u32
  rw [show Pocket.price 26 32 Rated.shifted26 = 2290476517893716795 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 26.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book26u16 := Projection.Reflect.longPage 26 16 Rated.leaf26 Computed.batch26
rootBook book26u16

paySlice25 block26u16b0 book26u16 0 1 1 1
paySlice25 block26u16b1 book26u16 1 2 1 27590
paySlice25 block26u16b2 book26u16 2 3 1 21381
paySlice25 block26u16b3 book26u16 3 4 1 824
paySlice25 block26u16b4 book26u16 4 5 1 11
paySlice25 block26u16b5 book26u16 5 6 1 1
paySlice25 block26u16b6 book26u16 6 7 1 1
paySlice25 block26u16b7 book26u16 7 9 2 1
paySlice25 block26u16b9 book26u16 9 10 1 2566391866137284902
paySlice25 block26u16b10 book26u16 10 11 1 12490624413985350590
paySlice25 block26u16b11 book26u16 11 12 1 2301121384747894906
paySlice25 block26u16b12 book26u16 12 13 1 640399707611235035
paySlice25 block26u16b13 book26u16 13 14 1 15523607164322669
paySlice25 block26u16b14 book26u16 14 15 1 215841570285293
paySlice25 block26u16b15 book26u16 15 18 3 1387193486923
paySlice25 block26u16b18 book26u16 18 19 1 15340427552063059547
paySlice25 block26u16b19 book26u16 19 20 1 5171699984256736089
paySlice25 block26u16b20 book26u16 20 21 1 1039799414174834352
paySlice25 block26u16b21 book26u16 21 22 1 24811952506909283
paySlice25 block26u16b22 book26u16 22 23 1 349407956642324
paySlice25 block26u16b23 book26u16 23 27 4 2317878821094
paySlice25 block26u16b27 book26u16 27 28 1 1340199033518100190
paySlice25 block26u16b28 book26u16 28 29 1 111668331785223248
paySlice25 block26u16b29 book26u16 29 30 1 2601057949912222
paySlice25 block26u16b30 book26u16 30 31 1 36489431732946
paySlice25 block26u16b31 book26u16 31 36 5 236383486461
paySlice25 block26u16b36 book26u16 36 37 1 2256709882841227
paySlice25 block26u16b37 book26u16 37 38 1 103494135150695
paySlice25 block26u16b38 book26u16 38 39 1 1403399151552
paySlice25 block26u16b39 book26u16 39 45 6 8853498020
paySlice25 block26u16b45 book26u16 45 46 1 1140739952960
paySlice25 block26u16b46 book26u16 46 47 1 29894118220
paySlice25 block26u16b47 book26u16 47 55 8 373606021
paySlice25 block26u16b55 book26u16 55 64 9 2285679
theorem j26u16 :
    jointPrice 26 16 Rated.leaf26 Computed.batch26 * 2^196 ≤
      41048236773595972259 * (16 * (64^26 * Fixed.two)) := by
  refine Projection.Reflect.settle (U:=16) (.inl rfl) (((((((((((((((((((((((((((((((((block26u16b0.add block26u16b1).add block26u16b2).add block26u16b3).add block26u16b4).add block26u16b5).add block26u16b6).add block26u16b7).add block26u16b9).add block26u16b10).add block26u16b11).add block26u16b12).add block26u16b13).add block26u16b14).add block26u16b15).add block26u16b18).add block26u16b19).add block26u16b20).add block26u16b21).add block26u16b22).add block26u16b23).add block26u16b27).add block26u16b28).add block26u16b29).add block26u16b30).add block26u16b31).add block26u16b36).add block26u16b37).add block26u16b38).add block26u16b39).add block26u16b45).add block26u16b46).add block26u16b47).add block26u16b55) ?_
  decide +kernel

noncomputable def book26u32 := Projection.Reflect.longPage 26 32 Rated.leaf26 Computed.batch26
rootBook book26u32

paySlice25 block26u32b0 book26u32 0 1 1 1
paySlice25 block26u32b1 book26u32 1 2 1 16707
paySlice25 block26u32b2 book26u32 2 3 1 12040
paySlice25 block26u32b3 book26u32 3 4 1 253
paySlice25 block26u32b4 book26u32 4 5 1 2
paySlice25 block26u32b5 book26u32 5 6 1 1
paySlice25 block26u32b6 book26u32 6 7 1 1
paySlice25 block26u32b7 book26u32 7 9 2 1
paySlice25 block26u32b9 book26u32 9 10 1 361578128379094646
paySlice25 block26u32b10 book26u32 10 11 1 1504532992389740110
paySlice25 block26u32b11 book26u32 11 12 1 149421789137714732
paySlice25 block26u32b12 book26u32 12 13 1 18755566872459526
paySlice25 block26u32b13 book26u32 13 14 1 252516594540038
paySlice25 block26u32b14 book26u32 14 15 1 2117302562233
paySlice25 block26u32b15 book26u32 15 18 3 9223926085
paySlice25 block26u32b18 book26u32 18 19 1 1600762188795561483
paySlice25 block26u32b19 book26u32 19 20 1 299105280270909614
paySlice25 block26u32b20 book26u32 20 21 1 29749577398844389
paySlice25 block26u32b21 book26u32 21 22 1 392053711700519
paySlice25 block26u32b22 book26u32 22 23 1 3270268268129
paySlice25 block26u32b23 book26u32 23 27 4 14732755310
paySlice25 block26u32b27 book26u32 27 28 1 39912851426193565
paySlice25 block26u32b28 book26u32 28 29 1 1777396929858447
paySlice25 block26u32b29 book26u32 29 30 1 22372942795841
paySlice25 block26u32b30 book26u32 30 31 1 184476675648
paySlice25 block26u32b31 book26u32 31 36 5 803850608
paySlice25 block26u32b36 book26u32 36 37 1 18799711059076
paySlice25 block26u32b37 book26u32 37 38 1 462179028083
paySlice25 block26u32b38 book26u32 38 39 1 3637674422
paySlice25 block26u32b39 book26u32 39 45 6 15256424
paySlice25 block26u32b45 book26u32 45 46 1 2696468366
paySlice25 block26u32b46 book26u32 46 47 1 40384814
paySlice25 block26u32b47 book26u32 47 55 8 306603
paySlice25 block26u32b55 book26u32 55 64 9 1116
theorem j26u32 :
    jointPrice 26 32 Rated.leaf26 Computed.batch26 * 2^196 ≤
      4006287579937658834 * (32 * (64^26 * Fixed.two)) := by
  refine Projection.Reflect.settle (U:=32) (.inr rfl) (((((((((((((((((((((((((((((((((block26u32b0.add block26u32b1).add block26u32b2).add block26u32b3).add block26u32b4).add block26u32b5).add block26u32b6).add block26u32b7).add block26u32b9).add block26u32b10).add block26u32b11).add block26u32b12).add block26u32b13).add block26u32b14).add block26u32b15).add block26u32b18).add block26u32b19).add block26u32b20).add block26u32b21).add block26u32b22).add block26u32b23).add block26u32b27).add block26u32b28).add block26u32b29).add block26u32b30).add block26u32b31).add block26u32b36).add block26u32b37).add block26u32b38).add block26u32b39).add block26u32b45).add block26u32b46).add block26u32b47).add block26u32b55) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 26.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice25 v26a9b5d2c0h4 Margin.task 26 Rated.rates26 Rated.diag26 9 5 2 0 4 9396230401240738202
creditSlice25 v26a9b5d2c4h5 Margin.task 26 Rated.rates26 Rated.diag26 9 5 2 4 5 2826670698860821581
creditSlice25 v26a9b5d2c5h6 Margin.task 26 Rated.rates26 Rated.diag26 9 5 2 5 6 886352385575727213
creditSlice25 v26a9b5d2c6h10 Margin.task 26 Rated.rates26 Rated.diag26 9 5 2 6 10 1400213949112521405
creditSlice25 v26a9b5d2c10h11 Margin.task 26 Rated.rates26 Rated.diag26 9 5 2 10 11 378996478002699561
creditSlice25 v26a9b5d2c11h12 Margin.task 26 Rated.rates26 Rated.diag26 9 5 2 11 12 110008441413892238
creditSlice25 v26a9b5d3c0h4 Margin.task 26 Rated.rates26 Rated.diag26 9 5 3 0 4 10744881426354615650
creditSlice25 v26a9b5d3c4h5 Margin.task 26 Rated.rates26 Rated.diag26 9 5 3 4 5 3292695954263013896
creditSlice25 v26a9b5d3c5h6 Margin.task 26 Rated.rates26 Rated.diag26 9 5 3 5 6 1025498769349423468
creditSlice25 v26a9b5d3c6h10 Margin.task 26 Rated.rates26 Rated.diag26 9 5 3 6 10 1547289086401178828
creditSlice25 v26a9b5d3c10h11 Margin.task 26 Rated.rates26 Rated.diag26 9 5 3 10 11 431512472320875139
creditSlice25 v26a9b5d3c11h12 Margin.task 26 Rated.rates26 Rated.diag26 9 5 3 11 12 124908107433874092
theorem v26u16 :
    32165258170329381273 * (16 * (64^26 * Fixed.two)) ≤
      Margin.rebate 26 16 (Board.rate 26 Rated.rates26 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed26
    (((((v26a9b5d2c0h4.add v26a9b5d2c4h5).add v26a9b5d2c5h6).add v26a9b5d2c6h10).add v26a9b5d2c10h11).add v26a9b5d2c11h12)
    (((((v26a9b5d3c0h4.add v26a9b5d3c4h5).add v26a9b5d3c5h6).add v26a9b5d3c6h10).add v26a9b5d3c10h11).add v26a9b5d3c11h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root different-residue credit at load 26.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice25 u26a9b5d2c0h4 Distant.task 26 Rated.rates26 Rated.diag26 9 5 2 0 4 1439397288170956791
creditSlice25 u26a9b5d2c4h5 Distant.task 26 Rated.rates26 Rated.diag26 9 5 2 4 5 361488315007638252
creditSlice25 u26a9b5d2c5h6 Distant.task 26 Rated.rates26 Rated.diag26 9 5 2 5 6 71204128362739652
creditSlice25 u26a9b5d2c6h10 Distant.task 26 Rated.rates26 Rated.diag26 9 5 2 6 10 107058888129678006
creditSlice25 u26a9b5d2c10h11 Distant.task 26 Rated.rates26 Rated.diag26 9 5 2 10 11 6278377850984622
creditSlice25 u26a9b5d2c11h12 Distant.task 26 Rated.rates26 Rated.diag26 9 5 2 11 12 24601186945634
creditSlice25 u26a9b5d3c0h4 Distant.task 26 Rated.rates26 Rated.diag26 9 5 3 0 4 1605990351847833200
creditSlice25 u26a9b5d3c4h5 Distant.task 26 Rated.rates26 Rated.diag26 9 5 3 4 5 526872743671736424
creditSlice25 u26a9b5d3c5h6 Distant.task 26 Rated.rates26 Rated.diag26 9 5 3 5 6 168836959305190010
creditSlice25 u26a9b5d3c6h10 Distant.task 26 Rated.rates26 Rated.diag26 9 5 3 6 10 234840090562777479
creditSlice25 u26a9b5d3c10h11 Distant.task 26 Rated.rates26 Rated.diag26 9 5 3 10 11 70018509885892417
creditSlice25 u26a9b5d3c11h12 Distant.task 26 Rated.rates26 Rated.diag26 9 5 3 11 12 20832844370362519
theorem u26u16 :
    4612843098352735006 * (16 * (64^26 * Fixed.two)) ≤
      Distant.rebate 26 16 (Board.rate 26 Rated.rates26 16 true) * 2^196 := by
  have M := Distant.finish (L:=9) (K:=5) Rated.confirmed26
    (((((u26a9b5d2c0h4.add u26a9b5d2c4h5).add u26a9b5d2c5h6).add u26a9b5d2c6h10).add u26a9b5d2c10h11).add u26a9b5d2c11h12)
    (((((u26a9b5d3c0h4.add u26a9b5d3c4h5).add u26a9b5d3c5h6).add u26a9b5d3c6h10).add u26a9b5d3c10h11).add u26a9b5d3c11h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 26.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q26u16 : products 16 26 ≤ (284175576613732241637 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_both (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid266 Rated.verified26 Computed.valid26 Rated.checked26
    Rated.confirmed26 Rated.signed26 i26u16 (y26u16 Computed.batch26)
    h26u16 f26u16 j26u16 v26u16 u26u16 (by decide +kernel)

theorem q26u32 : products 32 26 ≤ (32722648079166474186 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid266 Rated.verified26 Computed.valid26 Rated.checked26
    Rated.confirmed26 Rated.signed26 i26u32 (y26u32 Computed.batch26)
    h26u32 f26u32 j26u32 (by decide +kernel)

theorem q26u64 : products 64 26 ≤ (28067095273240535889 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid266 Rated.verified26 Computed.valid26 Rated.checked26
    Rated.confirmed26 Rated.signed26 i26u64 (y26u64 Computed.batch26)
    h26u32 f26u32 j26u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
