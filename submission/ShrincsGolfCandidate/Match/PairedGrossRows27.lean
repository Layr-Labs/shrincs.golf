import ShrincsGolfCandidate.Match.PairedClassRates
import ShrincsGolfCandidate.Match.PairedLeaf27
import ShrincsGolfCandidate.Match.PairedShift27
import ShrincsGolfCandidate.Match.PairedShared27
import ShrincsGolfCandidate.Match.PairedClassHigh
import ShrincsGolfCandidate.Match.PairedEntry27
import ShrincsGolfCandidate.Match.PairedMargin
import ShrincsGolfCandidate.Match.PairedMarginRules
import ShrincsGolfCandidate.Match.PairedDistant
import ShrincsGolfCandidate.Match.PairedQuoted27
import ShrincsGolfCandidate.Match.PairedEntry28
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Both endpoints and each price are checked by the kernel.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

macro "paySlice27 " nm:ident book:ident i:num j:num k:num w:num : command =>
  `(theorem $nm : Projection.Fast.Page.Paid $book $i $j $w := by
       rootLong $book $i $k)

macro "creditSlice27 " nm:ident op:ident q:num r:ident t:ident
    m:num n:num d:num i:num j:num w:num : command =>
  `(theorem $nm : Margin.Ledger $q $d ($op $q $r $t $m $n $d) $i $j $w :=
       Margin.Ledger.check (by decide +kernel) (by decide +kernel))

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 27.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i27u16 : Rated.Plan.subtotal 16 27 Rated.first27 * 2^196 ≤
    186494709783957589532 * (16 * (64^27 * Fixed.two)) := by decide +kernel

theorem i27u32 : Rated.Plan.subtotal 32 27 Rated.first27 * 2^196 ≤
    30487087953434510172 * (32 * (64^27 * Fixed.two)) := by decide +kernel

theorem i27u64 : Rated.Plan.subtotal 64 27 Rated.first27 * 2^196 ≤
    21953541485802855987 * (64 * (64^27 * Fixed.two)) := by decide +kernel

theorem h27u16 : Ridge.wide 27 16 Rated.diag27 * 2^196 ≤
    120210754629098707039 * (16 * (64^27 * Fixed.two)) := by decide +kernel

theorem h27u32 : Ridge.wide 27 32 Rated.diag27 * 2^196 ≤
    1272728728807271538 * (32 * (64^27 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 27.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f27u16 : Ridge.narrow 27 16 Rated.rates27 * 2^196 ≤
    44540300383324607325 * (16 * (64^27 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct27u16
  rw [show Pocket.price 27 16 Rated.shifted27 = 44540300383324607325 by decide +kernel] at E
  exact E

theorem f27u32 : Ridge.narrow 27 32 Rated.rates27 * 2^196 ≤
    4558714214978153123 * (32 * (64^27 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct27u32
  rw [show Pocket.price 27 32 Rated.shifted27 = 4558714214978153123 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 27.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book27u16 := Projection.Reflect.longPage 27 16 Rated.leaf27 Computed.batch27
rootBook book27u16

paySlice27 block27u16b0 book27u16 0 1 1 1
paySlice27 block27u16b1 book27u16 1 2 1 134823
paySlice27 block27u16b2 book27u16 2 3 1 108894
paySlice27 block27u16b3 book27u16 3 4 1 4716
paySlice27 block27u16b4 book27u16 4 5 1 69
paySlice27 block27u16b5 book27u16 5 6 1 1
paySlice27 block27u16b6 book27u16 6 7 1 1
paySlice27 block27u16b7 book27u16 7 9 2 1
paySlice27 block27u16b9 book27u16 9 10 1 5136815571813675620
paySlice27 block27u16b10 book27u16 10 11 1 24592830973305133543
paySlice27 block27u16b11 book27u16 11 12 1 4709567833926929949
paySlice27 block27u16b12 book27u16 12 13 1 1278686463936601814
paySlice27 block27u16b13 book27u16 13 14 1 32108893986877775
paySlice27 block27u16b14 book27u16 14 15 1 460904915093812
paySlice27 block27u16b15 book27u16 15 18 3 3037094564295
paySlice27 block27u16b18 book27u16 18 19 1 29804187777559888445
paySlice27 block27u16b19 book27u16 19 20 1 10413621446304148466
paySlice27 block27u16b20 book27u16 20 21 1 2050406194270497199
paySlice27 block27u16b21 book27u16 21 22 1 50782972467059804
paySlice27 block27u16b22 book27u16 22 23 1 738841268799679
paySlice27 block27u16b23 book27u16 23 27 4 5014474957592
paySlice27 block27u16b27 book27u16 27 28 1 2627629892717373208
paySlice27 block27u16b28 book27u16 28 29 1 227662818561910132
paySlice27 block27u16b29 book27u16 29 30 1 5520824615593823
paySlice27 block27u16b30 book27u16 30 31 1 80067440638245
paySlice27 block27u16b31 book27u16 31 36 5 531694474538
paySlice27 block27u16b36 book27u16 36 37 1 4800441233137932
paySlice27 block27u16b37 book27u16 37 38 1 229532245485253
paySlice27 block27u16b38 book27u16 38 39 1 3227459783182
paySlice27 block27u16b39 book27u16 39 45 6 20921956264
paySlice27 block27u16b45 book27u16 45 46 1 2647147822646
paySlice27 block27u16b46 book27u16 46 47 1 72185175752
paySlice27 block27u16b47 book27u16 47 54 7 456773210
paySlice27 block27u16b54 book27u16 54 63 9 485120406
paySlice27 block27u16b63 book27u16 63 64 1 18098
theorem j27u16 :
    jointPrice 27 16 Rated.leaf27 Computed.batch27 * 2^196 ≤
      80936146002489739189 * (16 * (64^27 * Fixed.two)) := by
  refine Projection.Reflect.settle (U:=16) (.inl rfl) ((((((((((((((((((((((((((((((((((block27u16b0.add block27u16b1).add block27u16b2).add block27u16b3).add block27u16b4).add block27u16b5).add block27u16b6).add block27u16b7).add block27u16b9).add block27u16b10).add block27u16b11).add block27u16b12).add block27u16b13).add block27u16b14).add block27u16b15).add block27u16b18).add block27u16b19).add block27u16b20).add block27u16b21).add block27u16b22).add block27u16b23).add block27u16b27).add block27u16b28).add block27u16b29).add block27u16b30).add block27u16b31).add block27u16b36).add block27u16b37).add block27u16b38).add block27u16b39).add block27u16b45).add block27u16b46).add block27u16b47).add block27u16b54).add block27u16b63) ?_
  decide +kernel

noncomputable def book27u32 := Projection.Reflect.longPage 27 32 Rated.leaf27 Computed.batch27
rootBook book27u32

paySlice27 block27u32b0 book27u32 0 1 1 1
paySlice27 block27u32b1 book27u32 1 2 1 79735
paySlice27 block27u32b2 book27u32 2 3 1 60590
paySlice27 block27u32b3 book27u32 3 4 1 1433
paySlice27 block27u32b4 book27u32 4 5 1 12
paySlice27 block27u32b5 book27u32 5 6 1 1
paySlice27 block27u32b6 book27u32 6 7 1 1
paySlice27 block27u32b7 book27u32 7 9 2 1
paySlice27 block27u32b9 book27u32 9 10 1 715038320668421378
paySlice27 block27u32b10 book27u32 10 11 1 2944466423894612866
paySlice27 block27u32b11 book27u32 11 12 1 304460176212093169
paySlice27 block27u32b12 book27u32 12 13 1 37549131261269263
paySlice27 block27u32b13 book27u32 13 14 1 527143050436892
paySlice27 block27u32b14 book27u32 14 15 1 4602551890541
paySlice27 block27u32b15 book27u32 15 18 3 20741402357
paySlice27 block27u32b18 book27u32 18 19 1 3105000741238663471
paySlice27 block27u32b19 book27u32 19 20 1 602105009137962715
paySlice27 block27u32b20 book27u32 20 21 1 58864964337094719
paySlice27 block27u32b21 book27u32 21 22 1 810131969332610
paySlice27 block27u32b22 book27u32 22 23 1 7049555387431
paySlice27 block27u32b23 book27u32 23 27 4 32801751613
paySlice27 block27u32b27 book27u32 27 28 1 78349401443405017
paySlice27 block27u32b28 book27u32 28 29 1 3637974009338235
paySlice27 block27u32b29 book27u32 29 30 1 47989151362463
paySlice27 block27u32b30 book27u32 30 31 1 413357360303
paySlice27 block27u32b31 book27u32 31 36 5 1864898661
paySlice27 block27u32b36 book27u32 36 37 1 40263986752846
paySlice27 block27u32b37 book27u32 37 38 1 1039250827483
paySlice27 block27u32b38 book27u32 38 39 1 8572409807
paySlice27 block27u32b39 book27u32 39 45 6 37334271
paySlice27 block27u32b45 book27u32 45 46 1 6387497739
paySlice27 block27u32b46 book27u32 46 47 1 100639224
paySlice27 block27u32b47 book27u32 47 54 7 422042
paySlice27 block27u32b54 book27u32 54 63 9 382394
paySlice27 block27u32b63 book27u32 63 64 1 7
theorem j27u32 :
    jointPrice 27 32 Rated.leaf27 Computed.batch27 * 2^196 ≤
      7850910845583091292 * (32 * (64^27 * Fixed.two)) := by
  refine Projection.Reflect.settle (U:=32) (.inr rfl) ((((((((((((((((((((((((((((((((((block27u32b0.add block27u32b1).add block27u32b2).add block27u32b3).add block27u32b4).add block27u32b5).add block27u32b6).add block27u32b7).add block27u32b9).add block27u32b10).add block27u32b11).add block27u32b12).add block27u32b13).add block27u32b14).add block27u32b15).add block27u32b18).add block27u32b19).add block27u32b20).add block27u32b21).add block27u32b22).add block27u32b23).add block27u32b27).add block27u32b28).add block27u32b29).add block27u32b30).add block27u32b31).add block27u32b36).add block27u32b37).add block27u32b38).add block27u32b39).add block27u32b45).add block27u32b46).add block27u32b47).add block27u32b54).add block27u32b63) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 27.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice27 v27a9b5d2c0h4 Margin.task 27 Rated.rates27 Rated.diag27 9 5 2 0 4 20605736576157385039
creditSlice27 v27a9b5d2c4h5 Margin.task 27 Rated.rates27 Rated.diag27 9 5 2 4 5 6767698750259489336
creditSlice27 v27a9b5d2c5h6 Margin.task 27 Rated.rates27 Rated.diag27 9 5 2 5 6 2270785543491243526
creditSlice27 v27a9b5d2c6h10 Margin.task 27 Rated.rates27 Rated.diag27 9 5 2 6 10 3263426226497931263
creditSlice27 v27a9b5d2c10h11 Margin.task 27 Rated.rates27 Rated.diag27 9 5 2 10 11 971595609423040947
creditSlice27 v27a9b5d2c11h12 Margin.task 27 Rated.rates27 Rated.diag27 9 5 2 11 12 303326057201567695
creditSlice27 v27a9b5d3c0h4 Margin.task 27 Rated.rates27 Rated.diag27 9 5 3 0 4 23787524387024235652
creditSlice27 v27a9b5d3c4h5 Margin.task 27 Rated.rates27 Rated.diag27 9 5 3 4 5 7947960393080136813
creditSlice27 v27a9b5d3c5h6 Margin.task 27 Rated.rates27 Rated.diag27 9 5 3 5 6 2648899361340941240
creditSlice27 v27a9b5d3c6h10 Margin.task 27 Rated.rates27 Rated.diag27 9 5 3 6 10 3643729131867907010
creditSlice27 v27a9b5d3c10h11 Margin.task 27 Rated.rates27 Rated.diag27 9 5 3 10 11 1115732553392453049
creditSlice27 v27a9b5d3c11h12 Margin.task 27 Rated.rates27 Rated.diag27 9 5 3 11 12 347368442708897502
theorem v27u16 :
    73673783032445229072 * (16 * (64^27 * Fixed.two)) ≤
      Margin.rebate 27 16 (Board.rate 27 Rated.rates27 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed27
    (((((v27a9b5d2c0h4.add v27a9b5d2c4h5).add v27a9b5d2c5h6).add v27a9b5d2c6h10).add v27a9b5d2c10h11).add v27a9b5d2c11h12)
    (((((v27a9b5d3c0h4.add v27a9b5d3c4h5).add v27a9b5d3c5h6).add v27a9b5d3c6h10).add v27a9b5d3c10h11).add v27a9b5d3c11h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root different-residue credit at load 27.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice27 u27a9b5d2c0h4 Distant.task 27 Rated.rates27 Rated.diag27 9 5 2 0 4 3388891203002310214
creditSlice27 u27a9b5d2c4h5 Distant.task 27 Rated.rates27 Rated.diag27 9 5 2 4 5 917546837826463323
creditSlice27 u27a9b5d2c5h6 Distant.task 27 Rated.rates27 Rated.diag27 9 5 2 5 6 187932831269235792
creditSlice27 u27a9b5d2c6h10 Distant.task 27 Rated.rates27 Rated.diag27 9 5 2 6 10 244643590074538736
creditSlice27 u27a9b5d2c10h11 Distant.task 27 Rated.rates27 Rated.diag27 9 5 2 10 11 13850119035947880
creditSlice27 u27a9b5d2c11h12 Distant.task 27 Rated.rates27 Rated.diag27 9 5 2 11 12 59285254274664
creditSlice27 u27a9b5d3c0h4 Distant.task 27 Rated.rates27 Rated.diag27 9 5 3 0 4 3810761627720123876
creditSlice27 u27a9b5d3c4h5 Distant.task 27 Rated.rates27 Rated.diag27 9 5 3 4 5 1363896111935071805
creditSlice27 u27a9b5d3c5h6 Distant.task 27 Rated.rates27 Rated.diag27 9 5 3 5 6 467840171292716794
creditSlice27 u27a9b5d3c6h10 Distant.task 27 Rated.rates27 Rated.diag27 9 5 3 6 10 592886919180754782
creditSlice27 u27a9b5d3c10h11 Distant.task 27 Rated.rates27 Rated.diag27 9 5 3 10 11 194198295787843672
creditSlice27 u27a9b5d3c11h12 Distant.task 27 Rated.rates27 Rated.diag27 9 5 3 11 12 62164399101130762
theorem u27u16 :
    11244671391480412300 * (16 * (64^27 * Fixed.two)) ≤
      Distant.rebate 27 16 (Board.rate 27 Rated.rates27 16 true) * 2^196 := by
  have M := Distant.finish (L:=9) (K:=5) Rated.confirmed27
    (((((u27a9b5d2c0h4.add u27a9b5d2c4h5).add u27a9b5d2c5h6).add u27a9b5d2c6h10).add u27a9b5d2c10h11).add u27a9b5d2c11h12)
    (((((u27a9b5d3c0h4.add u27a9b5d3c4h5).add u27a9b5d3c5h6).add u27a9b5d3c6h10).add u27a9b5d3c10h11).add u27a9b5d3c11h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 27.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q27u16 : products 16 27 ≤ (539932583014767028986 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_both (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid276 Rated.verified27 Computed.valid27 Rated.checked27
    Rated.confirmed27 Rated.signed27 i27u16 (y27u16 Computed.batch27)
    h27u16 f27u16 j27u16 v27u16 u27u16 (by decide +kernel)

theorem q27u32 : products 32 27 ≤ (61341399573947676070 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid276 Rated.verified27 Computed.valid27 Rated.checked27
    Rated.confirmed27 Rated.signed27 i27u32 (y27u32 Computed.batch27)
    h27u32 f27u32 j27u32 (by decide +kernel)

theorem q27u64 : products 64 27 ≤ (53018451561554243510 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid276 Rated.verified27 Computed.valid27 Rated.checked27
    Rated.confirmed27 Rated.signed27 i27u64 (y27u64 Computed.batch27)
    h27u32 f27u32 j27u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i28u16 : Rated.Plan.subtotal 16 28 Rated.first28 * 2^196 ≤
    342229190119502520961 * (16 * (64^28 * Fixed.two)) := by decide +kernel

theorem i28u32 : Rated.Plan.subtotal 32 28 Rated.first28 * 2^196 ≤
    55700790088523123567 * (32 * (64^28 * Fixed.two)) := by decide +kernel

theorem i28u64 : Rated.Plan.subtotal 64 28 Rated.first28 * 2^196 ≤
    38948610465133792245 * (64 * (64^28 * Fixed.two)) := by decide +kernel

theorem h28u16 : Ridge.wide 28 16 Rated.diag28 * 2^196 ≤
    266947023769160230172 * (16 * (64^28 * Fixed.two)) := by decide +kernel

theorem h28u32 : Ridge.wide 28 32 Rated.diag28 * 2^196 ≤
    2593613016296928930 * (32 * (64^28 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f28u16 : Ridge.narrow 28 16 Rated.rates28 * 2^196 ≤
    88085397515127931971 * (16 * (64^28 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct28u16
  rw [show Pocket.price 28 16 Rated.shifted28 = 88085397515127931971 by decide +kernel] at E
  exact E

theorem f28u32 : Ridge.narrow 28 32 Rated.rates28 * 2^196 ≤
    8953809457138310954 * (32 * (64^28 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct28u32
  rw [show Pocket.price 28 32 Rated.shifted28 = 8953809457138310954 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book28u16 := Projection.Reflect.longPage 28 16 Rated.leaf28 Computed.batch28
rootBook book28u16

paySlice27 block28u16b0 book28u16 0 1 1 1
paySlice27 block28u16b1 book28u16 1 2 1 607220
paySlice27 block28u16b2 book28u16 2 3 1 506937
paySlice27 block28u16b3 book28u16 3 4 1 24300
paySlice27 block28u16b4 book28u16 4 5 1 403
paySlice27 block28u16b5 book28u16 5 6 1 4
paySlice27 block28u16b6 book28u16 6 7 1 1
paySlice27 block28u16b7 book28u16 7 9 2 1
paySlice27 block28u16b9 book28u16 9 10 1 10213014465131399969
paySlice27 block28u16b10 book28u16 10 11 1 47951196566921986935
paySlice27 block28u16b11 book28u16 11 12 1 9494477414355710854
paySlice27 block28u16b12 book28u16 12 13 1 2504590042803294700
paySlice27 block28u16b13 book28u16 13 14 1 65006333381308572
paySlice27 block28u16b14 book28u16 14 15 1 961155668408695
paySlice27 block28u16b15 book28u16 15 18 3 6480759678784
paySlice27 block28u16b18 book28u16 18 19 1 57208192830703239417
paySlice27 block28u16b19 book28u16 19 20 1 20634348323534866965
paySlice27 block28u16b20 book28u16 20 21 1 3968626851307745169
paySlice27 block28u16b21 book28u16 21 22 1 101775018506351620
paySlice27 block28u16b22 book28u16 22 23 1 1526020542420659
paySlice27 block28u16b23 book28u16 23 27 4 10577131289401
paySlice27 block28u16b27 book28u16 27 28 1 5059033471043710210
paySlice27 block28u16b28 book28u16 28 29 1 454758310712390560
paySlice27 block28u16b29 book28u16 29 30 1 11449350879739427
paySlice27 block28u16b30 book28u16 30 31 1 171219256833202
paySlice27 block28u16b31 book28u16 31 36 5 1163138227101
paySlice27 block28u16b36 book28u16 36 37 1 9978448683217954
paySlice27 block28u16b37 book28u16 37 38 1 495992580240171
paySlice27 block28u16b38 book28u16 38 39 1 7210686765071
paySlice27 block28u16b39 book28u16 39 45 6 47918945912
paySlice27 block28u16b45 book28u16 45 46 1 5965251106973
paySlice27 block28u16b46 book28u16 46 47 1 168696917716
paySlice27 block28u16b47 book28u16 47 54 7 1097002387
paySlice27 block28u16b54 book28u16 54 55 1 1164855695
paySlice27 block28u16b55 book28u16 55 64 9 14919340
theorem j28u16 :
    jointPrice 28 16 Rated.leaf28 Computed.batch28 * 2^196 ≤
      157679633431873712327 * (16 * (64^28 * Fixed.two)) := by
  refine Projection.Reflect.settle (U:=16) (.inl rfl) ((((((((((((((((((((((((((((((((((block28u16b0.add block28u16b1).add block28u16b2).add block28u16b3).add block28u16b4).add block28u16b5).add block28u16b6).add block28u16b7).add block28u16b9).add block28u16b10).add block28u16b11).add block28u16b12).add block28u16b13).add block28u16b14).add block28u16b15).add block28u16b18).add block28u16b19).add block28u16b20).add block28u16b21).add block28u16b22).add block28u16b23).add block28u16b27).add block28u16b28).add block28u16b29).add block28u16b30).add block28u16b31).add block28u16b36).add block28u16b37).add block28u16b38).add block28u16b39).add block28u16b45).add block28u16b46).add block28u16b47).add block28u16b54).add block28u16b55) ?_
  decide +kernel

noncomputable def book28u32 := Projection.Reflect.longPage 28 32 Rated.leaf28 Computed.batch28
rootBook book28u32

paySlice27 block28u32b0 book28u32 0 1 1 1
paySlice27 block28u32b1 book28u32 1 2 1 351825
paySlice27 block28u32b2 book28u32 2 3 1 279040
paySlice27 block28u32b3 book28u32 3 4 1 7326
paySlice27 block28u32b4 book28u32 4 5 1 65
paySlice27 block28u32b5 book28u32 5 6 1 1
paySlice27 block28u32b6 book28u32 6 7 1 1
paySlice27 block28u32b7 book28u32 7 9 2 1
paySlice27 block28u32b9 book28u32 9 10 1 1405107375102605669
paySlice27 block28u32b10 book28u32 10 11 1 5709249200828464060
paySlice27 block28u32b11 book28u32 11 12 1 611653656184242433
paySlice27 block28u32b12 book28u32 12 13 1 73854570686727745
paySlice27 block28u32b13 book28u32 13 14 1 1078870226838251
paySlice27 block28u32b14 book28u32 14 15 1 9785741822742
paySlice27 block28u32b15 book28u32 15 18 3 45512167858
paySlice27 block28u32b18 book28u32 18 19 1 5952910667220468197
paySlice27 block28u32b19 book28u32 19 20 1 1193338726861464933
paySlice27 block28u32b20 book28u32 20 21 1 114442410725227604
paySlice27 block28u32b21 book28u32 21 22 1 1641170185286857
paySlice27 block28u32b22 book28u32 22 23 1 14859226349076
paySlice27 block28u32b23 book28u32 23 27 4 71250054261
paySlice27 block28u32b27 book28u32 27 28 1 151166556743349669
paySlice27 block28u32b28 book28u32 28 29 1 7303728021411740
paySlice27 block28u32b29 book28u32 29 30 1 100708787039881
paySlice27 block28u32b30 book28u32 30 31 1 903645806113
paySlice27 block28u32b31 book28u32 31 36 5 4210355929
paySlice27 block28u32b36 book28u32 36 37 1 84385653792592
paySlice27 block28u32b37 book28u32 37 38 1 2280430828333
paySlice27 block28u32b38 book28u32 38 39 1 19651991693
paySlice27 block28u32b39 book28u32 39 45 6 88619496
paySlice27 block28u32b45 book28u32 45 46 1 14720086867
paySlice27 block28u32b46 book28u32 46 47 1 243121021
paySlice27 block28u32b47 book28u32 47 54 7 1058913
paySlice27 block28u32b54 book28u32 54 55 1 964202
paySlice27 block28u32b55 book28u32 55 64 9 8143
theorem j28u32 :
    jointPrice 28 32 Rated.leaf28 Computed.batch28 * 2^196 ≤
      15221960011950792539 * (32 * (64^28 * Fixed.two)) := by
  refine Projection.Reflect.settle (U:=32) (.inr rfl) ((((((((((((((((((((((((((((((((((block28u32b0.add block28u32b1).add block28u32b2).add block28u32b3).add block28u32b4).add block28u32b5).add block28u32b6).add block28u32b7).add block28u32b9).add block28u32b10).add block28u32b11).add block28u32b12).add block28u32b13).add block28u32b14).add block28u32b15).add block28u32b18).add block28u32b19).add block28u32b20).add block28u32b21).add block28u32b22).add block28u32b23).add block28u32b27).add block28u32b28).add block28u32b29).add block28u32b30).add block28u32b31).add block28u32b36).add block28u32b37).add block28u32b38).add block28u32b39).add block28u32b45).add block28u32b46).add block28u32b47).add block28u32b54).add block28u32b55) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice27 v28a9b5d2c0h4 Margin.task 28 Rated.rates28 Rated.diag28 9 5 2 0 4 43898519304841867153
creditSlice27 v28a9b5d2c4h5 Margin.task 28 Rated.rates28 Rated.diag28 9 5 2 4 5 15643738038021801080
creditSlice27 v28a9b5d2c5h6 Margin.task 28 Rated.rates28 Rated.diag28 9 5 2 5 6 5591875720286266473
creditSlice27 v28a9b5d2c6h10 Margin.task 28 Rated.rates28 Rated.diag28 9 5 2 6 10 7363239843150898966
creditSlice27 v28a9b5d2c10h11 Margin.task 28 Rated.rates28 Rated.diag28 9 5 2 10 11 2394114095925765833
creditSlice27 v28a9b5d2c11h12 Margin.task 28 Rated.rates28 Rated.diag28 9 5 2 11 12 799820860780381512
creditSlice27 v28a9b5d3c0h4 Margin.task 28 Rated.rates28 Rated.diag28 9 5 3 0 4 51133330787770511088
creditSlice27 v28a9b5d3c4h5 Margin.task 28 Rated.rates28 Rated.diag28 9 5 3 4 5 18515027775094474179
creditSlice27 v28a9b5d3c5h6 Margin.task 28 Rated.rates28 Rated.diag28 9 5 3 5 6 6574085199537166540
creditSlice27 v28a9b5d3c6h10 Margin.task 28 Rated.rates28 Rated.diag28 9 5 3 6 10 8301944532771399305
creditSlice27 v28a9b5d3c10h11 Margin.task 28 Rated.rates28 Rated.diag28 9 5 3 10 11 2771748964310427251
creditSlice27 v28a9b5d3c11h12 Margin.task 28 Rated.rates28 Rated.diag28 9 5 3 11 12 923434792755592241
theorem v28u16 :
    163910879915246551621 * (16 * (64^28 * Fixed.two)) ≤
      Margin.rebate 28 16 (Board.rate 28 Rated.rates28 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed28
    (((((v28a9b5d2c0h4.add v28a9b5d2c4h5).add v28a9b5d2c5h6).add v28a9b5d2c6h10).add v28a9b5d2c10h11).add v28a9b5d2c11h12)
    (((((v28a9b5d3c0h4.add v28a9b5d3c4h5).add v28a9b5d3c5h6).add v28a9b5d3c6h10).add v28a9b5d3c10h11).add v28a9b5d3c11h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root different-residue credit at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice27 u28a9b5d2c0h4 Distant.task 28 Rated.rates28 Rated.diag28 9 5 2 0 4 7770013205942089108
creditSlice27 u28a9b5d2c4h5 Distant.task 28 Rated.rates28 Rated.diag28 9 5 2 4 5 2250437573642951482
creditSlice27 u28a9b5d2c5h6 Distant.task 28 Rated.rates28 Rated.diag28 9 5 2 5 6 475230043466551704
creditSlice27 u28a9b5d2c6h10 Distant.task 28 Rated.rates28 Rated.diag28 9 5 2 6 10 538730743367865512
creditSlice27 u28a9b5d2c10h11 Distant.task 28 Rated.rates28 Rated.diag28 9 5 2 10 11 29012551376795340
creditSlice27 u28a9b5d2c11h12 Distant.task 28 Rated.rates28 Rated.diag28 9 5 2 11 12 137607665652814
creditSlice27 u28a9b5d3c0h4 Distant.task 28 Rated.rates28 Rated.diag28 9 5 3 0 4 8791010763937222502
creditSlice27 u28a9b5d3c4h5 Distant.task 28 Rated.rates28 Rated.diag28 9 5 3 4 5 3411412610852165606
creditSlice27 u28a9b5d3c5h6 Distant.task 28 Rated.rates28 Rated.diag28 9 5 3 5 6 1246967145507446322
creditSlice27 u28a9b5d3c6h10 Distant.task 28 Rated.rates28 Rated.diag28 9 5 3 6 10 1450053486406739097
creditSlice27 u28a9b5d3c10h11 Distant.task 28 Rated.rates28 Rated.diag28 9 5 3 10 11 518109741847930717
creditSlice27 u28a9b5d3c11h12 Distant.task 28 Rated.rates28 Rated.diag28 9 5 3 11 12 177517569453405085
theorem u28u16 :
    26658633043466815289 * (16 * (64^28 * Fixed.two)) ≤
      Distant.rebate 28 16 (Board.rate 28 Rated.rates28 16 true) * 2^196 := by
  have M := Distant.finish (L:=9) (K:=5) Rated.confirmed28
    (((((u28a9b5d2c0h4.add u28a9b5d2c4h5).add u28a9b5d2c5h6).add u28a9b5d2c6h10).add u28a9b5d2c10h11).add u28a9b5d2c11h12)
    (((((u28a9b5d3c0h4.add u28a9b5d3c4h5).add u28a9b5d3c5h6).add u28a9b5d3c6h10).add u28a9b5d3c10h11).add u28a9b5d3c11h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q28u16 : products 16 28 ≤ (1015700808991084710392 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_both (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid286 Rated.verified28 Computed.valid28 Rated.checked28
    Rated.confirmed28 Rated.signed28 i28u16 (y28u16 Computed.batch28)
    h28u16 f28u16 j28u16 v28u16 u28u16 (by decide +kernel)

theorem q28u32 : products 32 28 ≤ (113800916800303781204 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid286 Rated.verified28 Computed.valid28 Rated.checked28
    Rated.confirmed28 Rated.signed28 i28u32 (y28u32 Computed.batch28)
    h28u32 f28u32 j28u32 (by decide +kernel)

theorem q28u64 : products 64 28 ≤ (99265209833118478394 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid286 Rated.verified28 Computed.valid28 Rated.checked28
    Rated.confirmed28 Rated.signed28 i28u64 (y28u64 Computed.batch28)
    h28u32 f28u32 j28u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
