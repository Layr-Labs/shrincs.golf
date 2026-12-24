import ShrincsGolfCandidate.Match.PairedClassRates
import ShrincsGolfCandidate.Match.PairedClassHigh
import ShrincsGolfCandidate.Match.PairedQuoted23
import ShrincsGolfCandidate.Match.PairedShift23
import ShrincsGolfCandidate.Match.PairedShared23
import ShrincsGolfCandidate.Match.PairedEntry23
import ShrincsGolfCandidate.Match.PairedMargin
import ShrincsGolfCandidate.Match.PairedMarginRules
import ShrincsGolfCandidate.Match.PairedDistant
import ShrincsGolfCandidate.Match.PairedEntry24
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Both endpoints and each price are checked by the kernel.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

macro "paySlice23 " nm:ident book:ident i:num j:num k:num w:num : command =>
  `(theorem $nm : Projection.Fast.Page.Paid $book $i $j $w := by
       rootPaid $book $i $k)

macro "creditSlice23 " nm:ident op:ident q:num r:ident t:ident
    m:num n:num d:num i:num j:num w:num : command =>
  `(theorem $nm : Margin.Ledger $q $d ($op $q $r $t $m $n $d) $i $j $w :=
       Margin.Ledger.check (by decide +kernel) (by decide +kernel))

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i23u16 : Rated.Plan.subtotal 16 23 Rated.first23 * 2^196 ≤
    14521160496452343509 * (16 * (64^23 * Fixed.two)) := by decide +kernel

theorem i23u32 : Rated.Plan.subtotal 32 23 Rated.first23 * 2^196 ≤
    2426577224839146233 * (32 * (64^23 * Fixed.two)) := by decide +kernel

theorem i23u64 : Rated.Plan.subtotal 64 23 Rated.first23 * 2^196 ≤
    1961668760678446034 * (64 * (64^23 * Fixed.two)) := by decide +kernel

theorem h23u16 : Ridge.wide 23 16 Rated.diag23 * 2^196 ≤
    3934631599338431210 * (16 * (64^23 * Fixed.two)) := by decide +kernel

theorem h23u32 : Ridge.wide 23 32 Rated.diag23 * 2^196 ≤
    68268223226613655 * (32 * (64^23 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f23u16 : Ridge.narrow 23 16 Rated.rates23 * 2^196 ≤
    2493100517910955052 * (16 * (64^23 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct23u16
  rw [show Pocket.price 23 16 Rated.shifted23 = 2493100517910955052 by decide +kernel] at E
  exact E

theorem f23u32 : Ridge.narrow 23 32 Rated.rates23 * 2^196 ≤
    264840522634246533 * (32 * (64^23 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct23u32
  rw [show Pocket.price 23 32 Rated.shifted23 = 264840522634246533 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book23u16 := Projection.Reflect.page 23 16 Rated.leaf23 Computed.batch23
rootBook book23u16

paySlice23 block23u16b0 book23u16 0 1 1 1
paySlice23 block23u16b1 book23u16 1 2 1 127
paySlice23 block23u16b2 book23u16 2 3 1 80
paySlice23 block23u16b3 book23u16 3 4 1 2
paySlice23 block23u16b4 book23u16 4 5 1 1
paySlice23 block23u16b5 book23u16 5 6 1 1
paySlice23 block23u16b6 book23u16 6 7 1 1
paySlice23 block23u16b7 book23u16 7 9 2 1
paySlice23 block23u16b9 book23u16 9 10 1 304907317206325076
paySlice23 block23u16b10 book23u16 10 11 1 1528313305029662553
paySlice23 block23u16b11 book23u16 11 12 1 243082597960049122
paySlice23 block23u16b12 book23u16 12 13 1 70606227012709100
paySlice23 block23u16b13 book23u16 13 14 1 1515517481182527
paySlice23 block23u16b14 book23u16 14 15 1 18833695977808
paySlice23 block23u16b15 book23u16 15 18 3 110628295573
paySlice23 block23u16b18 book23u16 18 19 1 1924625066267857373
paySlice23 block23u16b19 book23u16 19 20 1 569177475054950489
paySlice23 block23u16b20 book23u16 20 21 1 119478073375572186
paySlice23 block23u16b21 book23u16 21 22 1 2506389653093209
paySlice23 block23u16b22 book23u16 22 23 1 31426649849577
paySlice23 block23u16b23 book23u16 23 27 4 192024941959
paySlice23 block23u16b27 book23u16 27 28 1 157168097364945035
paySlice23 block23u16b28 book23u16 28 29 1 11463376305013875
paySlice23 block23u16b29 book23u16 29 30 1 231931400131716
paySlice23 block23u16b30 book23u16 30 36 6 2906296795075
paySlice23 block23u16b36 book23u16 36 37 1 200136516641961
paySlice23 block23u16b37 book23u16 37 39 2 8021904902543
paySlice23 block23u16b39 book23u16 39 46 7 74982523963
paySlice23 block23u16b46 book23u16 46 55 9 1706240940
paySlice23 block23u16b55 book23u16 55 64 9 97073
theorem j23u16 :
    jointPrice 23 16 Rated.leaf23 Computed.batch23 * 2^196 ≤
      4933337078517758948 * (16 * (64^23 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) (((((((((((((((((((((((((((((block23u16b0.add block23u16b1).add block23u16b2).add block23u16b3).add block23u16b4).add block23u16b5).add block23u16b6).add block23u16b7).add block23u16b9).add block23u16b10).add block23u16b11).add block23u16b12).add block23u16b13).add block23u16b14).add block23u16b15).add block23u16b18).add block23u16b19).add block23u16b20).add block23u16b21).add block23u16b22).add block23u16b23).add block23u16b27).add block23u16b28).add block23u16b29).add block23u16b30).add block23u16b36).add block23u16b37).add block23u16b39).add block23u16b46).add block23u16b55) ?_
  decide +kernel

noncomputable def book23u32 := Projection.Reflect.page 23 32 Rated.leaf23 Computed.batch23
rootBook book23u32

paySlice23 block23u32b0 book23u32 0 1 1 1
paySlice23 block23u32b1 book23u32 1 2 1 84
paySlice23 block23u32b2 book23u32 2 3 1 47
paySlice23 block23u32b3 book23u32 3 4 1 1
paySlice23 block23u32b4 book23u32 4 5 1 1
paySlice23 block23u32b5 book23u32 5 6 1 1
paySlice23 block23u32b6 book23u32 6 7 1 1
paySlice23 block23u32b7 book23u32 7 9 2 1
paySlice23 block23u32b9 book23u32 9 10 1 44691378816137954
paySlice23 block23u32b10 book23u32 10 11 1 188172132859109371
paySlice23 block23u32b11 book23u32 11 12 1 16096555229128191
paySlice23 block23u32b12 book23u32 12 13 1 2071749647648104
paySlice23 block23u32b13 book23u32 13 14 1 24243513731119
paySlice23 block23u32b14 book23u32 14 15 1 177041821762
paySlice23 block23u32b15 book23u32 15 18 3 684852715
paySlice23 block23u32b18 book23u32 18 19 1 202497720375453747
paySlice23 block23u32b19 book23u32 19 20 1 33051434960907711
paySlice23 block23u32b20 book23u32 20 21 1 3404721074334504
paySlice23 block23u32b21 book23u32 21 22 1 38778039714819
paySlice23 block23u32b22 book23u32 22 23 1 279634746014
paySlice23 block23u32b23 book23u32 23 27 4 1124343627
paySlice23 block23u32b27 book23u32 27 28 1 4688286693271754
paySlice23 block23u32b28 book23u32 28 29 1 181494966429967
paySlice23 block23u32b29 book23u32 29 30 1 1949217444922
paySlice23 block23u32b30 book23u32 30 36 6 13868397215
paySlice23 block23u32b36 book23u32 36 37 1 1647276089376
paySlice23 block23u32b37 book23u32 37 39 2 34530463954
paySlice23 block23u32b39 book23u32 39 46 7 168182442
paySlice23 block23u32b46 book23u32 46 55 9 2110322
paySlice23 block23u32b55 book23u32 55 64 9 41
theorem j23u32 :
    jointPrice 23 32 Rated.leaf23 Computed.batch23 * 2^196 ≤
      494922599724319769 * (32 * (64^23 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) (((((((((((((((((((((((((((((block23u32b0.add block23u32b1).add block23u32b2).add block23u32b3).add block23u32b4).add block23u32b5).add block23u32b6).add block23u32b7).add block23u32b9).add block23u32b10).add block23u32b11).add block23u32b12).add block23u32b13).add block23u32b14).add block23u32b15).add block23u32b18).add block23u32b19).add block23u32b20).add block23u32b21).add block23u32b22).add block23u32b23).add block23u32b27).add block23u32b28).add block23u32b29).add block23u32b30).add block23u32b36).add block23u32b37).add block23u32b39).add block23u32b46).add block23u32b55) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice23 v23a9b5d2c0h4 Margin.task 23 Rated.rates23 Rated.diag23 9 5 2 0 4 727914108238456704
creditSlice23 v23a9b5d2c4h5 Margin.task 23 Rated.rates23 Rated.diag23 9 5 2 4 5 160458199009281586
creditSlice23 v23a9b5d2c5h6 Margin.task 23 Rated.rates23 Rated.diag23 9 5 2 5 6 39693313982504616
creditSlice23 v23a9b5d2c6h10 Margin.task 23 Rated.rates23 Rated.diag23 9 5 2 6 10 88060939958671587
creditSlice23 v23a9b5d2c10h11 Margin.task 23 Rated.rates23 Rated.diag23 9 5 2 10 11 16938926290483483
creditSlice23 v23a9b5d2c11h12 Margin.task 23 Rated.rates23 Rated.diag23 9 5 2 11 12 3797213608802009
creditSlice23 v23a9b5d3c0h4 Margin.task 23 Rated.rates23 Rated.diag23 9 5 3 0 4 806158214103803210
creditSlice23 v23a9b5d3c4h5 Margin.task 23 Rated.rates23 Rated.diag23 9 5 3 4 5 181924964013319992
creditSlice23 v23a9b5d3c5h6 Margin.task 23 Rated.rates23 Rated.diag23 9 5 3 5 6 44690747083494558
creditSlice23 v23a9b5d3c6h10 Margin.task 23 Rated.rates23 Rated.diag23 9 5 3 6 10 93932034808029241
creditSlice23 v23a9b5d3c10h11 Margin.task 23 Rated.rates23 Rated.diag23 9 5 3 10 11 18744675018265471
creditSlice23 v23a9b5d3c11h12 Margin.task 23 Rated.rates23 Rated.diag23 9 5 3 11 12 4190456909785970
theorem v23u16 :
    2186503793024898427 * (16 * (64^23 * Fixed.two)) ≤
      Margin.rebate 23 16 (Board.rate 23 Rated.rates23 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed23
    (((((v23a9b5d2c0h4.add v23a9b5d2c4h5).add v23a9b5d2c5h6).add v23a9b5d2c6h10).add v23a9b5d2c10h11).add v23a9b5d2c11h12)
    (((((v23a9b5d3c0h4.add v23a9b5d3c4h5).add v23a9b5d3c5h6).add v23a9b5d3c6h10).add v23a9b5d3c10h11).add v23a9b5d3c11h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root different-residue credit at load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice23 u23a9b5d2c0h4 Distant.task 23 Rated.rates23 Rated.diag23 9 5 2 0 4 80939585068929942
creditSlice23 u23a9b5d2c4h5 Distant.task 23 Rated.rates23 Rated.diag23 9 5 2 4 5 9135295836281568
creditSlice23 u23a9b5d2c5h6 Distant.task 23 Rated.rates23 Rated.diag23 9 5 2 5 6 230035651119770
creditSlice23 u23a9b5d2c6h10 Distant.task 23 Rated.rates23 Rated.diag23 9 5 2 6 10 478202316559576
creditSlice23 u23a9b5d2c10h11 Distant.task 23 Rated.rates23 Rated.diag23 9 5 2 10 11 0
creditSlice23 u23a9b5d2c11h12 Distant.task 23 Rated.rates23 Rated.diag23 9 5 2 11 12 0
creditSlice23 u23a9b5d3c0h4 Distant.task 23 Rated.rates23 Rated.diag23 9 5 3 0 4 99634778912888763
creditSlice23 u23a9b5d3c4h5 Distant.task 23 Rated.rates23 Rated.diag23 9 5 3 4 5 23891089084397997
creditSlice23 u23a9b5d3c5h6 Distant.task 23 Rated.rates23 Rated.diag23 9 5 3 5 6 6018160409181312
creditSlice23 u23a9b5d3c6h10 Distant.task 23 Rated.rates23 Rated.diag23 9 5 3 6 10 11804042086617213
creditSlice23 u23a9b5d3c10h11 Distant.task 23 Rated.rates23 Rated.diag23 9 5 3 10 11 2497367245139845
creditSlice23 u23a9b5d3c11h12 Distant.task 23 Rated.rates23 Rated.diag23 9 5 3 11 12 571651743504607
theorem u23u16 :
    235200208354620593 * (16 * (64^23 * Fixed.two)) ≤
      Distant.rebate 23 16 (Board.rate 23 Rated.rates23 16 true) * 2^196 := by
  have M := Distant.finish (L:=9) (K:=5) Rated.confirmed23
    (((((u23a9b5d2c0h4.add u23a9b5d2c4h5).add u23a9b5d2c5h6).add u23a9b5d2c6h10).add u23a9b5d2c10h11).add u23a9b5d2c11h12)
    (((((u23a9b5d3c0h4.add u23a9b5d3c4h5).add u23a9b5d3c5h6).add u23a9b5d3c6h10).add u23a9b5d3c10h11).add u23a9b5d3c11h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q23u16 : products 16 23 ≤ (38516126097087918227 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_both (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid236 Rated.verified23 Computed.valid23 Rated.checked23
    Rated.confirmed23 Rated.signed23 i23u16 (y23u16 Computed.batch23)
    h23u16 f23u16 j23u16 v23u16 u23u16 (by decide +kernel)

theorem q23u32 : products 32 23 ≤ (4607410606728806319 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid236 Rated.verified23 Computed.valid23 Rated.checked23
    Rated.confirmed23 Rated.signed23 i23u32 (y23u32 Computed.batch23)
    h23u32 f23u32 j23u32 (by decide +kernel)

theorem q23u64 : products 64 23 ≤ (3905400115447345056 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid236 Rated.verified23 Computed.valid23 Rated.checked23
    Rated.confirmed23 Rated.signed23 i23u64 (y23u64 Computed.batch23)
    h23u32 f23u32 j23u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 24.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i24u16 : Rated.Plan.subtotal 16 24 Rated.first24 * 2^196 ≤
    28178737628849005854 * (16 * (64^24 * Fixed.two)) := by decide +kernel

theorem i24u32 : Rated.Plan.subtotal 32 24 Rated.first24 * 2^196 ≤
    4679454052207575744 * (32 * (64^24 * Fixed.two)) := by decide +kernel

theorem i24u64 : Rated.Plan.subtotal 64 24 Rated.first24 * 2^196 ≤
    3666815791214356640 * (64 * (64^24 * Fixed.two)) := by decide +kernel

theorem h24u16 : Ridge.wide 24 16 Rated.diag24 * 2^196 ≤
    9554599478835986760 * (16 * (64^24 * Fixed.two)) := by decide +kernel

theorem h24u32 : Ridge.wide 24 32 Rated.diag24 * 2^196 ≤
    143684862712958560 * (32 * (64^24 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 24.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f24u16 : Ridge.narrow 24 16 Rated.rates24 * 2^196 ≤
    5262035979096224231 * (16 * (64^24 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct24u16
  rw [show Pocket.price 24 16 Rated.shifted24 = 5262035979096224231 by decide +kernel] at E
  exact E

theorem f24u32 : Ridge.narrow 24 32 Rated.rates24 * 2^196 ≤
    553386588631419540 * (32 * (64^24 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct24u32
  rw [show Pocket.price 24 32 Rated.shifted24 = 553386588631419540 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 24.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book24u16 := Projection.Reflect.page 24 16 Rated.leaf24 Computed.batch24
rootBook book24u16

paySlice23 block24u16b0 book24u16 0 1 1 1
paySlice23 block24u16b1 book24u16 1 2 1 860
paySlice23 block24u16b2 book24u16 2 3 1 591
paySlice23 block24u16b3 book24u16 3 4 1 17
paySlice23 block24u16b4 book24u16 4 5 1 1
paySlice23 block24u16b5 book24u16 5 6 1 1
paySlice23 block24u16b6 book24u16 6 7 1 1
paySlice23 block24u16b7 book24u16 7 9 2 1
paySlice23 block24u16b9 book24u16 9 10 1 626212145178897844
paySlice23 block24u16b10 book24u16 10 11 1 3118569084418073943
paySlice23 block24u16b11 book24u16 11 12 1 523419311338589452
paySlice23 block24u16b12 book24u16 12 13 1 150772541895688219
paySlice23 block24u16b13 book24u16 13 14 1 3379962441768045
paySlice23 block24u16b14 book24u16 14 15 1 43740670000011
paySlice23 block24u16b15 book24u16 15 18 3 265512000899
paySlice23 block24u16b18 book24u16 18 19 1 3904250066504185196
paySlice23 block24u16b19 book24u16 19 20 1 1210766364670487904
paySlice23 block24u16b20 book24u16 20 21 1 251468339597707482
paySlice23 block24u16b21 book24u16 21 22 1 5524163756844678
paySlice23 block24u16b22 book24u16 22 23 1 72245030991497
paySlice23 block24u16b23 book24u16 23 27 4 454881523016
paySlice23 block24u16b27 book24u16 27 28 1 328367872760146020
paySlice23 block24u16b28 book24u16 28 29 1 25110099900908514
paySlice23 block24u16b29 book24u16 29 30 1 534442781049981
paySlice23 block24u16b30 book24u16 30 31 1 6951449673621
paySlice23 block24u16b31 book24u16 31 36 5 42539498379
paySlice23 block24u16b36 book24u16 36 37 1 461909716019791
paySlice23 block24u16b37 book24u16 37 38 1 19288828310640
paySlice23 block24u16b38 book24u16 38 45 7 242152805163
paySlice23 block24u16b45 book24u16 45 47 2 196532647349
paySlice23 block24u16b47 book24u16 47 63 16 52939560
paySlice23 block24u16b63 book24u16 63 64 1 791
theorem j24u16 :
    jointPrice 24 16 Rated.leaf24 Computed.batch24 * 2^196 ≤
      10148979732610759469 * (16 * (64^24 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) (((((((((((((((((((((((((((((((block24u16b0.add block24u16b1).add block24u16b2).add block24u16b3).add block24u16b4).add block24u16b5).add block24u16b6).add block24u16b7).add block24u16b9).add block24u16b10).add block24u16b11).add block24u16b12).add block24u16b13).add block24u16b14).add block24u16b15).add block24u16b18).add block24u16b19).add block24u16b20).add block24u16b21).add block24u16b22).add block24u16b23).add block24u16b27).add block24u16b28).add block24u16b29).add block24u16b30).add block24u16b31).add block24u16b36).add block24u16b37).add block24u16b38).add block24u16b45).add block24u16b47).add block24u16b63) ?_
  decide +kernel

noncomputable def book24u32 := Projection.Reflect.page 24 32 Rated.leaf24 Computed.batch24
rootBook book24u32

paySlice23 block24u32b0 book24u32 0 1 1 1
paySlice23 block24u32b1 book24u32 1 2 1 552
paySlice23 block24u32b2 book24u32 2 3 1 342
paySlice23 block24u32b3 book24u32 3 4 1 6
paySlice23 block24u32b4 book24u32 4 5 1 1
paySlice23 block24u32b5 book24u32 5 6 1 1
paySlice23 block24u32b6 book24u32 6 7 1 1
paySlice23 block24u32b7 book24u32 7 9 2 1
paySlice23 block24u32b9 book24u32 9 10 1 90520411800495789
paySlice23 block24u32b10 book24u32 10 11 1 380881943038694322
paySlice23 block24u32b11 book24u32 11 12 1 34396395007097845
paySlice23 block24u32b12 book24u32 12 13 1 4413519462768266
paySlice23 block24u32b13 book24u32 13 14 1 54264389432207
paySlice23 block24u32b14 book24u32 14 15 1 416228981304
paySlice23 block24u32b15 book24u32 15 18 3 1680597026
paySlice23 block24u32b18 book24u32 18 19 1 409383093151862298
paySlice23 block24u32b19 book24u32 19 20 1 70173667666150267
paySlice23 block24u32b20 book24u32 20 21 1 7167971263452483
paySlice23 block24u32b21 book24u32 21 22 1 85957027966384
paySlice23 block24u32b22 book24u32 22 23 1 652922243342
paySlice23 block24u32b23 book24u32 23 27 4 2735298710
paySlice23 block24u32b27 book24u32 27 28 1 9781303909214253
paySlice23 block24u32b28 book24u32 28 29 1 397834523671926
paySlice23 block24u32b29 book24u32 29 30 1 4520018450403
paySlice23 block24u32b30 book24u32 30 31 1 33820552440
paySlice23 block24u32b31 book24u32 31 36 5 136227338
paySlice23 block24u32b36 book24u32 36 37 1 3811865403257
paySlice23 block24u32b37 book24u32 37 38 1 84204409748
paySlice23 block24u32b38 book24u32 38 45 7 599077149
paySlice23 block24u32b45 book24u32 45 47 2 443741907
paySlice23 block24u32b47 book24u32 47 63 16 39990
paySlice23 block24u32b63 book24u32 63 64 1 1
theorem j24u32 :
    jointPrice 24 32 Rated.leaf24 Computed.batch24 * 2^196 ≤
      1007265885895829561 * (32 * (64^24 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) (((((((((((((((((((((((((((((((block24u32b0.add block24u32b1).add block24u32b2).add block24u32b3).add block24u32b4).add block24u32b5).add block24u32b6).add block24u32b7).add block24u32b9).add block24u32b10).add block24u32b11).add block24u32b12).add block24u32b13).add block24u32b14).add block24u32b15).add block24u32b18).add block24u32b19).add block24u32b20).add block24u32b21).add block24u32b22).add block24u32b23).add block24u32b27).add block24u32b28).add block24u32b29).add block24u32b30).add block24u32b31).add block24u32b36).add block24u32b37).add block24u32b38).add block24u32b45).add block24u32b47).add block24u32b63) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 24.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice23 v24a9b5d2c0h4 Margin.task 24 Rated.rates24 Rated.diag24 9 5 2 0 4 1772160388481212490
creditSlice23 v24a9b5d2c4h5 Margin.task 24 Rated.rates24 Rated.diag24 9 5 2 4 5 437309984434335324
creditSlice23 v24a9b5d2c5h6 Margin.task 24 Rated.rates24 Rated.diag24 9 5 2 5 6 117850726771579146
creditSlice23 v24a9b5d2c6h10 Margin.task 24 Rated.rates24 Rated.diag24 9 5 2 6 10 230945500721174022
creditSlice23 v24a9b5d2c10h11 Margin.task 24 Rated.rates24 Rated.diag24 9 5 2 10 11 50325835203893260
creditSlice23 v24a9b5d2c11h12 Margin.task 24 Rated.rates24 Rated.diag24 9 5 2 11 12 12392863334358594
creditSlice23 v24a9b5d3c0h4 Margin.task 24 Rated.rates24 Rated.diag24 9 5 3 0 4 1985034865811447246
creditSlice23 v24a9b5d3c4h5 Margin.task 24 Rated.rates24 Rated.diag24 9 5 3 4 5 500535390142339697
creditSlice23 v24a9b5d3c5h6 Margin.task 24 Rated.rates24 Rated.diag24 9 5 3 5 6 133960686044250127
creditSlice23 v24a9b5d3c6h10 Margin.task 24 Rated.rates24 Rated.diag24 9 5 3 6 10 249460911176796753
creditSlice23 v24a9b5d3c10h11 Margin.task 24 Rated.rates24 Rated.diag24 9 5 3 10 11 56249663375726675
creditSlice23 v24a9b5d3c11h12 Margin.task 24 Rated.rates24 Rated.diag24 9 5 3 11 12 13813565451695779
theorem v24u16 :
    5560040380948809113 * (16 * (64^24 * Fixed.two)) ≤
      Margin.rebate 24 16 (Board.rate 24 Rated.rates24 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed24
    (((((v24a9b5d2c0h4.add v24a9b5d2c4h5).add v24a9b5d2c5h6).add v24a9b5d2c6h10).add v24a9b5d2c10h11).add v24a9b5d2c11h12)
    (((((v24a9b5d3c0h4.add v24a9b5d3c4h5).add v24a9b5d3c5h6).add v24a9b5d3c6h10).add v24a9b5d3c10h11).add v24a9b5d3c11h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root different-residue credit at load 24.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice23 u24a9b5d2c0h4 Distant.task 24 Rated.rates24 Rated.diag24 9 5 2 0 4 237092257999426462
creditSlice23 u24a9b5d2c4h5 Distant.task 24 Rated.rates24 Rated.diag24 9 5 2 4 5 49845571858727053
creditSlice23 u24a9b5d2c5h6 Distant.task 24 Rated.rates24 Rated.diag24 9 5 2 5 6 8835920278457206
creditSlice23 u24a9b5d2c6h10 Distant.task 24 Rated.rates24 Rated.diag24 9 5 2 6 10 18080416503059022
creditSlice23 u24a9b5d2c10h11 Distant.task 24 Rated.rates24 Rated.diag24 9 5 2 10 11 1087110520239819
creditSlice23 u24a9b5d2c11h12 Distant.task 24 Rated.rates24 Rated.diag24 9 5 2 11 12 5666747982570
creditSlice23 u24a9b5d3c0h4 Distant.task 24 Rated.rates24 Rated.diag24 9 5 3 0 4 259243788263472210
creditSlice23 u24a9b5d3c4h5 Distant.task 24 Rated.rates24 Rated.diag24 9 5 3 4 5 69880607184314561
creditSlice23 u24a9b5d3c5h6 Distant.task 24 Rated.rates24 Rated.diag24 9 5 3 5 6 19228383173111888
creditSlice23 u24a9b5d3c6h10 Distant.task 24 Rated.rates24 Rated.diag24 9 5 3 6 10 33068622892299339
creditSlice23 u24a9b5d3c10h11 Distant.task 24 Rated.rates24 Rated.diag24 9 5 3 10 11 7960233556557672
creditSlice23 u24a9b5d3c11h12 Distant.task 24 Rated.rates24 Rated.diag24 9 5 3 11 12 2007720513983022
theorem u24u16 :
    706336299491630824 * (16 * (64^24 * Fixed.two)) ≤
      Distant.rebate 24 16 (Board.rate 24 Rated.rates24 16 true) * 2^196 := by
  have M := Distant.finish (L:=9) (K:=5) Rated.confirmed24
    (((((u24a9b5d2c0h4.add u24a9b5d2c4h5).add u24a9b5d2c5h6).add u24a9b5d2c6h10).add u24a9b5d2c10h11).add u24a9b5d2c11h12)
    (((((u24a9b5d3c0h4.add u24a9b5d3c4h5).add u24a9b5d3c5h6).add u24a9b5d3c6h10).add u24a9b5d3c10h11).add u24a9b5d3c11h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 24.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q24u16 : products 16 24 ≤ (76063246986432644249 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_both (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid246 Rated.verified24 Computed.valid24 Rated.checked24
    Rated.confirmed24 Rated.signed24 i24u16 (y24u16 Computed.batch24)
    h24u16 f24u16 j24u16 v24u16 u24u16 (by decide +kernel)

theorem q24u32 : products 32 24 ≤ (8996341576446811008 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid246 Rated.verified24 Computed.valid24 Rated.checked24
    Rated.confirmed24 Rated.signed24 i24u32 (y24u32 Computed.batch24)
    h24u32 f24u32 j24u32 (by decide +kernel)

theorem q24u64 : products 64 24 ≤ (7632633433153106500 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid246 Rated.verified24 Computed.valid24 Rated.checked24
    Rated.confirmed24 Rated.signed24 i24u64 (y24u64 Computed.batch24)
    h24u32 f24u32 j24u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
