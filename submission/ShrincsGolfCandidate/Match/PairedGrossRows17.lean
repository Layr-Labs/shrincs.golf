import ShrincsGolfCandidate.Match.PairedClassRates
import ShrincsGolfCandidate.Match.PairedClassHigh
import ShrincsGolfCandidate.Match.PairedQuoted16
import ShrincsGolfCandidate.Match.PairedShift16
import ShrincsGolfCandidate.Match.PairedEntry16
import ShrincsGolfCandidate.Match.PairedMargin
import ShrincsGolfCandidate.Match.PairedMarginRules
import ShrincsGolfCandidate.Match.PairedDistant
import ShrincsGolfCandidate.Match.PairedEntry18
import ShrincsGolfCandidate.Match.PairedEntry19
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Both endpoints and each price are checked by the kernel.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

macro "paySlice17 " nm:ident book:ident i:num j:num k:num w:num : command =>
  `(theorem $nm : Projection.Fast.Page.Paid $book $i $j $w := by
       rootPaid $book $i $k)

macro "creditSlice17 " nm:ident op:ident q:num r:ident t:ident
    m:num n:num d:num i:num j:num w:num : command =>
  `(theorem $nm : Margin.Ledger $q $d ($op $q $r $t $m $n $d) $i $j $w :=
       Margin.Ledger.check (by decide +kernel) (by decide +kernel))

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 16.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i16u16 : Rated.Plan.subtotal 16 16 Rated.first16 * 2^196 ≤
    89128683336293639 * (16 * (64^16 * Fixed.two)) := by decide +kernel

theorem i16u32 : Rated.Plan.subtotal 32 16 Rated.first16 * 2^196 ≤
    15876224319803854 * (32 * (64^16 * Fixed.two)) := by decide +kernel

theorem i16u64 : Rated.Plan.subtotal 64 16 Rated.first16 * 2^196 ≤
    15115019381766515 * (64 * (64^16 * Fixed.two)) := by decide +kernel

theorem h16u16 : Ridge.wide 16 16 Rated.diag16 * 2^196 ≤
    4057724299372697 * (16 * (64^16 * Fixed.two)) := by decide +kernel

theorem h16u32 : Ridge.wide 16 32 Rated.diag16 * 2^196 ≤
    270109112377393 * (32 * (64^16 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 16.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f16u16 : Ridge.narrow 16 16 Rated.rates16 * 2^196 ≤
    7317592099571657 * (16 * (64^16 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct16u16
  rw [show Pocket.price 16 16 Rated.shifted16 = 7317592099571657 by decide +kernel] at E
  exact E

theorem f16u32 : Ridge.narrow 16 32 Rated.rates16 * 2^196 ≤
    878582166847874 * (32 * (64^16 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct16u32
  rw [show Pocket.price 16 32 Rated.shifted16 = 878582166847874 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 16.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book16u16 := Projection.Reflect.page 16 16 Rated.leaf16 Computed.batch16
rootBook book16u16

paySlice17 block16u16b0 book16u16 0 1 1 1
paySlice17 block16u16b1 book16u16 1 2 1 1
paySlice17 block16u16b2 book16u16 2 3 1 1
paySlice17 block16u16b3 book16u16 3 5 2 1
paySlice17 block16u16b5 book16u16 5 9 4 1
paySlice17 block16u16b9 book16u16 9 10 1 1309904378855054
paySlice17 block16u16b10 book16u16 10 12 2 6955346447019622
paySlice17 block16u16b12 book16u16 12 15 3 149155787928016
paySlice17 block16u16b15 book16u16 15 20 5 9232859178563608
paySlice17 block16u16b20 book16u16 20 27 7 284133085282977
paySlice17 block16u16b27 book16u16 27 36 9 414925208951583
paySlice17 block16u16b36 book16u16 36 64 28 194378383552
theorem j16u16 :
    jointPrice 16 16 Rated.leaf16 Computed.batch16 * 2^196 ≤
      18346518464984418 * (16 * (64^16 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) (((((((((((block16u16b0.add block16u16b1).add block16u16b2).add block16u16b3).add block16u16b5).add block16u16b9).add block16u16b10).add block16u16b12).add block16u16b15).add block16u16b20).add block16u16b27).add block16u16b36) ?_
  decide +kernel

noncomputable def book16u32 := Projection.Reflect.page 16 32 Rated.leaf16 Computed.batch16
rootBook book16u32

paySlice17 block16u32b0 book16u32 0 1 1 1
paySlice17 block16u32b1 book16u32 1 2 1 1
paySlice17 block16u32b2 book16u32 2 3 1 1
paySlice17 block16u32b3 book16u32 3 5 2 1
paySlice17 block16u32b5 book16u32 5 9 4 1
paySlice17 block16u32b9 book16u32 9 10 1 219441963685922
paySlice17 block16u32b10 book16u32 10 12 2 898263788720714
paySlice17 block16u32b12 book16u32 12 15 3 4706592812713
paySlice17 block16u32b15 book16u32 15 20 5 947894381018176
paySlice17 block16u32b20 book16u32 20 27 7 8288826642526
paySlice17 block16u32b27 book16u32 27 36 9 12533862016573
paySlice17 block16u32b36 book16u32 36 64 28 1611498754
theorem j16u32 :
    jointPrice 16 32 Rated.leaf16 Computed.batch16 * 2^196 ≤
      2091131026395384 * (32 * (64^16 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) (((((((((((block16u32b0.add block16u32b1).add block16u32b2).add block16u32b3).add block16u32b5).add block16u32b9).add block16u32b10).add block16u32b12).add block16u32b15).add block16u32b20).add block16u32b27).add block16u32b36) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 16.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice17 v16a9b5d2c0h6 Margin.task 16 Rated.rates16 Rated.diag16 9 5 2 0 6 338159477703878
creditSlice17 v16a9b5d2c6h12 Margin.task 16 Rated.rates16 Rated.diag16 9 5 2 6 12 18568948712882
creditSlice17 v16a9b5d3c0h6 Margin.task 16 Rated.rates16 Rated.diag16 9 5 3 0 6 335759250374775
creditSlice17 v16a9b5d3c6h12 Margin.task 16 Rated.rates16 Rated.diag16 9 5 3 6 12 17427399064931
theorem v16u16 :
    709915075856466 * (16 * (64^16 * Fixed.two)) ≤
      Margin.rebate 16 16 (Board.rate 16 Rated.rates16 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed16
    (v16a9b5d2c0h6.add v16a9b5d2c6h12)
    (v16a9b5d3c0h6.add v16a9b5d3c6h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root different-residue credit at load 16.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice17 u16a9b5d2c0h6 Distant.task 16 Rated.rates16 Rated.diag16 9 5 2 0 6 15394204592043
creditSlice17 u16a9b5d2c6h12 Distant.task 16 Rated.rates16 Rated.diag16 9 5 2 6 12 0
creditSlice17 u16a9b5d3c0h6 Distant.task 16 Rated.rates16 Rated.diag16 9 5 3 0 6 28171566680104
creditSlice17 u16a9b5d3c6h12 Distant.task 16 Rated.rates16 Rated.diag16 9 5 3 6 12 1486586224277
theorem u16u16 :
    45052357496424 * (16 * (64^16 * Fixed.two)) ≤
      Distant.rebate 16 16 (Board.rate 16 Rated.rates16 16 true) * 2^196 := by
  have M := Distant.finish (L:=9) (K:=5) Rated.confirmed16
    (u16a9b5d2c0h6.add u16a9b5d2c6h12)
    (u16a9b5d3c0h6.add u16a9b5d3c6h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 16.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q16u16 : products 16 16 ≤ (198019575627413067 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_both (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid166 Rated.verified16 Computed.valid16 Rated.checked16
    Rated.confirmed16 Rated.signed16 i16u16 (y16u16 Computed.batch16)
    h16u16 f16u16 j16u16 v16u16 u16u16 (by decide +kernel)

theorem q16u32 : products 32 16 ≤ (26839071642912375 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid166 Rated.verified16 Computed.valid16 Rated.checked16
    Rated.confirmed16 Rated.signed16 i16u32 (y16u32 Computed.batch16)
    h16u32 f16u32 j16u32 (by decide +kernel)

theorem q16u64 : products 64 16 ≤ (23227268007609231 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid166 Rated.verified16 Computed.valid16 Rated.checked16
    Rated.confirmed16 Rated.signed16 i16u64 (y16u64 Computed.batch16)
    h16u32 f16u32 j16u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 17.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i17u16 : Rated.Plan.subtotal 16 17 Rated.first17 * 2^196 ≤
    196624771293343619 * (16 * (64^17 * Fixed.two)) := by decide +kernel

theorem i17u32 : Rated.Plan.subtotal 32 17 Rated.first17 * 2^196 ≤
    34608591905176909 * (32 * (64^17 * Fixed.two)) := by decide +kernel

theorem i17u64 : Rated.Plan.subtotal 64 17 Rated.first17 * 2^196 ≤
    32329477592600789 * (64 * (64^17 * Fixed.two)) := by decide +kernel

theorem h17u16 : Ridge.wide 17 16 Rated.diag17 * 2^196 ≤
    11337020692690790 * (16 * (64^17 * Fixed.two)) := by decide +kernel

theorem h17u32 : Ridge.wide 17 32 Rated.diag17 * 2^196 ≤
    624796644461761 * (32 * (64^17 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 17.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f17u16 : Ridge.narrow 17 16 Rated.rates17 * 2^196 ≤
    18233225440435315 * (16 * (64^17 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct17u16
  rw [show Pocket.price 17 16 Rated.shifted17 = 18233225440435315 by decide +kernel] at E
  exact E

theorem f17u32 : Ridge.narrow 17 32 Rated.rates17 * 2^196 ≤
    2138841500897522 * (32 * (64^17 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct17u32
  rw [show Pocket.price 17 32 Rated.shifted17 = 2138841500897522 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 17.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book17u16 := Projection.Reflect.page 17 16 Rated.leaf17 Computed.batch17
rootBook book17u16

paySlice17 block17u16b0 book17u16 0 1 1 1
paySlice17 block17u16b1 book17u16 1 2 1 1
paySlice17 block17u16b2 book17u16 2 3 1 1
paySlice17 block17u16b3 book17u16 3 4 1 1
paySlice17 block17u16b4 book17u16 4 6 2 1
paySlice17 block17u16b6 book17u16 6 9 3 1
paySlice17 block17u16b9 book17u16 9 10 1 3034677863277307
paySlice17 block17u16b10 book17u16 10 11 1 14854906672580908
paySlice17 block17u16b11 book17u16 11 13 2 1980394225238256
paySlice17 block17u16b13 book17u16 13 18 5 6076125693126
paySlice17 block17u16b18 book17u16 18 20 2 22177907293315360
paySlice17 block17u16b20 book17u16 20 23 3 756604691009344
paySlice17 block17u16b23 book17u16 23 29 6 1093101419916165
paySlice17 block17u16b29 book17u16 29 38 9 1312742000223
paySlice17 block17u16b38 book17u16 38 64 26 204245316
theorem j17u16 :
    jointPrice 17 16 Rated.leaf17 Computed.batch17 * 2^196 ≤
      43904981237276012 * (16 * (64^17 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) ((((((((((((((block17u16b0.add block17u16b1).add block17u16b2).add block17u16b3).add block17u16b4).add block17u16b6).add block17u16b9).add block17u16b10).add block17u16b11).add block17u16b13).add block17u16b18).add block17u16b20).add block17u16b23).add block17u16b29).add block17u16b38) ?_
  decide +kernel

noncomputable def book17u32 := Projection.Reflect.page 17 32 Rated.leaf17 Computed.batch17
rootBook book17u32

paySlice17 block17u32b0 book17u32 0 1 1 1
paySlice17 block17u32b1 book17u32 1 2 1 1
paySlice17 block17u32b2 book17u32 2 3 1 1
paySlice17 block17u32b3 book17u32 3 4 1 1
paySlice17 block17u32b4 book17u32 4 6 2 1
paySlice17 block17u32b6 book17u32 6 9 3 1
paySlice17 block17u32b9 book17u32 9 10 1 496192258607686
paySlice17 block17u32b10 book17u32 10 11 1 1967044866540881
paySlice17 block17u32b11 book17u32 11 13 2 125024704583590
paySlice17 block17u32b13 book17u32 13 18 5 99864705243
paySlice17 block17u32b18 book17u32 18 20 2 2241027431334263
paySlice17 block17u32b20 book17u32 20 23 3 21887245774955
paySlice17 block17u32b23 book17u32 23 29 6 32726641699870
paySlice17 block17u32b29 book17u32 29 38 9 10868112770
paySlice17 block17u32b38 book17u32 38 64 26 447068
theorem j17u32 :
    jointPrice 17 32 Rated.leaf17 Computed.batch17 * 2^196 ≤
      4884013881806333 * (32 * (64^17 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) ((((((((((((((block17u32b0.add block17u32b1).add block17u32b2).add block17u32b3).add block17u32b4).add block17u32b6).add block17u32b9).add block17u32b10).add block17u32b11).add block17u32b13).add block17u32b18).add block17u32b20).add block17u32b23).add block17u32b29).add block17u32b38) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 17.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice17 v17a9b5d2c0h6 Margin.task 17 Rated.rates17 Rated.diag17 9 5 2 0 6 1296295422318913
creditSlice17 v17a9b5d2c6h12 Margin.task 17 Rated.rates17 Rated.diag17 9 5 2 6 12 82660195855870
creditSlice17 v17a9b5d3c0h6 Margin.task 17 Rated.rates17 Rated.diag17 9 5 3 0 6 1315824232574107
creditSlice17 v17a9b5d3c6h12 Margin.task 17 Rated.rates17 Rated.diag17 9 5 3 6 12 79735586642702
theorem v17u16 :
    2774515437391592 * (16 * (64^17 * Fixed.two)) ≤
      Margin.rebate 17 16 (Board.rate 17 Rated.rates17 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed17
    (v17a9b5d2c0h6.add v17a9b5d2c6h12)
    (v17a9b5d3c0h6.add v17a9b5d3c6h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root different-residue credit at load 17.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice17 u17a9b5d2c0h6 Distant.task 17 Rated.rates17 Rated.diag17 9 5 2 0 6 57852457834279
creditSlice17 u17a9b5d2c6h12 Distant.task 17 Rated.rates17 Rated.diag17 9 5 2 6 12 0
creditSlice17 u17a9b5d3c0h6 Distant.task 17 Rated.rates17 Rated.diag17 9 5 3 0 6 116965957114434
creditSlice17 u17a9b5d3c6h12 Distant.task 17 Rated.rates17 Rated.diag17 9 5 3 6 12 7216335502009
theorem u17u16 :
    182034750450722 * (16 * (64^17 * Fixed.two)) ≤
      Distant.rebate 17 16 (Board.rate 17 Rated.rates17 16 true) * 2^196 := by
  have M := Distant.finish (L:=9) (K:=5) Rated.confirmed17
    (u17a9b5d2c0h6.add u17a9b5d2c6h12)
    (u17a9b5d3c0h6.add u17a9b5d3c6h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 17.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q17u16 : products 16 17 ≤ (450151997550022724 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_both (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid176 Rated.verified17 Computed.valid17 Rated.checked17
    Rated.confirmed17 Rated.signed17 i17u16 (y17u16 Computed.batch17)
    h17u16 f17u16 j17u16 v17u16 u17u16 (by decide +kernel)

theorem q17u32 : products 32 17 ≤ (59649486143404296 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid176 Rated.verified17 Computed.valid17 Rated.checked17
    Rated.confirmed17 Rated.signed17 i17u32 (y17u32 Computed.batch17)
    h17u32 f17u32 j17u32 (by decide +kernel)

theorem q17u64 : products 64 17 ≤ (51296936668145474 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid176 Rated.verified17 Computed.valid17 Rated.checked17
    Rated.confirmed17 Rated.signed17 i17u64 (y17u64 Computed.batch17)
    h17u32 f17u32 j17u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 18.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i18u16 : Rated.Plan.subtotal 16 18 Rated.first18 * 2^196 ≤
    422763284311082674 * (16 * (64^18 * Fixed.two)) := by decide +kernel

theorem i18u32 : Rated.Plan.subtotal 32 18 Rated.first18 * 2^196 ≤
    73612276437105277 * (32 * (64^18 * Fixed.two)) := by decide +kernel

theorem i18u64 : Rated.Plan.subtotal 64 18 Rated.first18 * 2^196 ≤
    67416841718877041 * (64 * (64^18 * Fixed.two)) := by decide +kernel

theorem h18u16 : Ridge.wide 18 16 Rated.diag18 * 2^196 ≤
    31558363152160795 * (16 * (64^18 * Fixed.two)) := by decide +kernel

theorem h18u32 : Ridge.wide 18 32 Rated.diag18 * 2^196 ≤
    1417223743069932 * (32 * (64^18 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 18.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f18u16 : Ridge.narrow 18 16 Rated.rates18 * 2^196 ≤
    44088129550943042 * (16 * (64^18 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct18u16
  rw [show Pocket.price 18 16 Rated.shifted18 = 44088129550943042 by decide +kernel] at E
  exact E

theorem f18u32 : Ridge.narrow 18 32 Rated.rates18 * 2^196 ≤
    5062180822502842 * (32 * (64^18 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct18u32
  rw [show Pocket.price 18 32 Rated.shifted18 = 5062180822502842 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 18.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book18u16 := Projection.Reflect.page 18 16 Rated.leaf18 Computed.batch18
rootBook book18u16

paySlice17 block18u16b0 book18u16 0 1 1 1
paySlice17 block18u16b1 book18u16 1 2 1 1
paySlice17 block18u16b2 book18u16 2 3 1 1
paySlice17 block18u16b3 book18u16 3 4 1 1
paySlice17 block18u16b4 book18u16 4 5 1 1
paySlice17 block18u16b5 book18u16 5 7 2 1
paySlice17 block18u16b7 book18u16 7 9 2 1
paySlice17 block18u16b9 book18u16 9 10 1 6854697370100906
paySlice17 block18u16b10 book18u16 10 11 1 33907065718119750
paySlice17 block18u16b11 book18u16 11 12 1 3888654442649227
paySlice17 block18u16b12 book18u16 12 14 2 1049003151883909
paySlice17 block18u16b14 book18u16 14 18 4 159624692678
paySlice17 block18u16b18 book18u16 18 19 1 42367227878163120
paySlice17 block18u16b19 book18u16 19 21 2 11230049732968614
paySlice17 block18u16b21 book18u16 21 27 6 29855226990754
paySlice17 block18u16b27 book18u16 27 30 3 2760222828575432
paySlice17 block18u16b30 book18u16 30 38 8 1839687391268
paySlice17 block18u16b38 book18u16 38 64 26 738472861
theorem j18u16 :
    jointPrice 18 16 Rated.leaf18 Computed.batch18 * 2^196 ≤
      102088776400008527 * (16 * (64^18 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) (((((((((((((((((block18u16b0.add block18u16b1).add block18u16b2).add block18u16b3).add block18u16b4).add block18u16b5).add block18u16b7).add block18u16b9).add block18u16b10).add block18u16b11).add block18u16b12).add block18u16b14).add block18u16b18).add block18u16b19).add block18u16b21).add block18u16b27).add block18u16b30).add block18u16b38) ?_
  decide +kernel

noncomputable def book18u32 := Projection.Reflect.page 18 32 Rated.leaf18 Computed.batch18
rootBook book18u32

paySlice17 block18u32b0 book18u32 0 1 1 1
paySlice17 block18u32b1 book18u32 1 2 1 1
paySlice17 block18u32b2 book18u32 2 3 1 1
paySlice17 block18u32b3 book18u32 3 4 1 1
paySlice17 block18u32b4 book18u32 4 5 1 1
paySlice17 block18u32b5 book18u32 5 7 2 1
paySlice17 block18u32b7 book18u32 7 9 2 1
paySlice17 block18u32b9 book18u32 9 10 1 1096169351189190
paySlice17 block18u32b10 book18u32 10 11 1 4420029672634159
paySlice17 block18u32b11 book18u32 11 12 1 272573050194796
paySlice17 block18u32b12 book18u32 12 14 2 31908178089380
paySlice17 block18u32b14 book18u32 14 18 4 1465685642
paySlice17 block18u32b18 book18u32 18 19 1 4596847218092455
paySlice17 block18u32b19 book18u32 19 21 2 607611171073194
paySlice17 block18u32b21 book18u32 21 27 6 456737999628
paySlice17 block18u32b27 book18u32 27 30 3 81909571917953
paySlice17 block18u32b30 book18u32 30 38 8 14974649988
paySlice17 block18u32b38 book18u32 38 64 26 1626001
theorem j18u32 :
    jointPrice 18 32 Rated.leaf18 Computed.batch18 * 2^196 ≤
      11107521393152394 * (32 * (64^18 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) (((((((((((((((((block18u32b0.add block18u32b1).add block18u32b2).add block18u32b3).add block18u32b4).add block18u32b5).add block18u32b7).add block18u32b9).add block18u32b10).add block18u32b11).add block18u32b12).add block18u32b14).add block18u32b18).add block18u32b19).add block18u32b21).add block18u32b27).add block18u32b30).add block18u32b38) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 18.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice17 v18a9b5d2c0h6 Margin.task 18 Rated.rates18 Rated.diag18 9 5 2 0 6 4549440676953234
creditSlice17 v18a9b5d2c6h12 Margin.task 18 Rated.rates18 Rated.diag18 9 5 2 6 12 330480807881983
creditSlice17 v18a9b5d3c0h6 Margin.task 18 Rated.rates18 Rated.diag18 9 5 3 0 6 4708164386364037
creditSlice17 v18a9b5d3c6h12 Margin.task 18 Rated.rates18 Rated.diag18 9 5 3 6 12 326329844172826
theorem v18u16 :
    9914415715372080 * (16 * (64^18 * Fixed.two)) ≤
      Margin.rebate 18 16 (Board.rate 18 Rated.rates18 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed18
    (v18a9b5d2c0h6.add v18a9b5d2c6h12)
    (v18a9b5d3c0h6.add v18a9b5d3c6h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root different-residue credit at load 18.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice17 u18a9b5d2c0h6 Distant.task 18 Rated.rates18 Rated.diag18 9 5 2 0 6 208917268366489
creditSlice17 u18a9b5d2c6h12 Distant.task 18 Rated.rates18 Rated.diag18 9 5 2 6 12 1458164064
creditSlice17 u18a9b5d3c0h6 Distant.task 18 Rated.rates18 Rated.diag18 9 5 3 0 6 445817151690673
creditSlice17 u18a9b5d3c6h12 Distant.task 18 Rated.rates18 Rated.diag18 9 5 3 6 12 31516847313555
theorem u18u16 :
    686252725534781 * (16 * (64^18 * Fixed.two)) ≤
      Distant.rebate 18 16 (Board.rate 18 Rated.rates18 16 true) * 2^196 := by
  have M := Distant.finish (L:=9) (K:=5) Rated.confirmed18
    (u18a9b5d2c0h6.add u18a9b5d2c6h12)
    (u18a9b5d3c0h6.add u18a9b5d3c6h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 18.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q18u16 : products 16 18 ≤ (996188842596437670 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_both (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid186 Rated.verified18 Computed.valid18 Rated.checked18
    Rated.confirmed18 Rated.signed18 i18u16 (y18u16 Computed.batch18)
    h18u16 f18u16 j18u16 v18u16 u18u16 (by decide +kernel)

theorem q18u32 : products 32 18 ≤ (129271286735106122 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid186 Rated.verified18 Computed.valid18 Rated.checked18
    Rated.confirmed18 Rated.signed18 i18u32 (y18u32 Computed.batch18)
    h18u32 f18u32 j18u32 (by decide +kernel)

theorem q18u64 : products 64 18 ≤ (110625643559864968 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid186 Rated.verified18 Computed.valid18 Rated.checked18
    Rated.confirmed18 Rated.signed18 i18u64 (y18u64 Computed.batch18)
    h18u32 f18u32 j18u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 19.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i19u16 : Rated.Plan.subtotal 16 19 Rated.first19 * 2^196 ≤
    891247873499803788 * (16 * (64^19 * Fixed.two)) := by decide +kernel

theorem i19u32 : Rated.Plan.subtotal 32 19 Rated.first19 * 2^196 ≤
    153669951802898689 * (32 * (64^19 * Fixed.two)) := by decide +kernel

theorem i19u64 : Rated.Plan.subtotal 64 19 Rated.first19 * 2^196 ≤
    137523133768977146 * (64 * (64^19 * Fixed.two)) := by decide +kernel

theorem h19u16 : Ridge.wide 19 16 Rated.diag19 * 2^196 ≤
    87034323332907422 * (16 * (64^19 * Fixed.two)) := by decide +kernel

theorem h19u32 : Ridge.wide 19 32 Rated.diag19 * 2^196 ≤
    3159301696729053 * (32 * (64^19 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 19.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f19u16 : Ridge.narrow 19 16 Rated.rates19 * 2^196 ≤
    103660309459199899 * (16 * (64^19 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct19u16
  rw [show Pocket.price 19 16 Rated.shifted19 = 103660309459199899 by decide +kernel] at E
  exact E

theorem f19u32 : Ridge.narrow 19 32 Rated.rates19 * 2^196 ≤
    11668628549440321 * (32 * (64^19 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct19u32
  rw [show Pocket.price 19 32 Rated.shifted19 = 11668628549440321 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 19.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book19u16 := Projection.Reflect.page 19 16 Rated.leaf19 Computed.batch19
rootBook book19u16

paySlice17 block19u16b0 book19u16 0 1 1 1
paySlice17 block19u16b1 book19u16 1 2 1 1
paySlice17 block19u16b2 book19u16 2 3 1 1
paySlice17 block19u16b3 book19u16 3 4 1 1
paySlice17 block19u16b4 book19u16 4 5 1 1
paySlice17 block19u16b5 book19u16 5 6 1 1
paySlice17 block19u16b6 book19u16 6 9 3 1
paySlice17 block19u16b9 book19u16 9 10 1 15145247282615484
paySlice17 block19u16b10 book19u16 10 11 1 75517471561469280
paySlice17 block19u16b11 book19u16 11 12 1 9302016571525747
paySlice17 block19u16b12 book19u16 12 13 1 2569108794177788
paySlice17 block19u16b13 book19u16 13 15 2 45030452982791
paySlice17 block19u16b15 book19u16 15 18 3 2224511481
paySlice17 block19u16b18 book19u16 18 19 1 94954555105558802
paySlice17 block19u16b19 book19u16 19 20 1 22345311517133627
paySlice17 block19u16b20 book19u16 20 22 2 4715979075523496
paySlice17 block19u16b22 book19u16 22 27 5 786532253110
paySlice17 block19u16b27 book19u16 27 29 2 6694520965555320
paySlice17 block19u16b29 book19u16 29 36 7 5830158985923
paySlice17 block19u16b36 book19u16 36 45 9 5121671932346
paySlice17 block19u16b45 book19u16 45 64 19 1070641465
theorem j19u16 :
    jointPrice 19 16 Rated.leaf19 Computed.batch19 * 2^196 ≤
      231300982984866668 * (16 * (64^19 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) ((((((((((((((((((((block19u16b0.add block19u16b1).add block19u16b2).add block19u16b3).add block19u16b4).add block19u16b5).add block19u16b6).add block19u16b9).add block19u16b10).add block19u16b11).add block19u16b12).add block19u16b13).add block19u16b15).add block19u16b18).add block19u16b19).add block19u16b20).add block19u16b22).add block19u16b27).add block19u16b29).add block19u16b36).add block19u16b45) ?_
  decide +kernel

noncomputable def book19u32 := Projection.Reflect.page 19 32 Rated.leaf19 Computed.batch19
rootBook book19u32

paySlice17 block19u32b0 book19u32 0 1 1 1
paySlice17 block19u32b1 book19u32 1 2 1 1
paySlice17 block19u32b2 book19u32 2 3 1 1
paySlice17 block19u32b3 book19u32 3 4 1 1
paySlice17 block19u32b4 book19u32 4 5 1 1
paySlice17 block19u32b5 book19u32 5 6 1 1
paySlice17 block19u32b6 book19u32 6 9 3 1
paySlice17 block19u32b9 book19u32 9 10 1 2373138745872217
paySlice17 block19u32b10 book19u32 10 11 1 9706590145711221
paySlice17 block19u32b11 book19u32 11 12 1 642946236844557
paySlice17 block19u32b12 book19u32 12 13 1 77680259940340
paySlice17 block19u32b13 book19u32 13 15 2 723780554342
paySlice17 block19u32b15 book19u32 15 18 3 12877637
paySlice17 block19u32b18 book19u32 18 19 1 10216633493747445
paySlice17 block19u32b19 book19u32 19 20 1 1315993729354621
paySlice17 block19u32b20 book19u32 20 22 2 134683425912012
paySlice17 block19u32b22 book19u32 22 27 5 6665702348
paySlice17 block19u32b27 book19u32 27 29 2 197303615485250
paySlice17 block19u32b29 book19u32 29 36 7 48280102426
paySlice17 block19u32b36 book19u32 36 45 9 41666733408
paySlice17 block19u32b45 book19u32 45 64 19 2298183
theorem j19u32 :
    jointPrice 19 32 Rated.leaf19 Computed.batch19 * 2^196 ≤
      24665790061136015 * (32 * (64^19 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) ((((((((((((((((((((block19u32b0.add block19u32b1).add block19u32b2).add block19u32b3).add block19u32b4).add block19u32b5).add block19u32b6).add block19u32b9).add block19u32b10).add block19u32b11).add block19u32b12).add block19u32b13).add block19u32b15).add block19u32b18).add block19u32b19).add block19u32b20).add block19u32b22).add block19u32b27).add block19u32b29).add block19u32b36).add block19u32b45) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 19.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice17 v19a9b5d2c0h4 Margin.task 19 Rated.rates19 Rated.diag19 9 5 2 0 4 12976845379014787
creditSlice17 v19a9b5d2c4h6 Margin.task 19 Rated.rates19 Rated.diag19 9 5 2 4 6 1831396548538225
creditSlice17 v19a9b5d2c6h10 Margin.task 19 Rated.rates19 Rated.diag19 9 5 2 6 10 1086416228709234
creditSlice17 v19a9b5d2c10h12 Margin.task 19 Rated.rates19 Rated.diag19 9 5 2 10 12 120960626834547
creditSlice17 v19a9b5d3c0h4 Margin.task 19 Rated.rates19 Rated.diag19 9 5 3 0 4 13605912181446610
creditSlice17 v19a9b5d3c4h6 Margin.task 19 Rated.rates19 Rated.diag19 9 5 3 4 6 1986164109919463
creditSlice17 v19a9b5d3c6h10 Margin.task 19 Rated.rates19 Rated.diag19 9 5 3 6 10 1089079355126101
creditSlice17 v19a9b5d3c10h12 Margin.task 19 Rated.rates19 Rated.diag19 9 5 3 10 12 127806573596630
theorem v19u16 :
    32824581003185597 * (16 * (64^19 * Fixed.two)) ≤
      Margin.rebate 19 16 (Board.rate 19 Rated.rates19 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed19
    (((v19a9b5d2c0h4.add v19a9b5d2c4h6).add v19a9b5d2c6h10).add v19a9b5d2c10h12)
    (((v19a9b5d3c0h4.add v19a9b5d3c4h6).add v19a9b5d3c6h10).add v19a9b5d3c10h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root different-residue credit at load 19.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

creditSlice17 u19a9b5d2c0h4 Distant.task 19 Rated.rates19 Rated.diag19 9 5 2 0 4 736653737056140
creditSlice17 u19a9b5d2c4h6 Distant.task 19 Rated.rates19 Rated.diag19 9 5 2 4 6 887796596060
creditSlice17 u19a9b5d2c6h10 Distant.task 19 Rated.rates19 Rated.diag19 9 5 2 6 10 23002925964
creditSlice17 u19a9b5d2c10h12 Distant.task 19 Rated.rates19 Rated.diag19 9 5 2 10 12 0
creditSlice17 u19a9b5d3c0h4 Distant.task 19 Rated.rates19 Rated.diag19 9 5 3 0 4 1371789704217763
creditSlice17 u19a9b5d3c4h6 Distant.task 19 Rated.rates19 Rated.diag19 9 5 3 4 6 208610346273861
creditSlice17 u19a9b5d3c6h10 Distant.task 19 Rated.rates19 Rated.diag19 9 5 3 6 10 112414165880182
creditSlice17 u19a9b5d3c10h12 Distant.task 19 Rated.rates19 Rated.diag19 9 5 3 10 12 13652877545978
theorem u19u16 :
    2444031630495948 * (16 * (64^19 * Fixed.two)) ≤
      Distant.rebate 19 16 (Board.rate 19 Rated.rates19 16 true) * 2^196 := by
  have M := Distant.finish (L:=9) (K:=5) Rated.confirmed19
    (((u19a9b5d2c0h4.add u19a9b5d2c4h6).add u19a9b5d2c6h10).add u19a9b5d2c10h12)
    (((u19a9b5d3c0h4.add u19a9b5d3c4h6).add u19a9b5d3c6h10).add u19a9b5d3c10h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 19.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q19u16 : products 16 19 ≤ (2154723951931357302 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_both (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid196 Rated.verified19 Computed.valid19 Rated.checked19
    Rated.confirmed19 Rated.signed19 i19u16 (y19u16 Computed.batch19)
    h19u16 f19u16 j19u16 v19u16 u19u16 (by decide +kernel)

theorem q19u32 : products 32 19 ≤ (274341002770353941 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid196 Rated.verified19 Computed.valid19 Rated.checked19
    Rated.confirmed19 Rated.signed19 i19u32 (y19u32 Computed.batch19)
    h19u32 f19u32 j19u32 (by decide +kernel)

theorem q19u64 : products 64 19 ≤ (233649296303589688 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid196 Rated.verified19 Computed.valid19 Rated.checked19
    Rated.confirmed19 Rated.signed19 i19u64 (y19u64 Computed.batch19)
    h19u32 f19u32 j19u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
