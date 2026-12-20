import ShrincsGolfCandidate.Match.PairedClassRates
import ShrincsGolfCandidate.Match.PairedQuoted20
import ShrincsGolfCandidate.Match.PairedShift20
import ShrincsGolfCandidate.Match.PairedShared20
import ShrincsGolfCandidate.Match.PairedEntry20
import ShrincsGolfCandidate.Match.PairedMargin
import ShrincsGolfCandidate.Match.PairedMarginRules
import ShrincsGolfCandidate.Match.PairedDistant
import ShrincsGolfCandidate.Match.PairedEntry21
import ShrincsGolfCandidate.Match.PairedEntry22

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 20.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i20u16 : Rated.Plan.subtotal 16 20 Rated.first20 * 2^196 ≤
    1837294414372311140 * (16 * (64^20 * Fixed.two)) := by decide +kernel

theorem i20u32 : Rated.Plan.subtotal 32 20 Rated.first20 * 2^196 ≤
    313972768559503568 * (32 * (64^20 * Fixed.two)) := by decide +kernel

theorem i20u64 : Rated.Plan.subtotal 64 20 Rated.first20 * 2^196 ≤
    274568567708237425 * (64 * (64^20 * Fixed.two)) := by decide +kernel

theorem h20u16 : Ridge.wide 20 16 Rated.diag20 * 2^196 ≤
    230188094947255136 * (16 * (64^20 * Fixed.two)) := by decide +kernel

theorem h20u32 : Ridge.wide 20 32 Rated.diag20 * 2^196 ≤
    6921750907078288 * (32 * (64^20 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 20.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f20u16 : Ridge.narrow 20 16 Rated.rates20 * 2^196 ≤
    236646299566225418 * (16 * (64^20 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct20u16
  rw [show Pocket.price 20 16 Rated.shifted20 = 236646299566225418 by decide +kernel] at E
  exact E

theorem f20u32 : Ridge.narrow 20 32 Rated.rates20 * 2^196 ≤
    26256280774143558 * (32 * (64^20 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct20u32
  rw [show Pocket.price 20 32 Rated.shifted20 = 26256280774143558 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 20.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book20u16 := Projection.Reflect.page 20 16 Rated.leaf20 Computed.batch20

theorem block20u16b0 : book20u16.Paid 0 1 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b1 : book20u16.Paid 1 2 1 := by
  exact Projection.Fast.Page.check (i:=1) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b2 : book20u16.Paid 2 3 1 := by
  exact Projection.Fast.Page.check (i:=2) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b3 : book20u16.Paid 3 4 1 := by
  exact Projection.Fast.Page.check (i:=3) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b4 : book20u16.Paid 4 5 1 := by
  exact Projection.Fast.Page.check (i:=4) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b5 : book20u16.Paid 5 6 1 := by
  exact Projection.Fast.Page.check (i:=5) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b6 : book20u16.Paid 6 7 1 := by
  exact Projection.Fast.Page.check (i:=6) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b7 : book20u16.Paid 7 9 1 := by
  exact Projection.Fast.Page.check (i:=7) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block20u16b9 : book20u16.Paid 9 10 32824298018987829 := by
  exact Projection.Fast.Page.check (i:=9) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b10 : book20u16.Paid 10 11 164588239560146713 := by
  exact Projection.Fast.Page.check (i:=10) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b11 : book20u16.Paid 11 12 21722747195296977 := by
  exact Projection.Fast.Page.check (i:=11) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b12 : book20u16.Paid 12 13 6165261618809322 := by
  exact Projection.Fast.Page.check (i:=12) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b13 : book20u16.Paid 13 14 113601568409021 := by
  exact Projection.Fast.Page.check (i:=13) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b14 : book20u16.Paid 14 18 1225882952561 := by
  exact Projection.Fast.Page.check (i:=14) (n:=4) (by decide +kernel) (by decide +kernel)

theorem block20u16b18 : book20u16.Paid 18 19 207793762747496119 := by
  exact Projection.Fast.Page.check (i:=18) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b19 : book20u16.Paid 19 20 52065389660995153 := by
  exact Projection.Fast.Page.check (i:=19) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b20 : book20u16.Paid 20 21 10941061868978422 := by
  exact Projection.Fast.Page.check (i:=20) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u16b21 : book20u16.Paid 21 23 197197015620031 := by
  exact Projection.Fast.Page.check (i:=21) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block20u16b23 : book20u16.Paid 23 28 14772639672738509 := by
  exact Projection.Fast.Page.check (i:=23) (n:=5) (by decide +kernel) (by decide +kernel)

theorem block20u16b28 : book20u16.Paid 28 30 930126969595237 := by
  exact Projection.Fast.Page.check (i:=28) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block20u16b30 : book20u16.Paid 30 37 13457047974856 := by
  exact Projection.Fast.Page.check (i:=30) (n:=7) (by decide +kernel) (by decide +kernel)

theorem block20u16b37 : book20u16.Paid 37 45 439831350131 := by
  exact Projection.Fast.Page.check (i:=37) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block20u16b45 : book20u16.Paid 45 64 3374848626 := by
  exact Projection.Fast.Page.check (i:=45) (n:=19) (by decide +kernel) (by decide +kernel)

theorem j20u16 :
    jointPrice 20 16 Rated.leaf20 Computed.batch20 * 2^196 ≤
      512129452034199516 * (16 * (64^20 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) ((((((((((((((((((((((block20u16b0.add block20u16b1).add block20u16b2).add block20u16b3).add block20u16b4).add block20u16b5).add block20u16b6).add block20u16b7).add block20u16b9).add block20u16b10).add block20u16b11).add block20u16b12).add block20u16b13).add block20u16b14).add block20u16b18).add block20u16b19).add block20u16b20).add block20u16b21).add block20u16b23).add block20u16b28).add block20u16b30).add block20u16b37).add block20u16b45) ?_
  decide +kernel

noncomputable def book20u32 := Projection.Reflect.page 20 32 Rated.leaf20 Computed.batch20

theorem block20u32b0 : book20u32.Paid 0 1 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b1 : book20u32.Paid 1 2 1 := by
  exact Projection.Fast.Page.check (i:=1) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b2 : book20u32.Paid 2 3 1 := by
  exact Projection.Fast.Page.check (i:=2) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b3 : book20u32.Paid 3 4 1 := by
  exact Projection.Fast.Page.check (i:=3) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b4 : book20u32.Paid 4 5 1 := by
  exact Projection.Fast.Page.check (i:=4) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b5 : book20u32.Paid 5 6 1 := by
  exact Projection.Fast.Page.check (i:=5) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b6 : book20u32.Paid 6 7 1 := by
  exact Projection.Fast.Page.check (i:=6) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b7 : book20u32.Paid 7 9 1 := by
  exact Projection.Fast.Page.check (i:=7) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block20u32b9 : book20u32.Paid 9 10 5047876800037579 := by
  exact Projection.Fast.Page.check (i:=9) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b10 : book20u32.Paid 10 11 20889941574680305 := by
  exact Projection.Fast.Page.check (i:=10) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b11 : book20u32.Paid 11 12 1482571368165549 := by
  exact Projection.Fast.Page.check (i:=11) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b12 : book20u32.Paid 12 13 184393880782104 := by
  exact Projection.Fast.Page.check (i:=12) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b13 : book20u32.Paid 13 14 1822507807390 := by
  exact Projection.Fast.Page.check (i:=13) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b14 : book20u32.Paid 14 18 11250671894 := by
  exact Projection.Fast.Page.check (i:=14) (n:=4) (by decide +kernel) (by decide +kernel)

theorem block20u32b18 : book20u32.Paid 18 19 22198743374032167 := by
  exact Projection.Fast.Page.check (i:=18) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b19 : book20u32.Paid 19 20 3052123827381414 := by
  exact Projection.Fast.Page.check (i:=19) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b20 : book20u32.Paid 20 21 313573772381975 := by
  exact Projection.Fast.Page.check (i:=20) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block20u32b21 : book20u32.Paid 21 23 3010351691291 := by
  exact Projection.Fast.Page.check (i:=21) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block20u32b23 : book20u32.Paid 23 28 444826065974798 := by
  exact Projection.Fast.Page.check (i:=23) (n:=5) (by decide +kernel) (by decide +kernel)

theorem block20u32b28 : book20u32.Paid 28 30 14668953992169 := by
  exact Projection.Fast.Page.check (i:=28) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block20u32b30 : book20u32.Paid 30 37 110184650955 := by
  exact Projection.Fast.Page.check (i:=30) (n:=7) (by decide +kernel) (by decide +kernel)

theorem block20u32b37 : book20u32.Paid 37 45 1863227232 := by
  exact Projection.Fast.Page.check (i:=37) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block20u32b45 : book20u32.Paid 45 64 7285707 := by
  exact Projection.Fast.Page.check (i:=45) (n:=19) (by decide +kernel) (by decide +kernel)

theorem j20u32 :
    jointPrice 20 32 Rated.leaf20 Computed.batch20 * 2^196 ≤
      53633675782762538 * (32 * (64^20 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) ((((((((((((((((((((((block20u32b0.add block20u32b1).add block20u32b2).add block20u32b3).add block20u32b4).add block20u32b5).add block20u32b6).add block20u32b7).add block20u32b9).add block20u32b10).add block20u32b11).add block20u32b12).add block20u32b13).add block20u32b14).add block20u32b18).add block20u32b19).add block20u32b20).add block20u32b21).add block20u32b23).add block20u32b28).add block20u32b30).add block20u32b37).add block20u32b45) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 20.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem v20a9b5d2c0h4 : Margin.Ledger 20 2
    (Margin.task 20 Rated.rates20 Rated.diag20 9 5 2) 0 4 38532598677138247 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v20a9b5d2c4h6 : Margin.Ledger 20 2
    (Margin.task 20 Rated.rates20 Rated.diag20 9 5 2) 4 6 6607931923622187 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v20a9b5d2c6h10 : Margin.Ledger 20 2
    (Margin.task 20 Rated.rates20 Rated.diag20 9 5 2) 6 10 3583974060637298 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v20a9b5d2c10h12 : Margin.Ledger 20 2
    (Margin.task 20 Rated.rates20 Rated.diag20 9 5 2) 10 12 498553122850643 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v20a9b5d3c0h4 : Margin.Ledger 20 3
    (Margin.task 20 Rated.rates20 Rated.diag20 9 5 3) 0 4 41028071686500340 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v20a9b5d3c4h6 : Margin.Ledger 20 3
    (Margin.task 20 Rated.rates20 Rated.diag20 9 5 3) 4 6 7250390555253545 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v20a9b5d3c6h10 : Margin.Ledger 20 3
    (Margin.task 20 Rated.rates20 Rated.diag20 9 5 3) 6 10 3657105494834534 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v20a9b5d3c10h12 : Margin.Ledger 20 3
    (Margin.task 20 Rated.rates20 Rated.diag20 9 5 3) 10 12 533346062905927 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v20u16 :
    101691971583742721 * (16 * (64^20 * Fixed.two)) ≤
      Margin.rebate 20 16 (Board.rate 20 Rated.rates20 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed20
    (((v20a9b5d2c0h4.add v20a9b5d2c4h6).add v20a9b5d2c6h10).add v20a9b5d2c10h12)
    (((v20a9b5d3c0h4.add v20a9b5d3c4h6).add v20a9b5d3c6h10).add v20a9b5d3c10h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root different-residue credit at load 20.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem u20a9b5d2c0h4 : Margin.Ledger 20 2
    (Distant.task 20 Rated.rates20 Rated.diag20 9 5 2) 0 4 3643972739915010 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u20a9b5d2c4h6 : Margin.Ledger 20 2
    (Distant.task 20 Rated.rates20 Rated.diag20 9 5 2) 4 6 333369967273923 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u20a9b5d2c6h10 : Margin.Ledger 20 2
    (Distant.task 20 Rated.rates20 Rated.diag20 9 5 2) 6 10 40569548271274 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u20a9b5d2c10h12 : Margin.Ledger 20 2
    (Distant.task 20 Rated.rates20 Rated.diag20 9 5 2) 10 12 0 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u20a9b5d3c0h4 : Margin.Ledger 20 3
    (Distant.task 20 Rated.rates20 Rated.diag20 9 5 3) 0 4 4190918818913885 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u20a9b5d3c4h6 : Margin.Ledger 20 3
    (Distant.task 20 Rated.rates20 Rated.diag20 9 5 3) 4 6 790649351765626 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u20a9b5d3c6h10 : Margin.Ledger 20 3
    (Distant.task 20 Rated.rates20 Rated.diag20 9 5 3) 6 10 379210807874176 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u20a9b5d3c10h12 : Margin.Ledger 20 3
    (Distant.task 20 Rated.rates20 Rated.diag20 9 5 3) 10 12 58893766705826 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u20u16 :
    9437585000719720 * (16 * (64^20 * Fixed.two)) ≤
      Distant.rebate 20 16 (Board.rate 20 Rated.rates20 16 true) * 2^196 := by
  have M := Distant.finish (L:=9) (K:=5) Rated.confirmed20
    (((u20a9b5d2c0h4.add u20a9b5d2c4h6).add u20a9b5d2c6h10).add u20a9b5d2c10h12)
    (((u20a9b5d3c0h4.add u20a9b5d3c4h6).add u20a9b5d3c6h10).add u20a9b5d3c10h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 20.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q20u16 : products 16 20 ≤ (4550197494424169055 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_both (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid206 Rated.verified20 Computed.valid20 Rated.checked20
    Rated.confirmed20 Rated.signed20 i20u16 (y20u16 Computed.batch20)
    h20u16 f20u16 j20u16 v20u16 u20u16 (by decide +kernel)

theorem q20u32 : products 32 20 ≤ (569919007349236542 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid206 Rated.verified20 Computed.valid20 Rated.checked20
    Rated.confirmed20 Rated.signed20 i20u32 (y20u32 Computed.batch20)
    h20u32 f20u32 j20u32 (by decide +kernel)

theorem q20u64 : products 64 20 ≤ (483937528186304941 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid206 Rated.verified20 Computed.valid20 Rated.checked20
    Rated.confirmed20 Rated.signed20 i20u64 (y20u64 Computed.batch20)
    h20u32 f20u32 j20u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 21.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i21u16 : Rated.Plan.subtotal 16 21 Rated.first21 * 2^196 ≤
    3719221468889210846 * (16 * (64^21 * Fixed.two)) := by decide +kernel

theorem i21u32 : Rated.Plan.subtotal 32 21 Rated.first21 * 2^196 ≤
    630417338315765856 * (32 * (64^21 * Fixed.two)) := by decide +kernel

theorem i21u64 : Rated.Plan.subtotal 64 21 Rated.first21 * 2^196 ≤
    537860176911444130 * (64 * (64^21 * Fixed.two)) := by decide +kernel

theorem h21u16 : Ridge.wide 21 16 Rated.diag21 * 2^196 ≤
    607340658921299579 * (16 * (64^21 * Fixed.two)) := by decide +kernel

theorem h21u32 : Ridge.wide 21 32 Rated.diag21 * 2^196 ≤
    15003601041532678 * (32 * (64^21 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 21.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f21u16 : Ridge.narrow 21 16 Rated.rates21 * 2^196 ≤
    529915892334579180 * (16 * (64^21 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct21u16
  rw [show Pocket.price 21 16 Rated.shifted21 = 529915892334579180 by decide +kernel] at E
  exact E

theorem f21u32 : Ridge.narrow 21 32 Rated.rates21 * 2^196 ≤
    57867013802293690 * (32 * (64^21 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct21u32
  rw [show Pocket.price 21 32 Rated.shifted21 = 57867013802293690 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 21.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book21u16 := Projection.Reflect.page 21 16 Rated.leaf21 Computed.batch21

theorem block21u16b0 : book21u16.Paid 0 1 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b1 : book21u16.Paid 1 2 2 := by
  exact Projection.Fast.Page.check (i:=1) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b2 : book21u16.Paid 2 3 1 := by
  exact Projection.Fast.Page.check (i:=2) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b3 : book21u16.Paid 3 4 1 := by
  exact Projection.Fast.Page.check (i:=3) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b4 : book21u16.Paid 4 5 1 := by
  exact Projection.Fast.Page.check (i:=4) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b5 : book21u16.Paid 5 6 1 := by
  exact Projection.Fast.Page.check (i:=5) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b6 : book21u16.Paid 6 7 1 := by
  exact Projection.Fast.Page.check (i:=6) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b7 : book21u16.Paid 7 9 1 := by
  exact Projection.Fast.Page.check (i:=7) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block21u16b9 : book21u16.Paid 9 10 69965366003359420 := by
  exact Projection.Fast.Page.check (i:=9) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b10 : book21u16.Paid 10 11 351845798631173395 := by
  exact Projection.Fast.Page.check (i:=10) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b11 : book21u16.Paid 11 12 49605914674192101 := by
  exact Projection.Fast.Page.check (i:=11) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b12 : book21u16.Paid 12 13 14313116401946012 := by
  exact Projection.Fast.Page.check (i:=12) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b13 : book21u16.Paid 13 14 278678201868874 := by
  exact Projection.Fast.Page.check (i:=13) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b14 : book21u16.Paid 14 15 3156521137854 := by
  exact Projection.Fast.Page.check (i:=14) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b15 : book21u16.Paid 15 18 17165829876 := by
  exact Projection.Fast.Page.check (i:=15) (n:=3) (by decide +kernel) (by decide +kernel)

theorem block21u16b18 : book21u16.Paid 18 19 444955459939900837 := by
  exact Projection.Fast.Page.check (i:=18) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b19 : book21u16.Paid 19 20 118278915860903757 := by
  exact Projection.Fast.Page.check (i:=19) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b20 : book21u16.Paid 20 21 24983288690014817 := by
  exact Projection.Fast.Page.check (i:=20) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b21 : book21u16.Paid 21 22 472459814632578 := by
  exact Projection.Fast.Page.check (i:=21) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b22 : book21u16.Paid 22 27 5405301865711 := by
  exact Projection.Fast.Page.check (i:=22) (n:=5) (by decide +kernel) (by decide +kernel)

theorem block21u16b27 : book21u16.Paid 27 28 33416367383641998 := by
  exact Projection.Fast.Page.check (i:=27) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b28 : book21u16.Paid 28 29 2194189118202539 := by
  exact Projection.Fast.Page.check (i:=28) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u16b29 : book21u16.Paid 29 31 40012852217366 := by
  exact Projection.Fast.Page.check (i:=29) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block21u16b31 : book21u16.Paid 31 37 34071666117190 := by
  exact Projection.Fast.Page.check (i:=31) (n:=6) (by decide +kernel) (by decide +kernel)

theorem block21u16b37 : book21u16.Paid 37 45 1209105501078 := by
  exact Projection.Fast.Page.check (i:=37) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block21u16b45 : book21u16.Paid 45 55 10030808412 := by
  exact Projection.Fast.Page.check (i:=45) (n:=10) (by decide +kernel) (by decide +kernel)

theorem block21u16b55 : book21u16.Paid 55 64 8749 := by
  exact Projection.Fast.Page.check (i:=55) (n:=9) (by decide +kernel) (by decide +kernel)

theorem j21u16 :
    jointPrice 21 16 Rated.leaf21 Computed.batch21 * 2^196 ≤
      1110393437363322574 * (16 * (64^21 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) ((((((((((((((((((((((((((block21u16b0.add block21u16b1).add block21u16b2).add block21u16b3).add block21u16b4).add block21u16b5).add block21u16b6).add block21u16b7).add block21u16b9).add block21u16b10).add block21u16b11).add block21u16b12).add block21u16b13).add block21u16b14).add block21u16b15).add block21u16b18).add block21u16b19).add block21u16b20).add block21u16b21).add block21u16b22).add block21u16b27).add block21u16b28).add block21u16b29).add block21u16b31).add block21u16b37).add block21u16b45).add block21u16b55) ?_
  decide +kernel

noncomputable def book21u32 := Projection.Reflect.page 21 32 Rated.leaf21 Computed.batch21

theorem block21u32b0 : book21u32.Paid 0 1 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b1 : book21u32.Paid 1 2 2 := by
  exact Projection.Fast.Page.check (i:=1) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b2 : book21u32.Paid 2 3 1 := by
  exact Projection.Fast.Page.check (i:=2) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b3 : book21u32.Paid 3 4 1 := by
  exact Projection.Fast.Page.check (i:=3) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b4 : book21u32.Paid 4 5 1 := by
  exact Projection.Fast.Page.check (i:=4) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b5 : book21u32.Paid 5 6 1 := by
  exact Projection.Fast.Page.check (i:=5) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b6 : book21u32.Paid 6 7 1 := by
  exact Projection.Fast.Page.check (i:=6) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b7 : book21u32.Paid 7 9 1 := by
  exact Projection.Fast.Page.check (i:=7) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block21u32b9 : book21u32.Paid 9 10 10575499129555763 := by
  exact Projection.Fast.Page.check (i:=9) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b10 : book21u32.Paid 10 11 44155855856578614 := by
  exact Projection.Fast.Page.check (i:=10) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b11 : book21u32.Paid 11 12 3347418519314279 := by
  exact Projection.Fast.Page.check (i:=11) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b12 : book21u32.Paid 12 13 424454451642641 := by
  exact Projection.Fast.Page.check (i:=12) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b13 : book21u32.Paid 13 14 4455510442868 := by
  exact Projection.Fast.Page.check (i:=13) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b14 : book21u32.Paid 14 15 29159688181 := by
  exact Projection.Fast.Page.check (i:=14) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b15 : book21u32.Paid 15 18 102252257 := by
  exact Projection.Fast.Page.check (i:=15) (n:=3) (by decide +kernel) (by decide +kernel)

theorem block21u32b18 : book21u32.Paid 18 19 47249461535248079 := by
  exact Projection.Fast.Page.check (i:=18) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b19 : book21u32.Paid 19 20 6907059448829484 := by
  exact Projection.Fast.Page.check (i:=19) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b20 : book21u32.Paid 20 21 713868725716916 := by
  exact Projection.Fast.Page.check (i:=20) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b21 : book21u32.Paid 21 22 7256983870872 := by
  exact Projection.Fast.Page.check (i:=21) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b22 : book21u32.Paid 22 27 46731830317 := by
  exact Projection.Fast.Page.check (i:=22) (n:=5) (by decide +kernel) (by decide +kernel)

theorem block21u32b27 : book21u32.Paid 27 28 1002208751877371 := by
  exact Projection.Fast.Page.check (i:=27) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b28 : book21u32.Paid 28 29 34798940039888 := by
  exact Projection.Fast.Page.check (i:=28) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block21u32b29 : book21u32.Paid 29 31 331891955310 := by
  exact Projection.Fast.Page.check (i:=29) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block21u32b31 : book21u32.Paid 31 37 280097039312 := by
  exact Projection.Fast.Page.check (i:=31) (n:=6) (by decide +kernel) (by decide +kernel)

theorem block21u32b37 : book21u32.Paid 37 45 5140583121 := by
  exact Projection.Fast.Page.check (i:=37) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block21u32b45 : book21u32.Paid 45 55 21827097 := by
  exact Projection.Fast.Page.check (i:=45) (n:=10) (by decide +kernel) (by decide +kernel)

theorem block21u32b55 : book21u32.Paid 55 64 4 := by
  exact Projection.Fast.Page.check (i:=55) (n:=9) (by decide +kernel) (by decide +kernel)

theorem j21u32 :
    jointPrice 21 32 Rated.leaf21 Computed.batch21 * 2^196 ≤
      114423030998292384 * (32 * (64^21 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) ((((((((((((((((((((((((((block21u32b0.add block21u32b1).add block21u32b2).add block21u32b3).add block21u32b4).add block21u32b5).add block21u32b6).add block21u32b7).add block21u32b9).add block21u32b10).add block21u32b11).add block21u32b12).add block21u32b13).add block21u32b14).add block21u32b15).add block21u32b18).add block21u32b19).add block21u32b20).add block21u32b21).add block21u32b22).add block21u32b27).add block21u32b28).add block21u32b29).add block21u32b31).add block21u32b37).add block21u32b45).add block21u32b55) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 21.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem v21a9b5d2c0h4 : Margin.Ledger 21 2
    (Margin.task 21 Rated.rates21 Rated.diag21 9 5 2) 0 4 107899813474259809 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v21a9b5d2c4h6 : Margin.Ledger 21 2
    (Margin.task 21 Rated.rates21 Rated.diag21 9 5 2) 4 6 22010384349332494 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v21a9b5d2c6h10 : Margin.Ledger 21 2
    (Margin.task 21 Rated.rates21 Rated.diag21 9 5 2) 6 10 11040418519844690 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v21a9b5d2c10h12 : Margin.Ledger 21 2
    (Margin.task 21 Rated.rates21 Rated.diag21 9 5 2) 10 12 1867352834321689 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v21a9b5d3c0h4 : Margin.Ledger 21 3
    (Margin.task 21 Rated.rates21 Rated.diag21 9 5 3) 0 4 116521766188775882 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v21a9b5d3c4h6 : Margin.Ledger 21 3
    (Margin.task 21 Rated.rates21 Rated.diag21 9 5 3) 4 6 24417933465957538 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v21a9b5d3c6h10 : Margin.Ledger 21 3
    (Margin.task 21 Rated.rates21 Rated.diag21 9 5 3) 6 10 11448085555193926 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v21a9b5d3c10h12 : Margin.Ledger 21 3
    (Margin.task 21 Rated.rates21 Rated.diag21 9 5 3) 10 12 2021204504675613 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v21u16 :
    297226958892361641 * (16 * (64^21 * Fixed.two)) ≤
      Margin.rebate 21 16 (Board.rate 21 Rated.rates21 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed21
    (((v21a9b5d2c0h4.add v21a9b5d2c4h6).add v21a9b5d2c6h10).add v21a9b5d2c10h12)
    (((v21a9b5d3c0h4.add v21a9b5d3c4h6).add v21a9b5d3c6h10).add v21a9b5d3c10h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root different-residue credit at load 21.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem u21a9b5d2c0h4 : Margin.Ledger 21 2
    (Distant.task 21 Rated.rates21 Rated.diag21 9 5 2) 0 4 10715601098313009 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u21a9b5d2c4h6 : Margin.Ledger 21 2
    (Distant.task 21 Rated.rates21 Rated.diag21 9 5 2) 4 6 1077712908025346 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u21a9b5d2c6h10 : Margin.Ledger 21 2
    (Distant.task 21 Rated.rates21 Rated.diag21 9 5 2) 6 10 97609977864458 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u21a9b5d2c10h12 : Margin.Ledger 21 2
    (Distant.task 21 Rated.rates21 Rated.diag21 9 5 2) 10 12 0 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u21a9b5d3c0h4 : Margin.Ledger 21 3
    (Distant.task 21 Rated.rates21 Rated.diag21 9 5 3) 0 4 12656277972858533 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u21a9b5d3c4h6 : Margin.Ledger 21 3
    (Distant.task 21 Rated.rates21 Rated.diag21 9 5 3) 4 6 2832423889151573 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u21a9b5d3c6h10 : Margin.Ledger 21 3
    (Distant.task 21 Rated.rates21 Rated.diag21 9 5 3) 6 10 1262872010740529 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u21a9b5d3c10h12 : Margin.Ledger 21 3
    (Distant.task 21 Rated.rates21 Rated.diag21 9 5 3) 10 12 237503723673990 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u21u16 :
    28880001580627438 * (16 * (64^21 * Fixed.two)) ≤
      Distant.rebate 21 16 (Board.rate 21 Rated.rates21 16 true) * 2^196 := by
  have M := Distant.finish (L:=9) (K:=5) Rated.confirmed21
    (((u21a9b5d2c0h4.add u21a9b5d2c4h6).add u21a9b5d2c6h10).add u21a9b5d2c10h12)
    (((u21a9b5d3c0h4.add u21a9b5d3c4h6).add u21a9b5d3c6h10).add u21a9b5d3c10h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 21.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q21u16 : products 16 21 ≤ (9434497587958288343 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_both (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid216 Rated.verified21 Computed.valid21 Rated.checked21
    Rated.confirmed21 Rated.signed21 i21u16 (y21u16 Computed.batch21)
    h21u16 f21u16 j21u16 v21u16 u21u16 (by decide +kernel)

theorem q21u32 : products 32 21 ≤ (1162634095871640140 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid216 Rated.verified21 Computed.valid21 Rated.checked21
    Rated.confirmed21 Rated.signed21 i21u32 (y21u32 Computed.batch21)
    h21u32 f21u32 j21u32 (by decide +kernel)

theorem q21u64 : products 64 21 ≤ (985460420027246405 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid216 Rated.verified21 Computed.valid21 Rated.checked21
    Rated.confirmed21 Rated.signed21 i21u64 (y21u64 Computed.batch21)
    h21u32 f21u32 j21u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check all five opening ceilings for load 22.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem i22u16 : Rated.Plan.subtotal 16 22 Rated.first22 * 2^196 ≤
    7420948280220717191 * (16 * (64^22 * Fixed.two)) := by decide +kernel

theorem i22u32 : Rated.Plan.subtotal 32 22 Rated.first22 * 2^196 ≤
    1248547117888394042 * (32 * (64^22 * Fixed.two)) := by decide +kernel

theorem i22u64 : Rated.Plan.subtotal 64 22 Rated.first22 * 2^196 ≤
    1036202714106995790 * (64 * (64^22 * Fixed.two)) := by decide +kernel

theorem h22u16 : Ridge.wide 22 16 Rated.diag22 * 2^196 ≤
    1565212965521805236 * (16 * (64^22 * Fixed.two)) := by decide +kernel

theorem h22u32 : Ridge.wide 22 32 Rated.diag22 * 2^196 ≤
    32159816184920172 * (32 * (64^22 * Fixed.two)) := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check both shifted opening ceilings for load 22.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem f22u16 : Ridge.narrow 22 16 Rated.rates22 * 2^196 ≤
    1161019249725544068 * (16 * (64^22 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct22u16
  rw [show Pocket.price 22 16 Rated.shifted22 = 1161019249725544068 by decide +kernel] at E
  exact E

theorem f22u32 : Ridge.narrow 22 32 Rated.rates22 * 2^196 ≤
    124960373899453957 * (32 * (64^22 * Fixed.two)) := by
  have E := Pocket.ceiling Rated.distinct22u32
  rw [show Pocket.price 22 32 Rated.shifted22 = 124960373899453957 by decide +kernel] at E
  exact E

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Certified contribution of direct pairs at load 22.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Projection.Fast
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

noncomputable def book22u16 := Projection.Reflect.page 22 16 Rated.leaf22 Computed.batch22

theorem block22u16b0 : book22u16.Paid 0 1 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b1 : book22u16.Paid 1 2 16 := by
  exact Projection.Fast.Page.check (i:=1) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b2 : book22u16.Paid 2 3 9 := by
  exact Projection.Fast.Page.check (i:=2) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b3 : book22u16.Paid 3 4 1 := by
  exact Projection.Fast.Page.check (i:=3) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b4 : book22u16.Paid 4 5 1 := by
  exact Projection.Fast.Page.check (i:=4) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b5 : book22u16.Paid 5 6 1 := by
  exact Projection.Fast.Page.check (i:=5) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b6 : book22u16.Paid 6 7 1 := by
  exact Projection.Fast.Page.check (i:=6) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b7 : book22u16.Paid 7 9 1 := by
  exact Projection.Fast.Page.check (i:=7) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block22u16b9 : book22u16.Paid 9 10 146985647415562136 := by
  exact Projection.Fast.Page.check (i:=9) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b10 : book22u16.Paid 10 11 739045599903271408 := by
  exact Projection.Fast.Page.check (i:=10) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b11 : book22u16.Paid 11 12 110872064789980841 := by
  exact Projection.Fast.Page.check (i:=11) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b12 : book22u16.Paid 12 13 32240092614338406 := by
  exact Projection.Fast.Page.check (i:=12) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b13 : book22u16.Paid 13 14 660294561324992 := by
  exact Projection.Fast.Page.check (i:=13) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b14 : book22u16.Paid 14 15 7849406205181 := by
  exact Projection.Fast.Page.check (i:=14) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b15 : book22u16.Paid 15 18 44454009370 := by
  exact Projection.Fast.Page.check (i:=15) (n:=3) (by decide +kernel) (by decide +kernel)

theorem block22u16b18 : book22u16.Paid 18 19 933720210080399565 := by
  exact Projection.Fast.Page.check (i:=18) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b19 : book22u16.Paid 19 20 262241143701678101 := by
  exact Projection.Fast.Page.check (i:=19) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b20 : book22u16.Paid 20 21 55388315789930432 := by
  exact Projection.Fast.Page.check (i:=20) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b21 : book22u16.Paid 21 22 1105416176665223 := by
  exact Projection.Fast.Page.check (i:=21) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b22 : book22u16.Paid 22 27 13309991819412 := by
  exact Projection.Fast.Page.check (i:=22) (n:=5) (by decide +kernel) (by decide +kernel)

theorem block22u16b27 : book22u16.Paid 27 28 73446461403455443 := by
  exact Projection.Fast.Page.check (i:=27) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b28 : book22u16.Paid 28 29 5092278856733141 := by
  exact Projection.Fast.Page.check (i:=28) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u16b29 : book22u16.Paid 29 31 98660794360697 := by
  exact Projection.Fast.Page.check (i:=29) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block22u16b31 : book22u16.Paid 31 37 84040756723947 := by
  exact Projection.Fast.Page.check (i:=31) (n:=6) (by decide +kernel) (by decide +kernel)

theorem block22u16b37 : book22u16.Paid 37 39 3177769889811 := by
  exact Projection.Fast.Page.check (i:=37) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block22u16b39 : book22u16.Paid 39 47 28477224606 := by
  exact Projection.Fast.Page.check (i:=39) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block22u16b47 : book22u16.Paid 47 64 6129614 := by
  exact Projection.Fast.Page.check (i:=47) (n:=17) (by decide +kernel) (by decide +kernel)

theorem j22u16 :
    jointPrice 22 16 Rated.leaf22 Computed.batch22 * 2^196 ≤
      2361004636949702358 * (16 * (64^22 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=16) (.inl rfl) ((((((((((((((((((((((((((block22u16b0.add block22u16b1).add block22u16b2).add block22u16b3).add block22u16b4).add block22u16b5).add block22u16b6).add block22u16b7).add block22u16b9).add block22u16b10).add block22u16b11).add block22u16b12).add block22u16b13).add block22u16b14).add block22u16b15).add block22u16b18).add block22u16b19).add block22u16b20).add block22u16b21).add block22u16b22).add block22u16b27).add block22u16b28).add block22u16b29).add block22u16b31).add block22u16b37).add block22u16b39).add block22u16b47) ?_
  decide +kernel

noncomputable def book22u32 := Projection.Reflect.page 22 32 Rated.leaf22 Computed.batch22

theorem block22u32b0 : book22u32.Paid 0 1 1 := by
  exact Projection.Fast.Page.check (i:=0) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b1 : book22u32.Paid 1 2 11 := by
  exact Projection.Fast.Page.check (i:=1) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b2 : book22u32.Paid 2 3 6 := by
  exact Projection.Fast.Page.check (i:=2) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b3 : book22u32.Paid 3 4 1 := by
  exact Projection.Fast.Page.check (i:=3) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b4 : book22u32.Paid 4 5 1 := by
  exact Projection.Fast.Page.check (i:=4) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b5 : book22u32.Paid 5 6 1 := by
  exact Projection.Fast.Page.check (i:=5) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b6 : book22u32.Paid 6 7 1 := by
  exact Projection.Fast.Page.check (i:=6) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b7 : book22u32.Paid 7 9 1 := by
  exact Projection.Fast.Page.check (i:=7) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block22u32b9 : book22u32.Paid 9 10 21866185350543027 := by
  exact Projection.Fast.Page.check (i:=9) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b10 : book22u32.Paid 10 11 91817918102863557 := by
  exact Projection.Fast.Page.check (i:=10) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b11 : book22u32.Paid 11 12 7406867438998464 := by
  exact Projection.Fast.Page.check (i:=11) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b12 : book22u32.Paid 12 13 950049048368834 := by
  exact Projection.Fast.Page.check (i:=12) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b13 : book22u32.Paid 13 14 10547279212161 := by
  exact Projection.Fast.Page.check (i:=13) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b14 : book22u32.Paid 14 15 73054862397 := by
  exact Projection.Fast.Page.check (i:=14) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b15 : book22u32.Paid 15 18 269657395 := by
  exact Projection.Fast.Page.check (i:=15) (n:=3) (by decide +kernel) (by decide +kernel)

theorem block22u32b18 : book22u32.Paid 18 19 98649725669952445 := by
  exact Projection.Fast.Page.check (i:=18) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b19 : book22u32.Paid 19 20 15265854393686677 := by
  exact Projection.Fast.Page.check (i:=19) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b20 : book22u32.Paid 20 21 1579643237885298 := by
  exact Projection.Fast.Page.check (i:=20) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b21 : book22u32.Paid 21 22 17028614103996 := by
  exact Projection.Fast.Page.check (i:=21) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b22 : book22u32.Paid 22 27 116528490173 := by
  exact Projection.Fast.Page.check (i:=22) (n:=5) (by decide +kernel) (by decide +kernel)

theorem block22u32b27 : book22u32.Paid 27 28 2195875487600837 := by
  exact Projection.Fast.Page.check (i:=27) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b28 : book22u32.Paid 28 29 80651471190126 := by
  exact Projection.Fast.Page.check (i:=28) (n:=1) (by decide +kernel) (by decide +kernel)

theorem block22u32b29 : book22u32.Paid 29 31 820929984889 := by
  exact Projection.Fast.Page.check (i:=29) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block22u32b31 : book22u32.Paid 31 37 690813075708 := by
  exact Projection.Fast.Page.check (i:=31) (n:=6) (by decide +kernel) (by decide +kernel)

theorem block22u32b37 : book22u32.Paid 37 39 13582931425 := by
  exact Projection.Fast.Page.check (i:=37) (n:=2) (by decide +kernel) (by decide +kernel)

theorem block22u32b39 : book22u32.Paid 39 47 62471340 := by
  exact Projection.Fast.Page.check (i:=39) (n:=8) (by decide +kernel) (by decide +kernel)

theorem block22u32b47 : book22u32.Paid 47 64 4300 := by
  exact Projection.Fast.Page.check (i:=47) (n:=17) (by decide +kernel) (by decide +kernel)

theorem j22u32 :
    jointPrice 22 32 Rated.leaf22 Computed.batch22 * 2^196 ≤
      239842061335883073 * (32 * (64^22 * Fixed.two)) := by
  refine Projection.Reflect.close (U:=32) (.inr rfl) ((((((((((((((((((((((((((block22u32b0.add block22u32b1).add block22u32b2).add block22u32b3).add block22u32b4).add block22u32b5).add block22u32b6).add block22u32b7).add block22u32b9).add block22u32b10).add block22u32b11).add block22u32b12).add block22u32b13).add block22u32b14).add block22u32b15).add block22u32b18).add block22u32b19).add block22u32b20).add block22u32b21).add block22u32b22).add block22u32b27).add block22u32b28).add block22u32b29).add block22u32b31).add block22u32b37).add block22u32b39).add block22u32b47) ?_
  decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root adjacent credit at load 22.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem v22a9b5d2c0h4 : Margin.Ledger 22 2
    (Margin.task 22 Rated.rates22 Rated.diag22 9 5 2) 0 4 286876480148772708 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v22a9b5d2c4h6 : Margin.Ledger 22 2
    (Margin.task 22 Rated.rates22 Rated.diag22 9 5 2) 4 6 68423185768646736 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v22a9b5d2c6h10 : Margin.Ledger 22 2
    (Margin.task 22 Rated.rates22 Rated.diag22 9 5 2) 6 10 32027927482873940 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v22a9b5d2c10h12 : Margin.Ledger 22 2
    (Margin.task 22 Rated.rates22 Rated.diag22 9 5 2) 10 12 6447110731055676 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v22a9b5d3c0h4 : Margin.Ledger 22 3
    (Margin.task 22 Rated.rates22 Rated.diag22 9 5 3) 0 4 313879622129351264 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v22a9b5d3c4h6 : Margin.Ledger 22 3
    (Margin.task 22 Rated.rates22 Rated.diag22 9 5 3) 4 6 76707226922942780 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v22a9b5d3c6h10 : Margin.Ledger 22 3
    (Margin.task 22 Rated.rates22 Rated.diag22 9 5 3) 6 10 33703287583960626 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v22a9b5d3c10h12 : Margin.Ledger 22 3
    (Margin.task 22 Rated.rates22 Rated.diag22 9 5 3) 10 12 7056369664867369 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem v22u16 :
    825121210432471099 * (16 * (64^22 * Fixed.two)) ≤
      Margin.rebate 22 16 (Board.rate 22 Rated.rates22 16 false) * 2^196 := by
  have M := Margin.finish (L:=9) (K:=5) Rated.confirmed22
    (((v22a9b5d2c0h4.add v22a9b5d2c4h6).add v22a9b5d2c6h10).add v22a9b5d2c10h12)
    (((v22a9b5d3c0h4.add v22a9b5d3c4h6).add v22a9b5d3c6h10).add v22a9b5d3c10h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Check distinct-root different-residue credit at load 22.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

theorem u22a9b5d2c0h4 : Margin.Ledger 22 2
    (Distant.task 22 Rated.rates22 Rated.diag22 9 5 2) 0 4 30033441236172819 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u22a9b5d2c4h6 : Margin.Ledger 22 2
    (Distant.task 22 Rated.rates22 Rated.diag22 9 5 2) 4 6 3262825571211814 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u22a9b5d2c6h10 : Margin.Ledger 22 2
    (Distant.task 22 Rated.rates22 Rated.diag22 9 5 2) 6 10 221916101594122 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u22a9b5d2c10h12 : Margin.Ledger 22 2
    (Distant.task 22 Rated.rates22 Rated.diag22 9 5 2) 10 12 0 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u22a9b5d3c0h4 : Margin.Ledger 22 3
    (Distant.task 22 Rated.rates22 Rated.diag22 9 5 3) 0 4 36299098724855947 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u22a9b5d3c4h6 : Margin.Ledger 22 3
    (Distant.task 22 Rated.rates22 Rated.diag22 9 5 3) 4 6 9475074864309808 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u22a9b5d3c6h10 : Margin.Ledger 22 3
    (Distant.task 22 Rated.rates22 Rated.diag22 9 5 3) 6 10 3960641778402332 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u22a9b5d3c10h12 : Margin.Ledger 22 3
    (Distant.task 22 Rated.rates22 Rated.diag22 9 5 3) 10 12 883316523098752 :=
  Margin.Ledger.check (by decide +kernel) (by decide +kernel)

theorem u22u16 :
    84136314799645594 * (16 * (64^22 * Fixed.two)) ≤
      Distant.rebate 22 16 (Board.rate 22 Rated.rates22 16 true) * 2^196 := by
  have M := Distant.finish (L:=9) (K:=5) Rated.confirmed22
    (((u22a9b5d2c0h4.add u22a9b5d2c4h6).add u22a9b5d2c6h10).add u22a9b5d2c10h12)
    (((u22a9b5d3c0h4.add u22a9b5d3c4h6).add u22a9b5d3c6h10).add u22a9b5d3c10h12)
  exact M

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts

-- 2026-12-19, Kasimir. Combine the five opening charges at load 22.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

namespace Root
open Opening Opening.First.Parts

theorem q22u16 : products 16 22 ≤ (19229704465202125320 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_both (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid226 Rated.verified22 Computed.valid22 Rated.checked22
    Rated.confirmed22 Rated.signed22 i22u16 (y22u16 Computed.batch22)
    h22u16 f22u16 j22u16 v22u16 u22u16 (by decide +kernel)

theorem q22u32 : products 32 22 ≤ (2334687739670912714 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=32) (V:=32) (.inr (.inl rfl)) (.inr rfl) (.inl rfl)
    Invoice.Fast.paid226 Rated.verified22 Computed.valid22 Rated.checked22
    Rated.confirmed22 Rated.signed22 i22u32 (y22u32 Computed.batch22)
    h22u32 f22u32 j22u32 (by decide +kernel)

theorem q22u64 : products 64 22 ≤ (1976314536279632016 : ℚ) / 2^196 :=
  Opening.First.Parts.finish (U:=64) (V:=32) (.inr (.inr rfl)) (.inr rfl) (.inr ⟨rfl,rfl⟩)
    Invoice.Fast.paid226 Rated.verified22 Computed.valid22 Rated.checked22
    Rated.confirmed22 Rated.signed22 i22u64 (y22u64 Computed.batch22)
    h22u32 f22u32 j22u32 (by decide +kernel)

end Root

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
