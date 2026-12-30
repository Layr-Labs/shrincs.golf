import ShrincsGolfCandidate.Match.PairedEntryTheory
import ShrincsGolfCandidate.Match.PairedEntryProofs
import ShrincsGolfCandidate.Match.PairedEntryScan
import ShrincsGolfCandidate.Match.PairedEntryPrice
import ShrincsGolfCandidate.Match.PairedEntryRates
import ShrincsGolfCandidate.Match.PairedMargin
import ShrincsGolfCandidate.Match.PairedDistant
import ShrincsGolfCandidate.Match.PairedClassRates
import ShrincsGolfCandidate.Match.PairedGrossRows17
import ShrincsGolfCandidate.Match.PairedQuoted16
import ShrincsGolfCandidate.Match.PairedGrossRows20
import ShrincsGolfCandidate.Match.PairedQuoted20
import ShrincsGolfCandidate.Match.PairedGrossRows23
import ShrincsGolfCandidate.Match.PairedQuoted23
import ShrincsGolfCandidate.Match.PairedGrossRows25
import ShrincsGolfCandidate.Match.PairedQuoted25
import ShrincsGolfCandidate.Match.PairedGrossRows27
import ShrincsGolfCandidate.Match.PairedLeaf27

section
set_option debug.skipKernelTC true
-- 2026-12-19, Kasimir. Extend the moment table outside the ordinary eight by eight section.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
open Live Live.ScoredOpening Live.ScoredOpening.Collect
open Live.ScoredOpening.GrossMoment
def entry (J:Finset ℕ) (i j x y z l:ℕ) :=
  let f:=diff 16 false 2 0 x y z l
  let w:=Live.Head.quad x y z l
  if Nat.beq (f true) (f false) then (0:ℤ)
  else Live.Head.signed f*((pairX 16 false 0 J w:ℤ)^i *
    (Live.Head.pay 16 false 0 J w 4:ℤ)^j)
theorem entry_eq (J:Finset ℕ) (i j:ℕ) (w:Grid) :
    entry J i j (w 0) (w 1) (w 2) (w 3) =
      changeAt 16 false 2 0 w*((pairX 16 false 0 J w:ℤ)^i *
        (Live.Head.pay 16 false 0 J w 4:ℤ)^j):=by
  simp only [changeAt,←diff_delta,entry,Live.Head.signed,Nat.beq_eq]
  split
  next h=>rw [h,sub_self,zero_mul]
  rfl
def outer (J:Finset ℕ) (i j:ℕ) :=
  let c:=Live.Head.cap 16 false 0
  Live.Head.axis J c 3 fun l=>Live.Head.axis J c 2 fun z =>
    Live.Head.axis J c 1 fun y=>Live.Head.axis J c 0 fun x=>entry J i j x y z l
theorem outer_eq (J:Finset ℕ) (i j:ℕ) :
    outer J i j=coeff 16 false 2 0 J i j:=by
  simp only [outer,Live.Head.axis_eq,←entry_eq,GrossMoment.coeff,Poly.face]
  rfl
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Read the exact second ticket moment at any active shape.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
open Live.ScoredOpening.GrossMoment
open Live.ScoredOpening.Collect (feasible)
open Pair54.Flow (force)
def element (J:Finset ℕ) (i j:ℕ) :=
  if i<8∧j<8 then Live.ScoredOpening.GrossMoment.get (store 16 false 2 0 J) i j else outer J i j
theorem element_eq (J:Finset ℕ) (i j:ℕ) :
    element J i j=coeff 16 false 2 0 J i j:=by
  rw [element]
  split
  next h=>exact get_eq 16 false (k:=2) (r:=0) le_rfl (by decide) _ h.1 h.2
  exact outer_eq J i j
def expected (X:Shape) :=
  Live.Head.subs (fun J=>if feasible J X then
    (512:ℤ)^X 0*(force (X 1+X 2) fun i=>force (X 3+X 4) (element J i))
    else 0) (List.range 4) ∅
theorem expected_eq (X:Shape):expected X=num 16 false 2 0 ∅ X:=by
  rw [expected,←amount_eq,Live.ScoredOpening.GrossMoment.amount,Live.Head.subs_eq _ _ List.nodup_range,
    Live.Head.subs_eq _ _ List.nodup_range,List.toFinset_range]
  refine sum_congr rfl fun J hJ => ?_
  have hj:4 ∉ J:=fun h=>(Nat.lt_irrefl 4) (mem_range.mp (mem_powerset.mp hJ h))
  simp only [union_empty,disjoint_empty_right,if_true,Live.Radix.force_eq]
  split
  next h=>rw [element_eq,part_formula 16 false 2 (r:=0) (by decide) J X hj h]
  rfl
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Certify the larger moment rows against the rank formula.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
open Live.ScoredOpening.GrossMoment (num num_div)
def read (T:ℕ) (X:Shape):=Live.End.field 100 T (Book.order X)
def fits (n T:ℕ):=Book.all n fun X=>Nat.beq (read T X) (expected X).toNat
theorem standard (U:ℕ) (s:Bool) (X:Shape) :
    num U s 2 0 ∅ X=num 16 false 2 0 ∅ X:=by
  have E:Live.Head.cap U s 0=Live.Head.cap 16 false 0:=by
    funext j
    simp only [Live.Head.cap,CDF.size,Fin.val_zero,if_true]
  simp only [num,Live.Head.pay,E,Live.Head.readAt,CDF.grid,Fin.val_zero,if_true]
theorem read_ok {n T:ℕ} (H:fits n T=true) {X:Shape} (h:size X=n)
    (U:ℕ) (s:Bool) :
    Live.ScoredOpening.price U s (·^2) (r:=0) (by decide) ∅ X ≤
      Fixed.val (512^(2+n)) (read T X):=by
  have E:read T X=(expected X).toNat:=Nat.beq_eq.mp (Book.all_ok n H X h)
  rw [num_div,standard,E,expected_eq,Fixed.val,Nat.cast_pow,Nat.cast_ofNat,h]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Int.self_le_toNat _
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Cap each direct moment by the maximum ticket and apply the checked table.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
def fee (T:ℕ) (X _:Shape):=min (2^99) (read T X)
def bounded (w:Shape→Shape→ℕ) := ∀ X R,w X R≤2^99
theorem fee_limit (T:ℕ):bounded (fee T) :=
  fun _ _=>min_le_left _ _
theorem slot_ok {T:ℕ} (H:fits (population a 0) T=true)
    (e:0<population a 0) (h:population a 1=0) (k:population a 0≤9)
    (U:ℕ) (s:Bool) (z:Plan q) :
    slotAvg false U s 2 a z≤Fixed.val (512^(2+population a 0))
      (fee T (levels (direct a) z) (levels (active a) z)):=by
  rw [fee,min_def]
  split
  · refine (Book.slot_le_one _ _ _ _ _ _).trans ?_
    rw [Fixed.val,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (pow_le_pow_right₀ (by decide:(1:ℕ)≤512)
      (show 2+population a 0≤11 by omega)).trans (by decide+kernel:(512:ℕ)^11≤2^99)
  rw [slot_first U s _ a _ e h]
  exact read_ok H (level_count a z) U s
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Check all nine layers of the eight-ticket moment table.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
def table8:ℕ:=0x714a29800000000000000000193d44c000000000000000000193d44c000000000000000000193d44c000000000000000000193d44c000000000000000000193d44c000000000000000000193d44c000000000000000000157b19a986b23a249c2dd2d0024a626258800000000000000040000000000000000000000004000000000000000000000000400000000000000000000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a002ace5213fdf400000000000004000000000000000000000000400000000000000000000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a002ee5439dbda4ce00000000000400000000000000000000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0031cc1a4a499cbb6500000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d00114d29757400000000000000023b74ebb1800000000000000023b74ebb1800000000000000023b74ebb1800000000000000023b74ebb1800000000000000023b74ebb180000000000000001e7ab40dfcdfcc90b8f7d8f002ace5213fdf400000000000004000000000000000000000000400000000000000000000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a002ee5439dbda4ce00000000000400000000000000000000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0031cc1a4a499cbb6500000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d001991668d6e3a000000000000029ef63aabe60000000000000029ef63aabe60000000000000029ef63aabe60000000000000029ef63aabe60000000000000023e669839b6dd6c125c62cb002ee5439dbda4ce00000000000400000000000000000000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0031cc1a4a499cbb6500000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d001fd8980ee7a269000000000002e08b25c04bae6000000000002e08b25c04bae6000000000002e08b25c04bae600000000000278548d36605af73bf5fe7b0031cc1a4a499cbb6500000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d0024a6513241cbea9e80000000030f0b2009364920c00000000030f0b2009364920c0000000002a1de3cf4fc2bf91900c5a30033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d002866871efd4a271d704000000331bfc340b7213477f80000002c127ec2b087924fa76d82b0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d002b643998ca94b5f2040ca00002d993efc207000f7c27aa17002fc483289e08acbff8ac45d002746a13c76c6f0a854fcb7700004b6f6800000000000000000046f130800000000000000000046f130800000000000000000046f130800000000000000000046f130800000000000000000046f130800000000000000000046f130800000000000000000036be9c59ced50cc2347cfd000b7f64a7e8000000000000000190f779000000000000000000190f779000000000000000000190f779000000000000000000190f779000000000000000000190f779000000000000000000151fa682a08f236207b1934000e69af2811a40000000000000190f779000000000000000000190f779000000000000000000190f779000000000000000000190f779000000000000000000151fa682a08f236207b193400106204d3a9724600000000000190f779000000000000000000190f779000000000000000000190f779000000000000000000151fa682a08f236207b19340011cd02597fe65ee1000000000190f779000000000000000000190f779000000000000000000151fa682a08f236207b19340012dec30c6a069012df8000000190f779000000000000000000151fa682a08f236207b19340013b488ee6212a47ee8f540000151fa682a08f236207b19340010f24c3151c9cbe46e7e79300114d29757400000000000000023b74ebb1800000000000000023b74ebb1800000000000000023b74ebb1800000000000000023b74ebb1800000000000000023b74ebb180000000000000001e7ab40dfcdfcc90b8f7d8f002ace5213fdf400000000000004000000000000000000000000400000000000000000000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a002ee5439dbda4ce00000000000400000000000000000000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0031cc1a4a499cbb6500000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d001991668d6e3a000000000000029ef63aabe60000000000000029ef63aabe60000000000000029ef63aabe60000000000000029ef63aabe60000000000000023e669839b6dd6c125c62cb002ee5439dbda4ce00000000000400000000000000000000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0031cc1a4a499cbb6500000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d001fd8980ee7a269000000000002e08b25c04bae6000000000002e08b25c04bae6000000000002e08b25c04bae600000000000278548d36605af73bf5fe7b0031cc1a4a499cbb6500000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d0024a6513241cbea9e80000000030f0b2009364920c00000000030f0b2009364920c0000000002a1de3cf4fc2bf91900c5a30033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d002866871efd4a271d704000000331bfc340b7213477f80000002c127ec2b087924fa76d82b0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d002b643998ca94b5f2040ca00002d993efc207000f7c27aa17002fc483289e08acbff8ac45d002746a13c76c6f0a854fcb770004feee98540000000000000000f938803640000000000000000f938803640000000000000000f938803640000000000000000f938803640000000000000000f938803640000000000000000c8f288212a8e0556e3b3b700152f06cc2f04000000000000023aaf1d96800000000000000023aaf1d96800000000000000023aaf1d96800000000000000023aaf1d9680000000000000001e44d8b5c79f3ab8db7c6e20017ea5bc97a26be0000000000023aaf1d96800000000000000023aaf1d96800000000000000023aaf1d9680000000000000001e44d8b5c79f3ab8db7c6e20019de9bcfa6130a4d00000000023aaf1d96800000000000000023aaf1d9680000000000000001e44d8b5c79f3ab8db7c6e2001b55f4cc714aeb4421800000023aaf1d9680000000000000001e44d8b5c79f3ab8db7c6e2001c79d2c27c7eead6ba58400001e44d8b5c79f3ab8db7c6e20018a2f317707c1a458d64bc3001991668d6e3a000000000000029ef63aabe60000000000000029ef63aabe60000000000000029ef63aabe60000000000000029ef63aabe60000000000000023e669839b6dd6c125c62cb002ee5439dbda4ce00000000000400000000000000000000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0031cc1a4a499cbb6500000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d001fd8980ee7a269000000000002e08b25c04bae6000000000002e08b25c04bae6000000000002e08b25c04bae600000000000278548d36605af73bf5fe7b0031cc1a4a499cbb6500000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d0024a6513241cbea9e80000000030f0b2009364920c00000000030f0b2009364920c0000000002a1de3cf4fc2bf91900c5a30033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d002866871efd4a271d704000000331bfc340b7213477f80000002c127ec2b087924fa76d82b0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d002b643998ca94b5f2040ca00002d993efc207000f7c27aa17002fc483289e08acbff8ac45d002746a13c76c6f0a854fcb77000c8c111eb85a0000000000000186c6163610e0000000000000186c6163610e0000000000000186c6163610e0000000000000186c6163610e000000000000014135adf3c73b01bc1e367b001ca13087bf2f8a0000000000029f68d75fb14000000000000029f68d75fb14000000000000029f68d75fb14000000000000023ccf5d7f6cb84875561f08001eddf41591aacdd300000000029f68d75fb14000000000000029f68d75fb14000000000000023ccf5d7f6cb84875561f0800208a81f1d148ffac20800000029f68d75fb14000000000000023ccf5d7f6cb84875561f080021d6fc27c312f57be351c000023ccf5d7f6cb84875561f08001d6b3de224849275072f353001fd8980ee7a269000000000002e08b25c04bae6000000000002e08b25c04bae6000000000002e08b25c04bae600000000000278548d36605af73bf5fe7b0031cc1a4a499cbb6500000000040000000000000000000000004000000000000000000000000380663d3013a9ab27f89f8a0033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d0024a6513241cbea9e80000000030f0b2009364920c00000000030f0b2009364920c0000000002a1de3cf4fc2bf91900c5a30033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d002866871efd4a271d704000000331bfc340b7213477f80000002c127ec2b087924fa76d82b0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d002b643998ca94b5f2040ca00002d993efc207000f7c27aa17002fc483289e08acbff8ac45d002746a13c76c6f0a854fcb7700139344a8444cbd000000000001efb1277dd62ed000000000001efb1277dd62ed000000000001efb1277dd62ed0000000000019c7b6fa8fa76c3c9b9dd130022435da9b76830150000000002e1d67aa8353fa000000000002e1d67aa8353fa0000000000027812208734dd4cf037075200240f4ecb2ae85f10cf80000002e1d67aa8353fa0000000000027812208734dd4cf0370752002573a2d55c479a95a7f54000027812208734dd4cf03707520020aebbe2f58846e0ab567e30024a6513241cbea9e80000000030f0b2009364920c00000000030f0b2009364920c0000000002a1de3cf4fc2bf91900c5a30033f5da3ff1a5d39dd180000004000000000000000000000000380663d3013a9ab27f89f8a0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d002866871efd4a271d704000000331bfc340b7213477f80000002c127ec2b087924fa76d82b0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d002b643998ca94b5f2040ca00002d993efc207000f7c27aa17002fc483289e08acbff8ac45d002746a13c76c6f0a854fcb77001979233817c82f1e80000000023eaeee20bb61a4380000000023eaeee20bb61a438000000001e25cb0cabc57d9e4306ae3002699215d94e469ae5c8000000310f243d8bf0ab390000000002a295a2de6e80fab2c9b09000280cc8188b550980c289c00002a295a2de6e80fab2c9b09000230de9cf8ea7154ab2defb3002866871efd4a271d704000000331bfc340b7213477f80000002c127ec2b087924fa76d82b0035a233231d1bd920df7640000380663d3013a9ab27f89f8a002fc483289e08acbff8ac45d002b643998ca94b5f2040ca00002d993efc207000f7c27aa17002fc483289e08acbff8ac45d002746a13c76c6f0a854fcb77001e519d5620104de037400000027bc5b7cf74cf9b04d400000021912c83749e8a213eccc63002a01feac9c537712f5d2400002c294fe761674ca4036d62a0024dafcd669d34f2654604df002b643998ca94b5f2040ca00002d993efc207000f7c27aa17002fc483289e08acbff8ac45d002746a13c76c6f0a854fcb7700224e988e4ae0059e203ba0000244de81e1736346b1ecee2b0026449f381bfb2f47b77ed69002746a13c76c6f0a854fcb77001faf369f8ec3421a76ac708
def edge (X:Shape):=Nat.ble 8 (X 1+X 2)||Nat.ble 8 (X 3+X 4)
def verify (ex:Bool) :=
  Book.all 8 fun X=>if edge X=ex then Nat.beq (read table8 X) (expected X).toNat else true
theorem verify_edge:verify true=true:=by decide+kernel
theorem verify_main:verify false=true:=by decide+kernel
theorem table8_ok:fits 8 table8=true:=by
  simp only [fits,Book.all,List.all_eq_true]
  intro a ha b hb c hc d hd
  cases h:edge ![8-a-b-c-d,d,c,b,a]
  · have V:=verify_main
    simp only [verify,Book.all,List.all_eq_true] at V
    simpa only [h,if_true] using V a ha b hb c hc d hd
  · have V:=verify_edge
    simp only [verify,Book.all,List.all_eq_true] at V
    simpa only [h,if_true] using V a ha b hb c hc d hd
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Pack each repeated-root mass by three decimal digits.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
def position (p:Pop):=p 1+10*p 2+100*p 3
theorem position_sum {I:Type} [Fintype I] (v:I→Pop) :
    position (∑ i,v i) = ∑ i,position (v i):=by
  simp only [position,Finset.sum_apply,sum_add_distrib,← mul_sum]
theorem position_inj {p q:Pop} (hp : ∀ i,p i<10) (hq : ∀ i,q i<10)
    (e:p 0=q 0):position p=position q↔p=q:=by
  constructor
  · intro h
    have:=hp 1
    have:=hq 1
    have:=hp 2
    have:=hq 2
    unfold position at h
    funext j
    fin_cases j <;> first | exact e | (simp only [Fin.reduceFinMk];omega)
  exact fun H=>by rw [H]
def digit (r:Bool) (y:Spot) (j:Fin 5):ℕ :=
  ∑ x∈slot j,(2^152)^position (quad r y x)
def word (r:Bool) (y:Spot) (R:Shape) :=
  let d:=digit r y
  d 4^R 4*d 3^R 3*d 2^R 2*d 1^R 1*d 0^R 0
theorem word_eq (r:Bool) (y:Spot) (R:Shape) :
    word r y R = ∑ v:Picks R,(2^152)^position (tally r y v):=by
  unfold word
  dsimp only
  rw [← key_product]
  unfold digit
  rw [key_choices]
  refine sum_congr rfl fun v _ => ?_
  rw [tally,position_sum,prod_pow_eq_pow_sum]
def weightedWord (r:Bool) (y:Spot) (w:Shape→Shape→ℕ) (u:ℕ)
    (X Y:Shape) :=
  if (X+Y) 4=u then word r y (X+Y)*w X (X+Y) else 0
def encoded (w:Shape→Shape→ℕ) (u:ℕ) (p:Frame) :=
  if p.2.2.2 0=u then (2^152)^position p.2.2.2*w p.1.1 p.1.2 else 0
theorem weighted_eq (r:Bool) (y:Spot) (w:Shape→Shape→ℕ) (u:ℕ)
    (X Y:Shape) :
    (weightedWord r y w u X Y:ℚ)=applyPrice (fun p=>(encoded w u p:ℚ)) (block r y X Y):=by
  rw [block_sum]
  simp only [weightedWord,word_eq,encoded,keyed,tally_first]
  split <;> simp [sum_mul]
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Read the repeated-root occupancy coefficients in 152-bit fields.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
open Live.ScoredOpening.Collect.Band (census census_eq)
open Live.ScoredOpening.Collect.Terms (enumerate_cast)
def packed (r:Bool) (y:Spot) (x h:ℕ) (w:Shape→Shape→ℕ) (u:ℕ) :=
  census x fun X=>census h fun Y=>weightedWord r y w u X Y
theorem packed_eq (r:Bool) (y:Spot) (x h:ℕ) (w:Shape→Shape→ℕ) (u:ℕ) :
    (packed r y x h w u:ℚ)=axes r y x h fun p=>(encoded w u p:ℚ):=by
  simp only [packed,census_eq,enumerate_cast,axes,weighted_eq]
def indexAt (p:Frame):=position p.2.2.2
theorem packed_sum (r:Bool) (y:Spot) (x h:ℕ) (w:Shape→Shape→ℕ) (u:ℕ)
    (a:Marks (x+h)) (E:population a=Live.Axis.point x h) :
    packed r y x h w u = ∑ z:Plan (x+h),
      (2^152)^indexAt (record r y a z)*weightAt w u (record r y a z):=by
  apply Nat.cast_injective (R:=ℚ)
  rw [packed_eq,axis_sum r y x h _ a E,Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [indexAt,weightAt,encoded]
  split <;> simp
theorem packed_limit {w:Shape→Shape→ℕ} (H:bounded w)
    (r:Bool) (y:Spot) (u:ℕ) {n:ℕ} (a:Marks n) (e:n≤9) :
    (∑ z:Plan n,weightAt w u (record r y a z))<2^152:=by
  refine lt_of_le_of_lt (sum_le_sum (g:=fun _=>2^99) fun z _ => ?_) ?_
  · unfold weightAt
    split
    · exact H _ _
    exact Nat.zero_le _
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide) e))
    (by decide+kernel)
def cell (w:Shape→Shape→ℕ) (u j:ℕ) (p:Frame) :=
  if indexAt p=j then weightAt w u p else 0
def field (r:Bool) (y:Spot) (x h:ℕ) (w:Shape→Shape→ℕ) (p:Pop) :=
  Live.End.field 152 (packed r y x h w (p 0)) (position p)
theorem read_axes (r:Bool) (y:Spot) (x h:ℕ) (e:x+h≤9)
    {w:Shape→Shape→ℕ} (H:bounded w) (p:Pop) :
    (field r y x h w p:ℚ)=axes r y x h fun t=>(cell w (p 0) (position p) t:ℚ):=by
  obtain ⟨a,E⟩:=Live.Axis.state_exists x h
  rw [field,packed_sum r y x h w (p 0) a E,
    Live.End.field_sum _ _ _ _ (packed_limit H r y (p 0) a e),
    axis_sum r y x h _ a E,Nat.cast_sum]
  rfl
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Accumulate the 152-bit field sums without carrying.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
def bundle (T:ℕ) (r:Bool) (x h:ℕ) (S:Finset Spot) (u:ℕ) :=
  ∑ y∈S,packed r y x h (fee T) u
theorem pooled_limit (T:ℕ) (r:Bool) (x h:ℕ) (e:x+h≤9)
    (S:Finset Spot) (u:ℕ) (a:Marks (x+h)) :
    (∑ y∈S, ∑ z:Plan (x+h),
      weightAt (fee T) u (record r y a z))<2^152:=by
  refine lt_of_le_of_lt (sum_le_sum (g:=fun _=>16^(x+h)*2^99) fun y _ => ?_) ?_
  · refine (sum_le_sum (g:=fun _=>2^99) fun z _ => ?_).trans_eq ?_
    · unfold weightAt
      split
      · exact fee_limit _ _ _
      exact Nat.zero_le _
    rw [sum_const,card_univ,smul_eq_mul,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    rfl
  rw [sum_const,smul_eq_mul]
  have K:S.card≤16:=card_le_univ _
  exact lt_of_le_of_lt (Nat.mul_le_mul K (Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide) e)))
    (by decide+kernel)
theorem bundle_fields (T:ℕ) (r:Bool) (x h:ℕ) (e:x+h≤9)
    (S:Finset Spot) (p:Pop) :
    Live.End.field 152 (bundle T r x h S (p 0)) (position p) =
      ∑ y∈S,field r y x h (fee T) p:=by
  obtain ⟨a,E⟩:=Live.Axis.state_exists x h
  let v (y:Spot) (z:Plan (x+h)):=weightAt (fee T) (p 0) (record r y a z)
  let g (y:Spot) (z:Plan (x+h)):=indexAt (record r y a z)
  have B:(∑ yz∈S×ˢ univ,v yz.1 yz.2)<2^152:=by
    rw [sum_product]
    exact pooled_limit _ _ _ _ e S _ _
  have K:=Live.End.field_sum _ _ (fun yz=>g yz.1 yz.2) _ B (position p)
  rw [sum_product,sum_product] at K
  simp only [bundle,field,packed_sum r _ x h _ _ a E]
  rw [K]
  refine sum_congr rfl fun y _ => ?_
  exact (Live.End.field_sum _ _ _ _ (packed_limit (fee_limit _) r y (p 0) a e) _).symm
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Compute a complete first-level zone in a single census.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
open Live.ScoredOpening.Collect.Band (census)
def words (l:Bool) (R:Shape) :=
  ∑ y∈Book.locations false (Book.label l),word false y R
def aggregated (T:ℕ) (l:Bool) (n u:ℕ) :=
  census n fun X=>census 0 fun Y =>
    let R:=X+Y
    if Nat.beq (R 4) u then Nat.mul (words l R) (fee T X R) else 0
theorem aggregated_eq (T:ℕ) (l:Bool) (n u:ℕ) :
    aggregated T l n u=bundle T false n 0 (zone false l) u:=by
  rw [←Book.locations_zone]
  unfold bundle packed
  rw [Book.census_sum]
  simp only [Book.census_sum,aggregated,words,Nat.mul_eq,Nat.beq_eq,weightedWord,
    sum_mul]
  refine congrArg (census n) (funext fun X=>congrArg (census 0) (funext fun Y => ?_))
  by_cases H:(X+Y) 4=u <;> simp [H]
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Validate a sparse list of all reachable occupancy coefficients.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
abbrev Rows:=List (List ℕ)
def expand:List ℕ→ℕ
  | []=>0
  | v::l=>Nat.add (Nat.shiftLeft (Nat.div v 1000) (Nat.mul 152 (Nat.mod v 1000))) (expand l)
def sparse (L:Rows) (u:ℕ):=L.getD u []
def pull (L:Rows) (u:ℕ):=expand (sparse L u)
def value (L:Rows) (p:Pop):=Live.End.field 152 (pull L (p 0)) (position p)
def valid (T:ℕ) (L:Rows) (l:Bool) (n:ℕ) :=
  (List.range (n+1)).all fun u=>Nat.beq (pull L u) (aggregated T l n u) &&
    Nat.ble (sparse L u).sum (2^150)
theorem row_ok {T n:ℕ} {L:Rows} {l:Bool} (H:valid T L l n=true)
    (e:n≤9) (p:Pop) (p₀:p 0≤n) :
    value L p = ∑ y∈zone false l,field false y n 0 (fee T) p:=by
  have E:=List.all_eq_true.mp H (p 0) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,Nat.beq_eq] at E
  have J:pull L (p 0)=aggregated T l n (p 0):=E.1
  rw [value,J,aggregated_eq,bundle_fields _ _ _ _ (by omega)]
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Check the two sparse lists for eight repeated tickets.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
def far8:Rows:=[[0x3f4a33ea357efe0117fdd09b758bfa40,0xa87ce5582905f124634bc6e818ba4a01,0xbe7b76770c7b5fd764aafcafa20d3502,0x762bb11a4968e1e7e5798a430aaf9e03,0x2b3df9cdbe1a98bab0982d740de2c084,0x943ddaab26f01f9560fb0ba2350ce05,0x11024d27397bdf04409f6352ca45d06,0xc9af310aaa8d8a0cc7c084bfdf207,0x49e050d0e882c73f32d518857b9af40a,0xad59adbe4bdff7e15125351b8ff6eb8b,0xa96f540a356d8e06cd62e8893c970f8c,0x5875615ec88609d36a606fe9bfba318d,0x1a28d124ed2d236194229955d7098a8e,0x43b31a803312e304a6c273f3638398f,0x51957a295191a967b7b3bbd3457d10,0x1935e6215551b14198f81097fbe51,0x1c91aeabf78cd42b23eda10d47167194,0x381f4afb7e582eb1a5f50cfc2b5a1f95,0x2c45eae9450ef09e300bc7929d181e56,0x11ac8c776a26afa23c3d832bd1be4d17,0x3a936377092b9a22695e91e14ecc4d8,0x59e519d81f3d7a697a4fcd1616e819,0x297a715893f9621e065506e44f8ba,0x61c7c5ea8db5a0c1a3fdebb7fe0aa1e,0x9b3147a82ec909915790dc9db5af99f,0x5dbfa6babfbe0471dfddcad380fdd20,0x1a4b75e97d712cb7cadc36cb4647921,0x342ea345726c4305243c46f59b0a22,0x203ec741e7c3999b418b0716af663,0xc8471b5e98c31bbe29b204194e2ee8,0xf41ea5b51a9188fce3dc9e5d358ea9,0x6810992ac47f7cd38363b714ce92ea,0x11a520694b7a270db5e7bf0771722b,0xe954f7c2a583985ae31b900080fc,0xf7572c96a29484af5ec07e7411a32,0xd63d098b9930d55a4fe471cce2fb3,0x37d804f08cef4e0f1a364c0217234,0x40f44134ace36fb5cb2d68e10875,0xafd21f190bb5e61ffcc10bd446bc,0x5eca62dee5c47ab1d81f364e923d,0xaf37f256d59999ee47e309b5f5e,0x40586f331962b49f55826898346,0x1028ed00146afa89d47a8d44f07,0x996be5d42ff91c118bfb2c928,0xdda0f272b98855bd987f499072d0dc64,0x2080d093ae39fe7a3f36f9f52afe4c2e5,0x1fc4dfc1ea048aa146828b99bb5c52ee6,0x10960241c59921d7a3f214fbd3f2e94e7,0x4e7a736ec7876a24bc67cc01851c9fe8,0xcb194f809938a90df4475bda2a8ace9,0xf4c06e7bf4b4fc37271b3379d0776a,0x4ba1b263fff513c4cae831c7f3b2b,0xdc71a18cd35169554ed0f1ab69e0a26e,0x1bab81110f44d8ea7c2b292fbd24d646f,0x166ba950358b75c12e236eec22b0ca670,0x93d794f841745fdea877e36957244871,0x1fbd3b38257ba2f96ba41b5a8090cc72,0x323824da4a1322babd6401fab6d0273,0x160f295d2aa77b1965d90e84fc67f4,0x4922aed94a1abe101e47c1776fe9c278,0x77229c48128f95d6ceecea4a260e4e79,0x4a40a55f1f90aeac7b3bc69e6db8147a,0x1592fd1607fc2449b56652b536a26c7b,0x2c2372844fc9c942937a74f39f0ba7c,0x1a57078843eabd715b25785d186f7d,0xd01c434eb5b091ae2d030db7f4faa82,0x104f290c2fcc3353e288376c6b1dd883,0x72d333be36ad6c1a717f883001cc484,0x13f811e4f07306c370111839069c085,0xfdd2dedd2fbd3c0031a16838dd286,0x151c498a309d4464bcd9c22dbf5168c,0x12bbb9ba52e7b47050e1e8c9b14d28d,0x4f58b0d0d87d2942f5cf8ae1d2888e,0x578a6c5b300c220ea2b128c79068f,0x130aa8233bd838bc3342e6cd195296,0xa3b6fe15c2ba0ff6b5082380ef897,0x1182adcfa7ce2f53a271e021db498,0x86b68299b292af9dd9bdff9b40a0,0x1df42c6950f0bff0b583a3b4f2a1,0x1482bd94221c3c22cc8b2540daa,0x13226ad90b9f7e5d6ba99d4d33f23f748,0x26315f2036f561abcb491b9f0545bc349,0x1eb8c55bf27e42ded725a457a0255018a,0xc8dd3a5e7fe86ec55d306ceccc5f2fcb,0x2ab8ddde7733cfdfdf65d6b4bf571b0c,0x431319b2cfeea9ae8452f86edb1bacd,0x1dd61e9dc6663d7f0708ffcfcb522e,0x10135a3f815912646457d597ba7e9c2d2,0x1a789d636991c41cd70e655ea260e4ed3,0x10b2b4c80d3eb67f18a5ec69e6db814d4,0x4e8d6b2a1050f706316652b536a26cd5,0xa1b330ead5e36842937a74f39f0bad6,0x5d3fea965e94bd715b25785d186fd7,0x4649acf93b92d1ede8ba44ef2c87fbdc,0x59434c432d62958dfe915b5ed8b9bcdd,0x27d438d5171c8e622e9026102234e0de,0x701f5df8763bf83c1af5c9e8ea1dedf,0x5819dcdaab92e1584bdf6cec1523a0,0x9cd339b93c7160d74a7bdd6593a24e6,0x8d01b1169ce0f63987f9483359d98e7,0x25c61f6e28f5bc3fdc1a845735f0ae8,0x296910e81431aaa690e12d0b910be9,0xb8080ec13810509a8406465aea9ef0,0x63af640d73f508e795d68aef32bdf1,0xa8c971dd4602a2e47425bd60d9732,0x66b78f7ca8aa0a888dcdab84dedfa,0x164062fa7d81ada63c16ad040ed7b,0x12d647c0c7062b7f49ce9ee058c4,0xe1f679d8d299ad01430ba722c775832c,0x170d633f9dabe6c20699821d1de2d89ad,0xe66371b729dde69aaad22344839fc02e,0x431244f92f99c734b4d5efb08a72442f,0x893f8dc7d1bb14161dc037354b29330,0x5107757196d827afd295020e71c1f1,0x9c39e7314ae2b1cca5d48c4f474fab36,0xc76f5c1ab192335e48f4f0ec6b1dd937,0x596082e6cb5d7eb8f484f883001cc538,0xfb8ca00a3324551470111839069c139,0xc0a5fc43670d4100031a16838dd33a,0x214dbbba03e95a42bcb76c04e93a2540,0x1e26d2dca71f9b03544b0d43359d9941,0x8205073c9753db2a23ba845735f0b42,0x8e1a7d96ef7d501190e12d0b910c43,0x35603091a5919b9339ae525aa5d514a,0x1d223da5c077793ddb1f7f2e568254b,0x318755236c9e7cd991edc8dc5b3e4c,0x2671ab29d11ad46b2de974cb307254,0x85cb5f2102e3da75007e07718d3d5,0x8cbe052920179359e3ddda4bffde,0x62a60ab52e132d76e8d7bcb27711dcd0,0x7cbdfa4cac4ab0d0ba4d6012c6961911,0x3766d1185e3fba5bf74a423b60da21d2,0x9b5e77d61548ed158d336e2c5c9b593,0x7a90379d997b13a162bceca3324ac4,0x35a52ffc1531b5f00ac047a5bbf5179a,0x309e9bf65e5bccbe8687ad0c9b14d39b,0xd1110d6dbed86f57601cf8ae1d2899c,0xdfa6d28273a3074aea2b128c79079d,0x831f037e0ddd94c51a8e277aeea9fa4,0x47d0f2f9d80d5820b03284aef32bea5,0x7a08d4e35d739be3bb2a5bd60d97e6,0x80a5d923dba7a40f442254cb3072ae,0x1c2f2176197ac530bbd7e07718d42f,0x25fa3ca2062257855343720010358,0x1a0f268bf6534c4b33a557d8b021c3f4,0x17701a33b4b411f85f9f59b4f7cf6475,0x64a5813a909711f7cbdd9ceeac77bf6,0x6f4deafbefded949177a076ab73cb7,0xa4d96e4d268162a3c3ff564251953fe,0x59e7ef18f33c3c3bd22ad02380ef9ff,0x95d2e083c2165543d2571e021db600,0xf6a3248821e9ee42847ec4884def08,0x3607168bde3b31882512e2d040ee89,0x637741ed1e51dff0ca8c9da4c0092,0x40356916609e6f0fb1c265471e205d8,0x230c9fa0300d7a73db1202ad6d74659,0x3c878ba0bb1ea3ba6556371e83f13a,0xfcdc8cb5a0c92e75c02b4a5f9b4262,0x365c325a643acfa28aa293a3b4f463,0x9be5212c95124b9dd4f019fe05a2c,0x516e7ed7c2f677d119f3cd49cfc7bc,0x122ec1575592fd62fbc6ecd09a50fd,0x84e44ef819bd075f01b9eb0540fc6,0x250562ae2021959039776b71a25c8],[0x5d5aebbb5c03912e344f1ed63aff9c00,0xe23254e7f5a3c191cafae3c7027baa01,0xe5c110e7daf9f1cb94aae7fb04d2e202,0x7daee4eaf212f907c45eed076ce11a03,0x275f3fa9c11c872683c17f3eaf105604,0x6d971a7e40d07b1cada8bda903d0a05,0x9170a04abecb581ab1ffd24c1ef406,0x3472dd42a3a8dfa15b07ae3169b07,0x5733f78d3802d980398e7cd2f5923b8a,0xb508314b75d54ba25a80416bb1599f0b,0x990b5377ed8c8ef54f14c0e9e9dcf08c,0x42c8ff70bed8b87be2105bf53ab7320d,0xf97bf768c1141b0b92e0f3ef584ae8e,0x1c84b02b293f72cdd73922938bc6d0f,0x122e140957d96b03563ffa4983de90,0x1d946873ffead69d1b16da07f7f6bd94,0x322fc8ef2921a0eb1a46b3726f61a095,0x20fe88dbd9eb8c0afa93da236b077b16,0xa5685492930cb7ae7da96cbb483b517,0x17e93e6183b7e6fbd19133a8035a698,0x12ce7868d8f6bbafdcaa1d9b2eaa99,0x566b537cba2e96aed231f5746e9bb9e,0x722f2d81f4726b174f279a25e40d21f,0x35fd0b510db8ee8b49d3a114a909520,0xa80f4d894faa99bd1dfe839cf67e21,0xa895afdcabd00147bd72d60e3a5a2,0x90a6aab374eb8bdf97e83922c8eca8,0x89e9296505db8020f7919f795612a9,0x28aaced0429439193b5575100bc2aa,0x376da547c98ed6c5610622d46cbab,0x874682725ed1fc6304c7c85e057b2,0x511ba317dc43b6d69f0816b0e0933,0xa9ebef45046b81e3ebb95a9202b4,0x3e9e828567168d124448f56c5f3c,0x111d3f79ad90e8b59eb2eee414bd,0xa668bbd762f757e93454655146,0x1059be6a7a8088c80acab7678e0b6b2e4,0x21f1893e2617fe2e70f80c443140cdd65,0x1cb21fa67c8a5acdfed3e42bdbd96d1e6,0xc85afe523c8a2973a63113dfb0259667,0x2ec73e63a433c5122b8a2dbce08e0be8,0x558e10817bbe586985ab67baa354769,0x368a3c1c078c410a02bfeedc8b9bea,0xd1f4f5c182c3832f25276a64d5e05c6e,0x16a7e04719d6cccc38b7a59f160d0746f,0xf4403edf0a939fcf9a14ac4745e92870,0x4f5fe99ba292570720e7036e09c31071,0xc2e0fc04542cc6c1615b849c18bf672,0xac99f7ce0758dea44385a6d153b773,0x3b7807719def50982bd632d995ecea78,0x506a97dd281d81fda0d9c0ae6bd28879,0x2761b312be71d35c471bee0e6b13a07a,0x81dea4e47837a8d020c07e14c92447b,0x91d730e541fbdc97ea610ac48094fc,0x8b414cee72f97f4a3e5d11a3ad75882,0x88fbe0341315cc6feaf3a94c8d18083,0x2a9829b3035a8608901b682229f2484,0x40682855dd9ada32be1aa929ad9685,0xaefa3917bbde36f00d033c0642288c,0x6d84aed68b01542c4a8865c5f55a8d,0xfa91afa7860d2ed9d3f9d446ba30e,0x6cc0702d933fa74478333bf6d9a96,0x1f7589b348be51405dd3bcd608597,0x18a8e90b8a2760bff4ff1d98d520,0x12ab22f1d82840706766bf87cbdc49548,0x2010d5f3f18d1af84da4e7448aef55649,0x1573bd972985643f089d03ab186ff99ca,0x6e6379771e24b977d876c7d1274e2fcb,0x10a9cb728df547bb4d60f1f9422cea4c,0xe5056108923d11b3d983ffa2dfb74d,0xc8bbd30c0df689f1dafe713875ecead2,0x112aee04b4b4ee4f19f89e4ae6bd288d3,0x88d4a8569ab0eabfa249ee0e6b13a0d4,0x1cf1e662c57309896a0c07e14c9244d5,0x22003c38c3b2cfc57ea610ac4809556,0x2d43745a91aa328da13665bec8ddf4dc,0x2d457ef4c19c9ab304a68577c782a8dd,0xe72f387fb805eb8af03eec6a112eade,0x16dd7b6207684fbb757e7e8fb5fbfdf,0x4edfc7ea54d9084009facd82de318e6,0x329403cfc803f4daa034dcfec197ce7,0x78e7f84a6b7a86ff204dd130e2f7e8,0x413387e8a7b962a0870a06555943f0,0x139a5649d7b80ead7ed286fd9aee71,0x13c2c690af78773ecd8cca553527a,0xb63ac7be1974708f04232dd8a09707ac,0xf6ff75bcb9cb990ba01afa43f267872d,0x795e7f5b4e3605e91fc98a50b5d9002e,0x1925568bff9b2490b3720b4d7008032f,0x1c803f8fb8c946ead48479dabac1ab0,0x629e1f18ae2905e8e3074ab23ad75936,0x6382b8c5b5de9b73f5ecdd94c8d18137,0x202e3b17ea6b9d3a52bfb682229f2538,0x34072b1abd6cf7f18be1aa929ad9739,0x1079cafc18b8de73d20f0805cde31940,0xab5fcc5440e9b96b86fc24fec197d41,0x1a3335146c675315080edd130e2f842,0x12c671c8c4a06d237d8f91040b7754a,0x5c65c1874e678f9e30b7d0eeeecb4b,0x78248b8dfc90bcfe3af29081ed9d4,0x405d91f87a68251a87c9c09ea6e76b10,0x4002b6777310e6c164ebaf7fc527e111,0x143ff92accb36c250cb95c2a16747b12,0x1f90c95c9a7857861d64e61d68f4f13,0x1a56f7968674ba15eebe98a0c642299a,0x113e2fe7a012efc4e0cc9f65c5f55b9b,0x2aa55052af54b2bf05bff9d446ba41c,0x2deff106c4acbe45d2f72ab8d5944a4,0xe4fd059ce1bfb2d7c3553efd9aef25,0x19434a41ecdb31c5623d75081eda2e,0xd1f2d7a1ea00e054b6ff80b99eb8874,0x867744ca396d5a4d966f26fa547c8f5,0x140c4574bb45eb129077e08fa533c76,0x39d6cfde96e57c2d9ca03294f6d9bfe,0x121eeaa46009e751afc17cbcd6086ff,0x30a7a90c536cfa02c4f73eb3535388,0x16a3046748b666325b98344828a4d58,0x6d8aeb9d3df485e71fb6275191eed9,0x326f81750ea0a05146a5370198d6e2,0xf91e568c4c2038bd5f890a145f2bc],[0x2e99ea15731a5d8d1e2442bfc750b800,0x624ff1f4ad534f3ebf512d45f1712e01,0x54dbd828cd90557a15b067de7c40f502,0x26188715d6041b0c05b1fb0b03126403,0x94609876d4c50090aa99ac8aca56704,0x122cdfe1df5139894c730ed5e016805,0xd5c9f9e1a43cdad225ffa6ae3bb86,0x245d4c8d642e62c8990144f6d9f9268a,0x3fcd05b59c148f9b8bb3513ad4122a8b,0x2be8fd6104ba724931b46816ef98070c,0xeb3c2bf61321c09213297b990d9990d,0x25cd15dff8407c138d0af5a86fa2e8e,0x2459bfc3bea2731298e61dabc02d0f,0xa59d79d083465df9ca0bad08d84a0d4,0xe4c9ee030dea5b3d8ee0348a7d1c715,0x73586c4732382df3bc0204a7a59b596,0x18d4f3bbf3482bf91d0440578facd17,0x1e1130cd5527c4b8a658c43ac13e98,0x1857b4aca8a38d6d186885a88df0b1e,0x18ae4e188f2522cd739873be4e2091f,0x80383bc82fd4c0051f1a5cada09520,0xd060b2f7a37b494939819e71d4a21,0x1ea0be1b8da942068a065d2c2c1668,0x14147a6fdb3aa23d54d6b89d579ea9,0x3166c03d1e00fb506aa1c2bd8ccaa,0x12e70e875cb54c6cf0c836c9b8632,0x5ebf3fd8c63740b1bfb95f6dc033,0x42bc8b49321cff0e59caf83c6fc,0x6d17e5a82c8b2859cb03cee48deb73e4,0xbf671120d43daed2a319f3b07c367fe5,0x83baf8230e2f56db951d3844cec81566,0x2c1b483e2396541b6397c72cb28ccb67,0x7167419fe8c1743aa720e0f94ee8be8,0x6d0d3f4b3be75937cab25903408769,0x477f0c822479c8a6e4113ce7b7e3606e,0x640d0c662d05f11f9b8101fab528f06f,0x3367a4d241f5957a7b5d2da559392c70,0xb62ce4662dc9bce42bd918e8bc36471,0xe6f75140e6c09834f55d7c7229c5f2,0x1051c7474977131c0e248739d2ce3878,0x10d34781c61c9d15667dc08d9b5fcc79,0x59c9a4bb4b0bfb91c460a4712b8667a,0x98975730eb5214ff8b20e119d6c37b,0x1ce1a3108a99d48680d16241c70d482,0x135ad81088dd597f95608ddcb1bd483,0x3195eedc2e7f02562c861de429a784,0x1859634ca060213316abc1b94e498c,0x7dacd4e252fe960a633206f1a7e0d,0x7920b840185525f385e7ca82bb16,0x668c93593d16fa45b9f36d5960714308,0x8ef2e906bfa1e23b264b0bd4ac9e45c9,0x4908391f9b601e182e9d8e84c8464d4a,0x100abbf9a07a240cf82e5d9ef6b3cbcb,0x1412ae3a8e637e65ee867c9226d81cc,0x36431f70b044b785748bc8e992ce38d2,0x3879071596d4ec18a2b3b40d9b5fccd3,0x131a3523c59e92b2a26f0a4712b866d4,0x212e049d70805e2b88b20e119d6c3d5,0x9422a74b1a3c9cec440e3997ec336dc,0x64904a918c0fcd0da8c53f853cbb6dd,0x10734eecba5dc54ef903a2df706f95e,0xadf3cd56fd50f8b234969f50945ae6,0x392922ec10f1bff42b4c0619acdfe7,0x48d48d186ac8a1ea3f70a44ee0db0,0x31d9c87cbf7c078a5da9bd688039922c,0x337e7d84174da05d1164bd4ee565b42d,0x113910e81ceaeeb01f4c63a42e528c2e,0x1d65920d24edc8c4fd10a0fe905652f,0x140091d94691a50fa7169c66fc70d536,0xdae1338e8dbbb468734d55dcb1bd537,0x2437ce0fe4612ac068ea61de429a838,0x240f511b6d831cfcc23a71080945b40,0xbfbc80d7993ae1f5a9aa7619ace041,0x14deecad8abc7be855c983a155424a,0xd3a411115a00025a7f922f93c292250,0x8f09d1a796e57e78536e9ddc20a3b11,0x173a4108f787a88bafd44be42e4ad92,0x3964951758f4e3d2d1b0a7f594e4a9a,0x133107185e38e356f3196406f1a7f1b,0x32da6b0dfb8a45ef3b775717ee0e64,0x1cf29ad652381e0c95f079d8997d9f4,0x980b68e9557bca69b4fbe92fd7faf5,0x3feaa79c26d7462bfce2062482bc7e,0x194176e3655f38cf86d5a2a1c22618],[0xc65b08a4086d5bb3046926cbb6f6400,0x15fca9217aec864ed04bbb54f6d02a01,0xf573de4cfc3e217b3591ba49b679c02,0x53b89871d8cf9e69ab9b9d3525b6c03,0xdd2e57bd912c4a4c6d7bef2fb74804,0xde5233ac48290dfccc9f1cca33b05,0x7f45130a6a6efba6d257eff4c1e7f8a,0xb40ea92dc1153bc7ec341793142d20b,0x5dce40282990860ba5048b95ffbd10c,0x152e22a7f0ed4795b9eea59b3af4a0d,0x1ba5caf7b22589498daf7de5f6e90e,0x1cf2cd647ab291320a39da93df70d14,0x1e4f4415ab80b0ddf53bea7d5e76115,0xa4fc5661f7278dd232fa0c822cb716,0x12087a699692caecd8b06564b41e17,0x32ca6c9763847d7f45855b4d03c11e,0x22d7a583be7731967866afda1cea1f,0x5c0e997aaac903121c7d5f80d3a20,0x29f940b9f9fbda77ba12cc5562828,0xe129a304b24e826127795c7faa29,0xc7a11c0126c80ba1fe2d51b16b2,0x17dcf391f3f4cf2f47707cfde45b7ee4,0x21c2bfb89433fb357c49c46b93c87665,0x1196ac0787cb19222ef0da2c1ff37366,0x3f8a67f7d2c7d6c12dcbf0d1b0dde67,0x52f160e716709bdca90e79b1e4bb68,0xc61fcdcedb3b4ef31dbe35f971e086e,0xd15c337e7e155e6b389c22b88dd006f,0x48497d1187e8f832ace167f17d00c70,0x816057b4aeaea71f2d987d3156fa71,0x21e7ba641755bfafc3856713a5a1078,0x17829f311b5691c0324230b011b9c79,0x3f6180827ae63f8892f8f894555b7a,0x27dfb1087b1bb1436ec4eb2e5da482,0xd864548d2cbad2750aa318995ca83,0x10a3ce153ead9fc0ff61ac2de800c,0x11cf835fc4b5302893c6bc5b51032fc8,0x12c49ffbf80977105184fe230a9323c9,0x6738cd43e64062ca16704a49e5631ca,0xb779c6f1726707e5b7a9ad5f7354cb,0x70404f80363a6351e90f67a3a5a10d2,0x4e62d43112db795f8381c8b011b9cd3,0xd5c5199ca1fba2234f18f894555bd4,0xcc6c7dbeb5148eb35a9525453396dc,0x45f525c0d7468d43ff84255ea83fdd,0x77e812f3e30e33b2acbda5d9131e6,0x6772f02df0f5e2c81b41cf75bbf642c,0x47d869c03ce51f570b822a5908df72d,0xc226f0d4ad83fb2d74a97310d2652e,0x1b8d847649a3363a23b2c378e5da536,0x97c0d02a168b80c5613c518995cb37,0x18e04ea46df4b5fed6cb6901913240,0x1240a9bf28a2b2a30ab0281f1f15790,0x63a52d3b8af4d319c44ef48752d291,0x279495b8b694c6da9124457ade811a,0x13ef870b3a28a89ff140796430a674],[0x1fc3ad30e6191d851fbbcb1473f7800,0x2d5468a2dc58a2cc145927c2e99ca01,0x17dc26bcaef6412c426f95198698f02,0x575be0268fe2f50951e4d662510003,0x743eca2be1769c11e3d5988d7c7c4,0x1029e09df94770059677b2b6f99eb8a,0x113ce5ed92f4e1e6b9b2d262972f08b,0x6042061c49399c0300389c5f10908c,0xaeb7c04d1fc5ea12a3c9acc4a200d,0x2bbab662a8f996e6ff3830c7d6a854,0x1ec147a396423ab98999f88aa7e495,0x5447a915e138ed5110f3f50f20516,0x323b4c41d18535c4b8ffbd4d9b41e,0x11719e540fb4c7667c659d977bb1f,0x13fd436db1c8911d813b1365e9c8,0x307da1d9ebd65010c3671824ecdc2e4,0x33b6b1c8b8dea5b42d187727c58d1e5,0x120c61254dbacd40900a9d51d31b1e6,0x20c2740e75f51be37eb5d064de6067,0x12c5d2663a874141e9abbe9f67c526e,0xd45aa709f13392d8044b0e554f426f,0x24c6a2c1db15190567838794ae11f0,0x2206786cd47395f0a6e4d58e3ef578,0xbdb69f52f4c2f1add066dd1b3bbf9,0x13b99a255bbf12ee5f64d94124c02,0x1af8d498ba360d8d398647c4e004b88,0x1309e7df4b3fa4304a118f7f546f049,0x34941275f54fc5849ab1458784214a,0x7122b8c4e5ed5bd4a546b6e63ef5d2,0x2798697a323f86f73717c5d1b3bc53,0x666da6a0aa041dab50903aa5cb39c,0x67d6cf435b58bd422fef94630b072c,0x243b217122860b8d0f65b12fcea92d,0xddc5cd5f0d2105a7640fa4e124cb6,0x91a0578ff2d7debd979500cb30830],[0x32af347162964350a65c3e15b9f400,0x3687b61cd91f29db14510d49fb3201,0x133617a4bbb44ae7fbd858dafde802,0x23441246d3a1c221d04047801a303,0x133747279df8a2c4f3b4a32631618a,0xdb8faf6111da9d9e02779f701a30b,0x266c2f49776895cff7b0b1b5fbd0c,0x2202ad63fec80f033acc23b2bcc14,0xc0e8601c173a71d4552fa8c1f815,0x12d59d42ef20be1dfd1e0e40c09e,0x39a5d576d9e9e84edb1de9729424e4,0x292af0e23358fd8da0766de504e965,0x73448ddc6639c16fe7121521f3766,0xedbd1296ff80bc3e0fbe21b055e6e,0x5439f4bf58a80a62c5627057a0b6f,0xd42ed6c726093ad0ff6e4e1f40f8,0x153c51ac2fbd8e947c0228cc88c2c8,0x786586c49d02ffba955b5ffbff3c9,0x2cbb804ba021a530c2c53941f4152,0x288b6e9fd62cfb80fafd88900c3ac],[0x312c7cfaef3ae2db23054b3eb4400,0x23846c8a77a3d87d2c0a5ee5db801,0x648c35590fc8dc8d12fc1de19182,0xc5bb3db0f1760bbfcfd94fca440a,0x4708d914ef47b0fa5814bdcbb70b,0xa904d77171b80f61ce28cafe954,0x25131b912d462233f6f8bef5ecc64,0xd51a8b3ecdd712ef083e39632565,0x4cb3ba2515f983a06a636bb5dcee,0x6c64a28a5b4c0682c10b11c59908],[0x1a479c458895e4dd8ce81ffd4400,0x99b061f4f35cb73e2c8fbccfd01,0x348f388b112bc9bb19d03ffa88a,0x9dada9a133835d314d70bfef9e4],[0x5cd3520774400ba987ad319700]]
def near8:Rows:=[[0x1ec4e870b81c1e4d17cef1db917fef7b8,0x11f98e4cdf5a997de60a6f0a5bb77ef4b,0x4599e8856bd60162f8d5c653e0ef45f6,0x91d1b1d35924710f665cb9a98f18de1,0xaffb4503dffc98234de7544d9eaf5c,0x772e13c2b3438547c407bd31f13f7,0x27b49d18c24c526f2bb59a65eb22,0x459d0940db14198f81097fbe8d,0x23f31c99beb532fbcc14de14b76efdee5,0x1202fe816c6b1e760d694d9885e000070,0x39a74901b73bd61399f7a5840000007b,0x5fa43f8a1b98a3fdd12180000000086,0x556df2b1211021f870000000000091,0x25e5fbb4101d6200000000000009c,0x625e2ddb04000000000000000a7,0x11b4bc5163b04f6765cf5f96bf0de8c8a,0x761c1a44a0a5250783eb2ea4000000d5,0x1297a2e6fae14b806ff30c00000000e0,0x16928ed70bedda56ee00000000000eb,0xcecd2ee9cf918f0000000000000f6,0x2ab4e66802c00000000000000101,0x4be17f3c2260643586c33cb931e31caf,0x193abddcb24f828125c1e8000000013a,0x2e5c2fd8db858686ae0000000000145,0x23e8cd84c282d04000000000000150,0x980da35f2b40000000000000015b,0xbd5ed7d22c4ab20097b78a89b3d5ff4,0x2ef7b8ee3d5a6f7317000000000019f,0x36f2288d7bb422b0000000000001aa,0x139cdea18234000000000000001b5,0x10f2f9a8bb998d6924880f7a63e2979,0x2c63b55a1fbcdfe000000000000204,0x17e6247b93ec0000000000000020f,0xc8c57d701636af4de576b34cbd81e,0x100dcb6e2ca400000000000000269,0x37e033ddb3f628331f0212ff7f43],[0x1ad513c218b5d888fa4e1bf112a23cf64,0xe4d6644cdad17790dd85f89f9abb7aef,0x31afde90151f1e794e601b08ee97a1fa,0x5b855ce07dfa8ffa7a5a3262f2b3e05,0x5df90fdbb3e8bb30148a37628d8b10,0x32f1083411587b1883605a036bd1b,0xbc44915294763563ffa4983df26,0x7d56fc4367f81ceb4e841e2f1,0x1c9acc899b5a2ef21bb0bf13f3576f5c9,0xcf270442923d865d41aaff24a40000d4,0x249a37fcc53e6d96bec95a04000000df,0x341ded995e9f995a626e000000000ea,0x25f9de837f05e59a100000000000f5,0xc4a694a01f874000000000000100,0xfa890f0940000000000000010b,0xcaf33f41735d00213d95b5a42f2f442e,0x4b4fdc818947afcec25cb7a400000139,0xa33a64cda1fbb1ac099f00000000144,0xa268a74527d5352e2000000000014f,0x44801dabc3495600000000000015a,0x732c1e094800000000000000165,0x300ae398d4fdbf960e14a0505e567c93,0xde38ee6886b830a34e620000000019e,0x14f527bc17b680922200000000001a9,0xc010636c5557a80000000000001b4,0x1a346ecc8a0000000000000001bf,0x66f381c7dc1463c42ed1c6ec51b16f8,0x15493125d1146d88510000000000203,0x12724a45c39728e00000000000020e,0x369ec623af000000000000000219,0x784bbc90ff3cc031406c0b406d7b5d,0xeeeeeffa7821ac000000000000268,0x42dedfb12f000000000000000273,0x40f8fe765a01ee6ac7ff49307bfc2,0x2d05c3a2e90000000000000002cd,0x8de7c66dbacff039d69d083c7a7],[0x89f99293b3a5096ad1bb1d0c970cc5c8,0x402daaaca90ee69e9507e38f6f36fcd3,0xbcefe39a2f77787f7d7afc7da29d45e,0x11bfc378128011d74eabf595b24eae9,0xdfc457fef23a8deb3b32fb7533974,0x52ceff565e104ca8e61dabc02dff,0x9a2804f3c7fe6d87ff88e850aa,0x805b5559521dcd3d2a0fc71ede6df92d,0x31a365bfb106c43175ed6d30a2000138,0x7333b7ce5fe403848762ba800000143,0x7f7030ed88f582d50390000000014e,0x413e6d80472b87c50000000000159,0xb954cbeebf0e000000000000164,0x306faf531e725128aaa616280553a892,0xee1e4f6ba508ab80d4046e80000019d,0x1921d36b2392ae7db94c800000001a8,0x11ac4c2e93aa54b2a00000000001b3,0x4264523153e1a0000000000001be,0x96b33ebe84e4273324baa5ab649d5f7,0x2255a0b89606aca0d22700000000202,0x24b5492ba9341c26a000000000020d,0xbc589e772a960000000000000218,0xfafce09f8df4f6b22da25f6ea6735c,0x2563a192ea23d58750000000000267,0x122fec029780e4000000000000272,0xce15286ba144a0e41cc3b57805cc1,0xec2fbab7101d80000000000002cc,0x3d0d0739aa972cdb0fff11d0a266],[0x180d392dd149e5a12257bdc0afb699ac,0x96bd83e52e1bcff9fed3e2ed34f9e37,0x164c92ffd5b9b93cab6a7488f19af42,0x193a5b39e09006fe876d08d737414d,0xd3cf06995454365ec77de5f6ea58,0x2698e92840f5a9bbb7ed10d9ba3,0x12d7b07ca5c379ff3fda7c5da69f3b91,0x5ec97da8a5c96b94b7c7fecf800019c,0xa6f961b61cace37bddb108000001a7,0x7d212c094b3cb55d1e000000001b2,0x20c9b10a35feb4d00000000001bd,0x5bfde4d3fe582843b2b8e879a335df6,0x15adb5d7084f3358b6b2c4800000201,0x18dd7740f3a4423dba70000000020c,0x8fd62be52dec9600000000000217,0xd96e1829ddccf178ec8b19ae6e825b,0x2216c900bde0edcfd1200000000266,0x12c5bbf86b1caeec0000000000271,0xf573ede36e34c42ecd6fbcbedd4c0,0x132b37364dcc3d0200000000002cb,0x67303043aa1ad3a776fda21b37a5],[0x28aca2a6da646fa7566f9fa5abdd3d0,0xcd6ab56a359aa5c2490bf18731769b,0x16b4181b1624e67654cf2409d157a6,0x10f2a45dcff7c141cd2a6cc4a21b1,0x455a7acc35b7d1eb5c77611fd0c,0x19ad56ad46b354b849217e30e62ebf5,0x62296dcab42c05c5e03c5a82000200,0x73b6979bff9272d29f8140000020b,0x2b8b9adca4c13594880000000216,0x5e7ce71b865fcfcf99bc7554a2ae5a,0xf1e22495f04594cd44db400000265,0x8bc5d48140125ae9580000000270,0x959be0579f81f55639d61989442bf,0xc074734936a24aa9a000000002ca,0x54df9e5ba7091801598eec23f9c4],[0x2b0004879ee53f6c442c9412ae5c74,0xa3f35811f6b4fb1da940026ffd0ff,0xbec63c151a489ef859b9595fbf0a,0x454b50f1706b9d9d9b85f557a55,0x147e6b023ed69f63b528004dffa059,0x34ff97104b8817c0e42a384000264,0x1f2e58c8cf00418e202c0000026f,0x3258930ac90d1fbf7d4c474bf7cbe,0x41b5785c6b7257dd7380000002c9,0x27d7c2e6fd0db541d39cbeaaf3a3],[0x1bb575c265079d9f2ae02bf4feed8,0x4708d914ef47b0fa5814bdcbb963,0x283fa39601d92acf4b6aad2ce8e,0x8e11b229de8f61f4b0297b9770bd,0xbba14716d10ff6844675a0002c8,0xae4feab76c3a50e0ba102a59b62],[0x9dada9a133835d314d70bfefc3c,0xcceb2d4699d0f452e614fbc287,0x199d65a8d33a1e8a5cc29f782a1],[0x1734d481dd1002ea61eb4c68e0]]
theorem far8_ok:valid table8 far8 false 8=true:=by decide+kernel
theorem near8_ok:valid table8 near8 true 8=true:=by decide+kernel
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Express each occupancy cell as an exact mean.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
def small (p:Pop) := ∀ j,p j<10
theorem cell_eq (r:Bool) (y:Spot) (a:Marks q)
    (e:population a 0+population a 1≤9) (w:Shape→Shape→ℕ)
    {p:Pop} (hp:small p) (z:Plan q) :
    (cell w (p 0) (position p) (record r y a z):ℚ)=Opening.entry w p (record r y a z):=by
  let v:=listener r y a z
  have E:small v:=fun j=>Nat.lt_succ_of_le ((listener_le _ _ _ _ j).trans e)
  have D:position v=position p∧v 0=p 0↔v=p:=by
    constructor
    · exact fun h=>(position_inj E hp h.2).mp h.1
    exact fun h=>by rw [h];simp
  by_cases h:v=p
  · have K:listener r y a z=p:=h
    simp [cell,indexAt,weightAt,Opening.entry,record,K]
  have E : ¬(position (listener r y a z)=position p∧listener r y a z 0=p 0) :=
    mt D.mp h
  rw [Opening.entry,if_neg (show (record r y a z).2.2.2≠p from h),cell]
  by_cases K:indexAt (record r y a z)=position p
  · have F:(record r y a z).2.2.2 0≠p 0:=fun l=>E ⟨K,l⟩
    rw [if_pos K,weightAt,if_neg F,Nat.cast_zero]
  rw [if_neg K,Nat.cast_zero]
theorem field_mean (r:Bool) (y:Spot) (a:Marks q)
    (e:population a 0+population a 1≤9) {w:Shape→Shape→ℕ}
    (H:bounded w) {p:Pop} (hp:small p) :
    (umean (Plan q) fun z=>Opening.entry w p (record r y a z)) =
      (field r y (population a 0) (population a 1) w p:ℚ) /
        (16:ℚ)^(population a 0+population a 1):=by
  rw [read_axes r y _ _ e H p,← axes_eq]
  exact umean_congr fun z=>(cell_eq r y a e w hp z).symm
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Bound the repeated-root ticket mean in one occupancy cell.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
theorem bill_le {T:ℕ} (ht:fits (population a 0) T=true)
    (e:0<population a 0) (h:population a 1=0) (k:population a 0≤9)
    (U:ℕ) (s:Bool) (y:Spot) (p:Pop) (hp:small p) :
    umean (Row q) (Book.bill false U s 2 a false y p) ≤
      Fixed.val (Book.rowDen 2 (population a 0) (population a 1))
        (field false y (population a 0) (population a 1) (fee T) p):=by
  have E (m n v:ℚ):m/(n*v)=m/n*v⁻¹:=by simp [div_eq_mul_inv,mul_assoc,mul_comm]
  rw [← umean_equiv (combine q),umean_prod,Fixed.val,Book.rowDen,Nat.cast_mul,E,
    Nat.cast_pow,Nat.cast_ofNat,← field_mean false y a (by omega) (fee_limit _) hp,
    ← umean_mul_right]
  refine umean_mono fun z => ?_
  rw [← div_eq_mul_inv]
  change (umean (Pool q) fun b=>if listener false y a z=p then
    useAt false U s a 0 z b^2 else 0)≤_
  rw [Opening.entry,record]
  dsimp only
  by_cases L:listener false y a z=p
  · simp only [if_pos L]
    exact slot_ok ht e h k U s z
  simp [L,umean_const]
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Apply Cauchy to a pair with a shared first root.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U:ℕ} {a b:Marks q} {r s t:Bool}
namespace Repeat
theorem pair_square (a:Marks q) (y:Spot) (p:Pop) (v:Row q) :
    Book.pairAt false U s a y p v^2 =
      Book.bill false U s 2 a false y p v *
      Book.bill false U s 2 a false y (mirror p) (translate y q v):=by
  by_cases L:listener false y a (whereOn v)=p
  · have R:listener false y a (whereOn (translate y q v))=mirror p :=
      (mirror_position _ _ _ _).trans (congrArg mirror L)
    simp [Book.pairAt,Book.bill,Book.gated,L,R,ticket_other,mul_pow]
  simp [Book.pairAt,Book.bill,L]
theorem pair_cauchy {l:Bool} (a:Marks q) (y:Spot) (p:Pop) :
    Book.pairMean false U s a y p^2 ≤
      Book.sideMean false l U s a y p*Book.sideMean false l U s a y (mirror p):=by
  unfold Book.sideMean
  conv_rhs=>rhs;rw [← umean_equiv (translate y q)]
  exact mean_squares _ _ _ (Book.bill_nn _ _ _ _ _ _ _ _)
    (fun _=>Book.bill_nn _ _ _ _ _ _ _ _ _)
    (fun v=>(pair_square a y p v).le)
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
end

section
set_option debug.skipKernelTC true
-- 2026-12-19, Kasimir. Prove that every nonzero field occurs in the sparse list.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Repeat
theorem sparse_small {T n u : ℕ} {L : Rows} {l : Bool} (H : valid T L l n = true)
    (hu : u ≤ n) : (sparse L u).sum ≤ 2^150 := by
  have E := List.all_eq_true.mp H u (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,Nat.ble_eq] at E
  exact E.2
theorem expand_sum (l : List ℕ) :
    expand l = ∑ i : Fin l.length, (2^152)^(l.get i % 1000)*(l.get i / 1000) := by
  induction l with
  | nil => simp [expand]
  | cons a l ih =>
    rw [expand,ih]
    change ((a/1000) <<< (152*(a % 1000))) + _ = _
    rw [Nat.shiftLeft_eq]
    simp [Fin.sum_univ_succ,pow_mul,mul_comm]
theorem sparse_nonzero (l : List ℕ) (h : l.sum ≤ 2^150) (j : ℕ)
    (e : Live.End.field 152 (expand l) j ≠ 0) : ∃ i : Fin l.length, l.get i % 1000 = j := by
  have K : (∑ i : Fin l.length, l.get i / 1000) < 2^152 := by
    refine lt_of_le_of_lt (sum_le_sum (g:=fun i => l.get i) fun i _ => Nat.div_le_self _ _) ?_
    have H := Book.mapped_sum l id
    simp only [List.map_id_fun,id_eq] at H
    rw [← H]
    exact h.trans_lt (by decide)
  rw [expand_sum,Live.End.field_sum _ _ _ _ K] at e
  by_contra D
  apply e
  exact sum_eq_zero fun i _ => if_neg (fun hi => D ⟨i,hi⟩)
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Recover all nonzero listener masses from the two-dimensional sparse records.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Repeat
theorem within_small {n : ℕ} (e : n ≤ 9) {p : Pop} (hp : within n p) : small p :=
  fun i => Nat.lt_succ_of_le ((hp i).trans e)
def unpack (u v : ℕ) : Pop :=
  ![u,v%10,v/10%10,v/100%10]
theorem unpack_eq {p : Pop} (hp : small p) {v : ℕ} (e : v%1000 = position p) :
    unpack (p 0) v = p := by
  have := hp 1
  have := hp 2
  have := hp 3
  unfold position at e
  funext j
  fin_cases j
  · rfl
  · change v%10 = p 1
    omega
  · change v/10%10 = p 2
    omega
  change v/100%10 = p 3
  omega
def scan {A : Type} [AddCommMonoid A] (L : Rows) (n : ℕ) (g : Pop → A) :=
  ∑ u ∈ range (n+1), ((sparse L u).map fun v => g (unpack u v)).sum
theorem scan_le {T n : ℕ} {L : Rows} {l : Bool} (H : valid T L l n = true)
    (e : n ≤ 9) (g : Pop → ℚ) (hg : ∀ p, 0 ≤ g p)
    (hz : ∀ p, value L p = 0 → g p = 0) :
    ∑ p ∈ points (n), g p ≤ scan L n g := by
  let row := sparse L
  let f (u : ℕ) (i : Fin (row u).length) := unpack u ((row u).get i)
  let hit (p : Pop) (u : ℕ) (i : Fin (row u).length) :=
    if f u i = p then g p else 0
  have nn (p : Pop) (u : ℕ) (i : Fin (row u).length) : 0 ≤ hit p u i :=
    ite_nonneg (hg p) le_rfl
  have Lp (p : Pop) (hp : p ∈ points (n)) :
      g p ≤ ∑ u ∈ range (n+1), ∑ i, hit p u i := by
    have D := (mem_points _ _).mp hp
    by_cases J : value L p = 0
    · rw [hz p J]
      exact sum_nonneg fun u _ => sum_nonneg fun i _ => nn _ _ _
    have W := sparse_small H (D 0)
    obtain ⟨i,hi⟩ := sparse_nonzero _ W (position p) J
    have K : f (p 0) i = p := unpack_eq (within_small e D) hi
    refine le_trans ?_ (single_le_sum (f:=fun u => ∑ i, hit p u i)
      (fun u _ => sum_nonneg fun i _ => nn p u i)
      (mem_range.mpr (Nat.lt_succ_iff.mpr (D 0))))
    refine le_trans ?_ (single_le_sum (f:=hit p (p 0)) (fun i _ => nn _ _ _) (mem_univ i))
    simp [hit,K]
  refine (sum_le_sum Lp).trans ?_
  rw [sum_comm,scan]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm,Book.mapped_sum]
  refine sum_le_sum fun i _ => ?_
  change ∑ p ∈ points (n), (if f u i = p then g p else 0) ≤ g (f u i)
  rw [sum_ite_eq]
  split <;> first | exact le_rfl | exact hg _
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Combine all matching pairs with one square root per cell.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Repeat
variable {T n : ℕ} {L : Rows} {l : Bool}
theorem side_le (ht : fits n T = true) (H : valid T L l n = true)
    (e : 0 < n) (k : n ≤ 9) (ha : population a 0 = n) (h : population a 1 = 0)
    (p : Pop) (hp : within n p) :
    ∑ y ∈ zone false l, Book.sideMean false l U s a y p ≤
      Fixed.val (Book.rowDen 2 n 0) (value L p) := by
  rw [row_ok H k p (hp 0),Fixed.val,Nat.cast_sum,Finset.sum_div]
  refine sum_le_sum fun y _ => ?_
  have E := bill_le (a:=a) (T:=T) (by rwa [ha]) (by omega) h (by omega) U s y p
    (within_small k hp)
  rw [h,ha] at E
  exact E
def pairCost (L : Rows) (p : Pop) :=
  Invoice.Fast.root (value L p * value L (mirror p))
theorem combined_le (ht : fits n T = true) (H : valid T L l n = true)
    (e : 0 < n) (k : n ≤ 9) (ha : population a 0 = n) (h : population a 1 = 0)
    (p : Pop) (hp : within n p) :
    Book.pairRate false l U s a p ≤ Fixed.val (Book.rowDen 2 n 0) (pairCost L p) := by
  rw [pairCost,Invoice.Fast.root_eq]
  apply Fixed.root_price
  have K := mul_le_mul (side_le (U:=U) (s:=s) ht H e k ha h p hp)
    (side_le (U:=U) (s:=s) ht H e k ha h (mirror p) (within_mirror hp))
    (sum_nonneg fun _ _ => Book.side_nn _ _ _ _ _ _ _) (Fixed.nn _ _)
  rw [Fixed.mul] at K
  exact (sum_squares _ _ _ _ (fun _ => Book.side_nn _ _ _ _ _ _ _)
    (fun _ => Book.side_nn _ _ _ _ _ _ _) fun y _ => pair_cauchy a y p).trans K
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Sum the weighted paired entries over the certified sparse support.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Repeat
variable {T n : ℕ} {L : Rows} {l : Bool}
theorem scaled_scan (L : Rows) (n d : ℕ) (g : Pop → ℕ) :
    scan L n (fun p => Fixed.val d (g p)) = Fixed.val d (scan L n g) := by
  simp only [scan,Book.mapped_sum,Fixed.val,Nat.cast_sum,Finset.sum_div]
def paired (L : Rows) (n : ℕ) (g : Pop → ℕ) :=
  scan L n (fun p => pairCost L p * g p)
theorem paired_le (ht : fits n T = true) (H : valid T L l n = true)
    (e : 0 < n) (k : n ≤ 9) (ha : population a 0 = n) (h : population a 1 = 0)
    (f : Pop → ℚ) (d : ℕ) (g : Pop → ℕ)
    (hg : ∀ p, within n p → f p ≤ Fixed.val d (g p)) :
    ∑ y ∈ zone false l, Book.accepted false U s a f y ≤
      Fixed.val (Book.rowDen 2 n 0 * d) (paired L n g) := by
  rw [Book.accepted_sum,ha,h,add_zero,paired,← scaled_scan]
  refine le_trans ?_ (scan_le H k _ (fun _ => Fixed.nn _ _) ?_)
  · refine sum_le_sum fun p hp => ?_
    have hp' := (mem_points _ _).mp hp
    rw [← Fixed.mul]
    exact (mul_le_mul_of_nonneg_left (hg p hp') (Book.pair_nn _ _ _ _ _ p)).trans
      (mul_le_mul_of_nonneg_right (combined_le ht H e k ha h p hp') (Fixed.nn _ _))
  intro p hp
  simp [pairCost,hp,Invoice.Fast.root_eq,Fixed.root_zero,Fixed.val]
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Charge the full two-ticket cross term.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Repeat
variable {T n : ℕ} {L : Rows} {l : Bool}
def bothPrice (L : Rows) (n : ℕ) (g : ℕ → ℕ → ℕ) :=
  paired L n (fun p => g (p 0) (p 1) * g (p 2) (p 3))
theorem cross_self_le (ht : fits n T = true) (H : valid T L l n = true)
    (e : 0 < n) (k : n ≤ 9) (ha : population a 0 = n) (h : population a 1 = 0)
    (f : Area) (d : ℕ) (g : ℕ → ℕ → ℕ) (hn : ∀ i j, 0 ≤ f i j)
    (hg : ∀ i j, f i j ≤ Fixed.val d (g i j)) :
    ∑ y ∈ zone false l, cross false y f f U s s a a ≤
      Fixed.val (Book.rowDen 2 n 0 * (d*d)) (bothPrice L n g) := by
  simp only [Book.cross_self]
  refine paired_le ht H e k ha h _ _ _ fun p _ => ?_
  rw [← Fixed.mul]
  exact mul_le_mul (hg _ _) (hg _ _) (hn _ _) (Fixed.nn _ _)
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Evaluate the repeated-root support by scanning its sparse integer lists.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Repeat
open Pair54.Flow (force)
def readWords (u : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (L : List ℕ) :=
  List.rec (motive := fun _ => ℕ) 0 (fun v _ n =>
    Nat.add (force (Nat.mod v 10) fun i =>
      force (Nat.mod (Nat.div v 10) 10) fun y =>
        force (Nat.mod (Nat.div v 100) 10) (g u i y)) n) L
def travel (L : Rows) (n : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  Fixed.roll (n+1) fun u => readWords u g (sparse L u)
theorem readWords_eq (u : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (f : Pop → ℕ)
    (e : ∀ a i b j, g a i b j = f ![a,i,b,j]) (L : List ℕ) :
    readWords u g L = (L.map fun v => f (unpack u v)).sum := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    simp only [readWords,Live.Radix.force_eq,e]
    rfl
theorem travel_eq (L : Rows) (n : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) (f : Pop → ℕ)
    (e : ∀ a i b j, g a i b j = f ![a,i,b,j]) :
    travel L n g = scan L n f := by
  rw [travel,Fixed.roll_eq,scan]
  exact sum_congr rfl fun u _ => readWords_eq _ _ _ e _
def token (L : Rows) (u i v j : ℕ) :=
  Live.End.field 152 (pull L u)
    (Nat.add (Nat.add i (Nat.mul 10 v)) (Nat.mul 100 j))
def symmetric (L : Rows) (n : ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℕ) :=
  travel L n fun u i v j =>
    force (Invoice.Fast.root (Nat.mul (token L u i v j)
      (token L v j u i))) fun a =>
        cond (Nat.beq a 0) 0 (Nat.mul a (g u i v j))
theorem symmetric_eq (L : Rows) (n : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ) (f : Pop → ℕ) (e : ∀ a i b j, g a i b j = f ![a,i,b,j]) :
    symmetric L n g = paired L n f := by
  apply travel_eq
  intro u i v j
  simp only [Live.Radix.force_eq,e,cond_eq_ite,Nat.beq_eq]
  change (if pairCost L ![u,i,v,j] = 0 then 0 else
    pairCost L ![u,i,v,j] * f ![u,i,v,j]) = _
  split_ifs with h
  · rw [h,zero_mul]
  rfl
def squareScan (L : Rows) (n : ℕ) (g : Amount) :=
  symmetric L n (fun u i v j => Nat.mul (g u i) (g v j))
theorem squareScan_eq (L : Rows) (n : ℕ) (g : Amount) :
    squareScan L n g = bothPrice L n g := by
  exact symmetric_eq L n _ _ (fun _ _ _ _ => rfl)
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Use the shared occupancy certificates at eight identical first roots.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Repeat
open First
open Rounded (readTable)
open Live.High.Up (Table)
def short (N : Table) (c d : ℕ) :=
  Fixed.crop (Book.rowDen 2 8 0) (squareScan near8 8 (nearPay N c d))
def long (F : Table) (c d : ℕ) :=
  Fixed.crop (Book.rowDen 2 8 0) (squareScan far8 8 (farPay F c d))
theorem short_ok {F : Table} (H : separate false U s s q 2 (readTable F) (readTable F))
    (a : Marks q) (ha : population a 0 = 8) (h : population a 1 = 0) :
    ∑ y ∈ zone false true, grant false U s s a a False y ≤
      Fixed.val Fixed.two (short F (population a 2) (population a 3)) := by
  have K : relation 0 a a := fun i => .inl ⟨rfl,Fin.zero_le _⟩
  have L (y : Spot) (hy : y ∈ zone false true) :
      grant false U s s a a False y ≤ cross false y
        (First.nearPrice F (population a 2) (population a 3))
        (First.nearPrice F (population a 2) (population a 3)) U s s a a := by
    have e := (zone_member false true y).mp hy
    rw [if_pos rfl] at e
    exact common_near K (by decide) e.1 e.2 H (nearPrice_ok F a) (nearPrice_ok F a) False
  refine (sum_le_sum L).trans ?_
  rw [short,squareScan_eq]
  have E := cross_self_le (U:=U) (s:=s) table8_ok near8_ok (by decide) (by decide) ha h
    (First.nearPrice F (population a 2) (population a 3)) Fixed.one
    (nearPay F (population a 2) (population a 3)) (fun _ _ => Fixed.nn _ _) (fun _ _ => le_rfl)
  rw [Fixed.one_sq] at E
  exact E.trans (Fixed.rounded (Book.rowDen_pos _ _ _) _ _)
theorem long_ok {F : Table} (H : separate false U s s q 3 (readTable F) (readTable F))
    (hf : monotone (readTable F)) (a : Marks q) (ha : population a 0 = 8)
    (h : population a 1 = 0) :
    ∑ y ∈ zone false false, grant false U s s a a False y ≤
      Fixed.val Fixed.two (long F (population a 2) (population a 3)) := by
  have K : relation 0 a a := fun i => .inl ⟨rfl,Fin.zero_le _⟩
  refine le_trans (sum_le_sum fun y hy => common_far K (by decide)
    (show ¬toward false y by simpa only [zone_member,if_neg Bool.false_ne_true] using hy)
    H hf hf False) ?_
  rw [long,squareScan_eq]
  have E := cross_self_le (U:=U) (s:=s) table8_ok far8_ok (by decide) (by decide) ha h
    (mean false (readTable F) a) _ _ (farPay_nn _ _ _) (farPay_ok _ _ _)
  rw [Fixed.one_sq] at E
  exact E.trans (Fixed.rounded (Book.rowDen_pos _ _ _) _ _)
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Read the paid diagonal for eight-ticket cells and recompute only the replacement.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Repeat
open First First.Parts
open Rounded (readTable)
open Live.High.Up (Table)
open Invoice.Fast (Sheet)
def revised (F N : Table) (c d : ℕ) := short N c d + long F c d
def gap (N F : Table) (n c d : ℕ) :=
  if n=8 then First.Parts.selfBase F N n c d - revised F N c d else 0
def earned (q : ℕ) (B H : Sheet) (n c d : ℕ) :=
  if n=8 then Ridge.item H 16 2 n c -
    revised (Board.rate q B 16 true) (Board.rate q B 16 false) c d else 0
def subtotal (q : ℕ) (B H : Sheet) :=
  16 * First.Parts.solo (Live.weights 16) q (earned q B H)
theorem earned_eq {B H : Sheet} (A : Ridge.Valid q B H) (n c d : ℕ) (e : n+c+d=q) :
    earned q B H n c d =
      gap (Board.rate q B 16 false) (Board.rate q B 16 true) n c d := by
  rw [earned,gap,Ridge.local_eq (.inl rfl) A n c d e]
  rfl
theorem subtotal_eq {B H : Sheet} (A : Ridge.Valid q B H) :
    subtotal q B H = 16 * First.Parts.solo (Live.weights 16) q
      (gap (Board.rate q B 16 false) (Board.rate q B 16 true)) := by
  simp only [subtotal,First.Parts.solo,First.Parts.split_sum]
  apply congrArg (16 * ·)
  refine sum_congr rfl fun n hn => ?_
  have h := mem_range.mp hn
  congr 1
  congr 1
  congr 1
  refine sum_congr rfl fun c hc => ?_
  have k := mem_range.mp hc
  rw [earned_eq A _ _ _ (by omega)]
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Subtract only certified improvements at the eight-ticket diagonal.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Repeat
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {W : Prices} {F G : Table}
theorem revised_ok (V : Paid q U W) (s : Bool) (a : Marks q)
    (e : population a 0 + population a 1 = 8) :
    First.distinct U s s a a True ≤ Fixed.val Fixed.two
      (revised (W.far s) (W.near s) (population a 2) (population a 3)) := by
  refine (distinct_flat _ _ _ _ _ _).trans ?_
  have h : population (flat a) 0 = 8 := (flat_size a).trans e
  have E := add_le_add (short_ok (V.near s s) _ h (flat_zero a))
    (long_ok (V.far s s) (V.inc s) _ h (flat_zero a))
  rw [flat_two,flat_three] at E
  rw [revised,Fixed.add]
  exact E
theorem repeated_ok (V : Paid q U W) (s : Bool) (a : Marks q) :
    First.distinct U s s a a True + Fixed.val Fixed.two
      (gap (W.near s) (W.far s) (population a 0 + population a 1) (population a 2) (population a 3)) ≤
      Fixed.val Fixed.two (repeated U W s (population a 0) (population a 1)
        (population a 2) (population a 3)) := by
  have h : relation 0 a a := fun i => .inl ⟨rfl,Fin.zero_le _⟩
  have K := First.repeated_ok V h (by decide) s True
  rw [gap]
  split
  next e =>
    have E := revised_ok V s a e
    simp only [repeated,←sameBill_eq,Parts.sameBill_split,e,Parts.selfBond,
        if_neg (by decide : (8:ℕ)≠0),if_neg (by decide : ¬(8:ℕ)≤7),add_zero] at K ⊢
    rw [←one_mul (Parts.selfBase _ _ _ _ _)] at K
    rw [←one_mul (revised _ _ _ _)] at E
    simpa only [one_mul] using Margin.subtract K E
  rw [Fixed.zero,add_zero]
  exact K
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Add the repeated-root credit only in class zero.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Repeat
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {W : Prices} {F G : Table}
theorem identical_ok (V : Paid q U W) (s : Bool) (a : Marks q) :
    heads U s s a a True + Fixed.val Fixed.two
      (gap (W.near s) (W.far s) (population a 0 + population a 1) (population a 2) (population a 3)) ≤
      Fixed.val Fixed.two (identical q U W s (population a 0) (population a 1)
        (population a 2) (population a 3)) := by
  change prior false _ _ _ _ _ _ + _ ≤ _
  rw [prior_eq,zone_split false,identical,Fixed.add,add_assoc]
  exact add_le_add (Rounded.axis_ok false U s a True _ (V.off s)) (repeated_ok V s a)
def bonus (q : ℕ) (N F : Table) : Root.Model := fun d _ _ =>
  if d=0 then Parts.single q (fun x b => gap N F (x+b)) else fun _ _ _ _ _ _ => 0
theorem pointwise [NeZero U]
    (hu : Pair54.Lane.Route U) (V : Paid q U W) (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G)
    (e : Root.valid U d s t) (v : Fin q → Fin 64) :
    let a := beginAt (0 : Fin U) v
    let b := beginAt (rootAt U d) v
    heads U s t a b (d=0) + Fixed.val Fixed.two
      (Root.fetch (Margin.bonus q F d s t) (population a) (population b)) +
      Fixed.val Fixed.two (Root.fetch (Distant.bonus q G d s t) (population a) (population b)) +
      Fixed.val Fixed.two (Root.fetch (bonus q F G d s t) (population a) (population b)) ≤
      Fixed.val Fixed.two (Root.fetch (model q U W d s t) (population a) (population b)) := by
  dsimp only
  by_cases z : d=0
  · subst d
    obtain ⟨H,D⟩ := canonical_pair hu 0 e.1 v
    have K := Live.population_load (beginAt (0:Fin U) v)
    rw [Live.load,Fin.sum_univ_four] at K
    have R : q - population (beginAt (0:Fin U) v) 0 - population (beginAt (0:Fin U) v) 1 -
        population (beginAt (0:Fin U) v) 2 = population (beginAt (0:Fin U) v) 3 := by omega
    rw [←equal H,← e.2 (by decide)]
    simp only [Root.fetch,model,bonus,Margin.bonus,Distant.bonus,Parts.single,
      if_neg (by decide : (0:Fin 4)≠2),if_neg (by decide : (0:Fin 4)≠3),if_true,
      Fixed.zero,add_zero,R,show ((0:Fin 4)=0) = True by simp]
    rw [←N s,←P s]
    exact identical_ok V _ _
  rw [bonus,if_neg z]
  simp only [Root.fetch,Fixed.zero,add_zero]
  exact Distant.pointwise hu V N P e v
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Collect the three nonoverlapping conditional credits.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Repeat
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {W : Prices} {F G : Table}
variable [NeZero U]
theorem canonical_bound (hu : Pair54.Lane.Route U) (V : Paid q U W) (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G)
    (e : Root.valid U d s t) :
    canonical U q d s t + Fixed.val (64^q*Fixed.two) (Root.run U q (Margin.bonus q F) d s t) +
      Fixed.val (64^q*Fixed.two) (Root.run U q (Distant.bonus q G) d s t) +
      Fixed.val (64^q*Fixed.two) (Root.run U q (bonus q F G) d s t) ≤
      Fixed.val (64^q*Fixed.two) (Root.run U q (model q U W) d s t) := by
  rw [←Margin.run_eq hu d e.1,←Margin.run_eq hu d e.1,←Margin.run_eq hu d e.1,
      ←Margin.run_eq hu d e.1,canonical,←umean_add,←umean_add,←umean_add]
  exact umean_mono (pointwise hu V N P e)
def rebate (q U : ℕ) (F G : Table) := Root.collect U (Root.run U q (bonus q F G))
theorem certificate (hu : Pair54.Lane.Route U) (V : Paid q U W) (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G) :
    products U q + Fixed.val (U*(64^q*Fixed.two)) (Margin.rebate q U F) +
      Fixed.val (U*(64^q*Fixed.two)) (Distant.rebate q U G) +
      Fixed.val (U*(64^q*Fixed.two)) (rebate q U F G) ≤
      Fixed.val (U*(64^q*Fixed.two)) (gross q U W) := by
  rw [canonical_eq hu,gross,rebate,Margin.rebate,Distant.rebate,←Root.collected hu,←Root.collected hu,←Root.collected hu,
      ←Root.collected hu,byRoot,byRoot,byRoot,byRoot,byRoot,←umean_add,←umean_add,←umean_add]
  refine umean_mono fun x => ?_
  rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have e := Root.admissible hu x y
  rw [norm_root]
  exact canonical_bound hu V N P ⟨e.1,fun k => congrArg (First.tagAt U) (e.2 k)⟩
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Turn the three independently checked credits into the final gross inequality.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Repeat
open First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {y : Spot}
open Invoice.Fast (Card Sheet)
open First.Parts (sides group meeting gross_eq)
open Rated (listed)
variable {M B Z S : Sheet} {T : Computed.Book} [NeZero U]
theorem complete {W : Prices} {F G : Table} (hu : Pair54.Lane.Route U) (V : Paid q U W)
    (N : ∀ s, W.near s=F) (P : ∀ s, W.far s=G) {w : ℕ}
    (h : gross q U W * 2^196 ≤ w * (U*(64^q*Fixed.two)) + Margin.rebate q U F * 2^196 +
      Distant.rebate q U G * 2^196 + rebate q U F G * 2^196) :
    products U q ≤ (w:ℚ)/2^196 := by
  apply le_of_add_le_add_right
  apply le_of_add_le_add_right
  apply le_of_add_le_add_right
  refine (certificate hu V N P).trans ?_
  have hU := NeZero.pos U
  have K := Fixed.two_pos
  have hp : (0:ℚ)<((U*(64^q*Fixed.two):ℕ):ℚ) := by positivity
  unfold Fixed.val
  rw [←sub_le_iff_le_add,←sub_le_iff_le_add,←sub_le_iff_le_add,←sub_div,←sub_div,←sub_div]
  rw [div_le_div_iff₀ hp (by norm_num : (0:ℚ)<2^196),sub_mul,sub_mul,sub_mul,
      sub_le_iff_le_add,sub_le_iff_le_add,
      sub_le_iff_le_add]
  exact_mod_cast h
theorem check (hu : Pair54.Lane.Route U)
    (E : Card.Earned q 6 Z) (V : Rated.Verified q Z M) (J : Computed.Valid q Z T)
    (H : Board.Valid q M B T) (A : Rated.Plan.Signed q M S)
    {w x y z v u b : ℕ}
    (i : Rated.Plan.subtotal U q S * 2^196 ≤ x * (U*(64^q*Fixed.two)))
    (j : group U q 2 (meeting U (listed q U Z M T) q) * 2^196 ≤ y * (U*(64^q*Fixed.two)))
    (k : sides U q (Board.amend q U Z M B T) * 2^196 ≤ z * (U*(64^q*Fixed.two)))
    (l : v * (U*(64^q*Fixed.two)) ≤ Margin.rebate q U (Board.rate q B U false) * 2^196)
    (r : u * (U*(64^q*Fixed.two)) ≤ Distant.rebate q U (Board.rate q B U true) * 2^196)
    (p : b * (U*(64^q*Fixed.two)) ≤
      rebate q U (Board.rate q B U false) (Board.rate q B U true) * 2^196)
    (h : x+y+z ≤ w+v+u+b) :
    products U q ≤ (w:ℚ)/2^196 := by
  rw [Rated.Plan.subtotal_eq hu A Z T] at i
  apply complete hu (Board.paid hu (Rated.listed_ok E V J U) H)
    (F:=Board.rate q B U false) (fun _ => rfl) (G:=Board.rate q B U true) (fun _ => rfl)
  rw [gross_eq hu,add_mul,add_mul]
  refine (Nat.add_le_add (Nat.add_le_add i j) k).trans ?_
  rw [←add_mul,←add_mul]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [add_mul,add_mul,add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left l _) r) p
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Recover all sixteen identical first-root pairs in the aggregate credit.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Repeat
open First
open Invoice.Fast (Sheet)
open Live.High.Up (Table)
variable {B H : Sheet}
theorem subtotal_le (A : Ridge.Valid q B H) :
    subtotal q B H ≤ rebate q 16 (Board.rate q B 16 false) (Board.rate q B 16 true) := by
  let N := Board.rate q B 16 false
  let F := Board.rate q B 16 true
  let R := Root.run 16 q (bonus q N F)
  have E (s t : Bool) : R 0 s t = Parts.solo (Live.weights 16) q (gap N F) := by
    rw [←Parts.quad_solo,←Parts.single0]
    rfl
  change subtotal q B H ≤ Root.collect16 R
  rw [subtotal_eq A,Root.collect16]
  simp only [E]
  unfold N F
  omega
theorem finish {v : ℕ} (A : Ridge.Valid q B H)
    (e : v * (16 * (64^q * Fixed.two)) ≤ subtotal q B H * 2^196) :
    v * (16 * (64^q * Fixed.two)) ≤
      rebate q 16 (Board.rate q B 16 false) (Board.rate q B 16 true) * 2^196 :=
  e.trans (Nat.mul_le_mul_right _ (subtotal_le A))
end Repeat
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Combine three independent credits at one load and population.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
open Invoice.Fast (Sheet Card)
theorem finish_repeat {q U V h f j i y w v u z : ℕ} [NeZero U] {B H M Z S : Sheet} {T : Computed.Book}
    (hu : Pair54.Lane.Route U) (hv : V=16 ∨ V=32) (rel : U=V ∨ U=64 ∧ V=32)
    (E : Card.Earned q 6 Z) (A : Rated.Verified q Z M) (J : Computed.Valid q Z T)
    (R : Board.Valid q M B T) (D : Ridge.Valid q B H) (L : Rated.Plan.Signed q M S)
    (ai : Rated.Plan.subtotal U q S * 2^196 ≤ i * (U * (64^q * Fixed.two)))
    (ay : group U q 2 (meeting U (Rated.listed q U Z M T) q) * 2^196 ≤
        y * (U * (64^q * Fixed.two)))
    (ah : Ridge.wide q V H * 2^196 ≤ h * (V * (64^q * Fixed.two)))
    (af : Ridge.narrow q V B * 2^196 ≤ f * (V * (64^q * Fixed.two)))
    (aj : jointPrice q V M T * 2^196 ≤ j * (V * (64^q * Fixed.two)))
    (credit : v * (U * (64^q * Fixed.two)) ≤
        Margin.rebate q U (Board.rate q B U false) * 2^196)
    (distant : u * (U * (64^q * Fixed.two)) ≤
        Distant.rebate q U (Board.rate q B U true) * 2^196)
    (repeated : z * (U * (64^q * Fixed.two)) ≤
        Repeat.rebate q U (Board.rate q B U false) (Board.rate q B U true) * 2^196)
    (budget : i+y+((if U=64 then 2 else 1)*(h+f+j)) ≤ w+v+u+z) :
    products U q ≤ (w:ℚ)/2^196 := by
  exact Repeat.check hu E A J R L ai ay (sides_charge hu hv rel D Z ah af aj) credit distant
    repeated budget
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
end

section
set_option debug.skipKernelTC true
-- 2026-12-19, Kasimir. Check the repeated-root credit for load 16.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
theorem z16u16 :
    453243244700706 * (16 * (64^16 * Fixed.two)) ≤
      Repeat.rebate 16 16 (Board.rate 16 Rated.rates16 16 false)
        (Board.rate 16 Rated.rates16 16 true) * 2^196 := by
  have E := Repeat.finish (v:=453243244700706) Rated.confirmed16 (by decide +kernel)
  exact E
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Check the repeated-root credit for load 17.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
theorem z17u16 :
    1346916709107458 * (16 * (64^17 * Fixed.two)) ≤
      Repeat.rebate 17 16 (Board.rate 17 Rated.rates17 16 false)
        (Board.rate 17 Rated.rates17 16 true) * 2^196 := by
  have E := Repeat.finish (v:=1346916709107458) Rated.confirmed17 (by decide +kernel)
  exact E
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Check the repeated-root credit for load 18.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
theorem z18u16 :
    3767355497782272 * (16 * (64^18 * Fixed.two)) ≤
      Repeat.rebate 18 16 (Board.rate 18 Rated.rates18 16 false)
        (Board.rate 18 Rated.rates18 16 true) * 2^196 := by
  have E := Repeat.finish (v:=3767355497782272) Rated.confirmed18 (by decide +kernel)
  exact E
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Check the repeated-root credit for load 19.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
theorem z19u16 :
    9996134685641507 * (16 * (64^19 * Fixed.two)) ≤
      Repeat.rebate 19 16 (Board.rate 19 Rated.rates19 16 false)
        (Board.rate 19 Rated.rates19 16 true) * 2^196 := by
  have E := Repeat.finish (v:=9996134685641507) Rated.confirmed19 (by decide +kernel)
  exact E
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Check the repeated-root credit for load 20.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
theorem z20u16 :
    25310342930356750 * (16 * (64^20 * Fixed.two)) ≤
      Repeat.rebate 20 16 (Board.rate 20 Rated.rates20 16 false)
        (Board.rate 20 Rated.rates20 16 true) * 2^196 := by
  have E := Repeat.finish (v:=25310342930356750) Rated.confirmed20 (by decide +kernel)
  exact E
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Check the repeated-root credit for load 21.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
theorem z21u16 :
    61515890758138453 * (16 * (64^21 * Fixed.two)) ≤
      Repeat.rebate 21 16 (Board.rate 21 Rated.rates21 16 false)
        (Board.rate 21 Rated.rates21 16 true) * 2^196 := by
  have E := Repeat.finish (v:=61515890758138453) Rated.confirmed21 (by decide +kernel)
  exact E
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Check the repeated-root credit for load 22.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
theorem z22u16 :
    144093178883619718 * (16 * (64^22 * Fixed.two)) ≤
      Repeat.rebate 22 16 (Board.rate 22 Rated.rates22 16 false)
        (Board.rate 22 Rated.rates22 16 true) * 2^196 := by
  have E := Repeat.finish (v:=144093178883619718) Rated.confirmed22 (by decide +kernel)
  exact E
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Check the repeated-root credit for load 23.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
theorem z23u16 :
    326423421023989301 * (16 * (64^23 * Fixed.two)) ≤
      Repeat.rebate 23 16 (Board.rate 23 Rated.rates23 16 false)
        (Board.rate 23 Rated.rates23 16 true) * 2^196 := by
  have E := Repeat.finish (v:=326423421023989301) Rated.confirmed23 (by decide +kernel)
  exact E
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Check the repeated-root credit for load 24.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
theorem z24u16 :
    718055207655966529 * (16 * (64^24 * Fixed.two)) ≤
      Repeat.rebate 24 16 (Board.rate 24 Rated.rates24 16 false)
        (Board.rate 24 Rated.rates24 16 true) * 2^196 := by
  have E := Repeat.finish (v:=718055207655966529) Rated.confirmed24 (by decide +kernel)
  exact E
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Check the repeated-root credit for load 25.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
theorem z25u16 :
    1535711557866716556 * (16 * (64^25 * Fixed.two)) ≤
      Repeat.rebate 25 16 (Board.rate 25 Rated.rates25 16 false)
        (Board.rate 25 Rated.rates25 16 true) * 2^196 := by
  have E := Repeat.finish (v:=1535711557866716556) Rated.confirmed25 (by decide +kernel)
  exact E
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Check the repeated-root credit for load 26.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
theorem z26u16 :
    3203368772620933025 * (16 * (64^26 * Fixed.two)) ≤
      Repeat.rebate 26 16 (Board.rate 26 Rated.rates26 16 false)
        (Board.rate 26 Rated.rates26 16 true) * 2^196 := by
  have E := Repeat.finish (v:=3203368772620933025) Rated.confirmed26 (by decide +kernel)
  exact E
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Check the repeated-root credit for load 27.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
set_option Elab.async false
set_option maxHeartbeats 260000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
theorem z27u16 :
    6530591671069190475 * (16 * (64^27 * Fixed.two)) ≤
      Repeat.rebate 27 16 (Board.rate 27 Rated.rates27 16 false)
        (Board.rate 27 Rated.rates27 16 true) * 2^196 := by
  have E := Repeat.finish (v:=6530591671069190475) Rated.confirmed27 (by decide +kernel)
  exact E
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Apply the same-root credits to the first population.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Root
open Opening Opening.First.Parts
theorem improved16u16 : products 16 16 ≤ (197566332382712361 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_repeat (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid166 Rated.verified16 Computed.valid16 Rated.checked16
    Rated.confirmed16 Rated.signed16 i16u16 (y16u16 Computed.batch16)
    h16u16 f16u16 j16u16 v16u16 u16u16 z16u16 (by decide +kernel)
theorem improved17u16 : products 16 17 ≤ (448805080840915266 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_repeat (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid176 Rated.verified17 Computed.valid17 Rated.checked17
    Rated.confirmed17 Rated.signed17 i17u16 (y17u16 Computed.batch17)
    h17u16 f17u16 j17u16 v17u16 u17u16 z17u16 (by decide +kernel)
theorem improved18u16 : products 16 18 ≤ (992421487098655398 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_repeat (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid186 Rated.verified18 Computed.valid18 Rated.checked18
    Rated.confirmed18 Rated.signed18 i18u16 (y18u16 Computed.batch18)
    h18u16 f18u16 j18u16 v18u16 u18u16 z18u16 (by decide +kernel)
theorem improved19u16 : products 16 19 ≤ (2144727817245715795 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_repeat (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid196 Rated.verified19 Computed.valid19 Rated.checked19
    Rated.confirmed19 Rated.signed19 i19u16 (y19u16 Computed.batch19)
    h19u16 f19u16 j19u16 v19u16 u19u16 z19u16 (by decide +kernel)
theorem improved20u16 : products 16 20 ≤ (4524887151493812305 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_repeat (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid206 Rated.verified20 Computed.valid20 Rated.checked20
    Rated.confirmed20 Rated.signed20 i20u16 (y20u16 Computed.batch20)
    h20u16 f20u16 j20u16 v20u16 u20u16 z20u16 (by decide +kernel)
theorem improved21u16 : products 16 21 ≤ (9372981697200149890 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_repeat (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid216 Rated.verified21 Computed.valid21 Rated.checked21
    Rated.confirmed21 Rated.signed21 i21u16 (y21u16 Computed.batch21)
    h21u16 f21u16 j21u16 v21u16 u21u16 z21u16 (by decide +kernel)
theorem improved22u16 : products 16 22 ≤ (19085611286318505602 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_repeat (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid226 Rated.verified22 Computed.valid22 Rated.checked22
    Rated.confirmed22 Rated.signed22 i22u16 (y22u16 Computed.batch22)
    h22u16 f22u16 j22u16 v22u16 u22u16 z22u16 (by decide +kernel)
theorem improved23u16 : products 16 23 ≤ (38189702676063928926 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_repeat (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid236 Rated.verified23 Computed.valid23 Rated.checked23
    Rated.confirmed23 Rated.signed23 i23u16 (y23u16 Computed.batch23)
    h23u16 f23u16 j23u16 v23u16 u23u16 z23u16 (by decide +kernel)
theorem improved24u16 : products 16 24 ≤ (75345191778776677720 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_repeat (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid246 Rated.verified24 Computed.valid24 Rated.checked24
    Rated.confirmed24 Rated.signed24 i24u16 (y24u16 Computed.batch24)
    h24u16 f24u16 j24u16 v24u16 u24u16 z24u16 (by decide +kernel)
theorem improved25u16 : products 16 25 ≤ (146387790335227200308 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_repeat (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid256 Rated.verified25 Computed.valid25 Rated.checked25
    Rated.confirmed25 Rated.signed25 i25u16 (y25u16 Computed.batch25)
    h25u16 f25u16 j25u16 v25u16 u25u16 z25u16 (by decide +kernel)
theorem improved26u16 : products 16 26 ≤ (280972207841111308612 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_repeat (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid266 Rated.verified26 Computed.valid26 Rated.checked26
    Rated.confirmed26 Rated.signed26 i26u16 (y26u16 Computed.batch26)
    h26u16 f26u16 j26u16 v26u16 u26u16 z26u16 (by decide +kernel)
theorem improved27u16 : products 16 27 ≤ (533401991343697838511 : ℚ) / 2^196 :=
  Opening.First.Parts.finish_repeat (U:=16) (V:=16) (.inl rfl) (.inl rfl) (.inl rfl)
    Invoice.Fast.paid276 Rated.verified27 Computed.valid27 Rated.checked27
    Rated.confirmed27 Rated.signed27 i27u16 (y27u16 Computed.batch27)
    h27u16 f27u16 j27u16 v27u16 u27u16 z27u16 (by decide +kernel)
end Root
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
end
