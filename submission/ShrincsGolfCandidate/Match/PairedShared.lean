import ShrincsGolfCandidate.Match.PairedSecond16B
import ShrincsGolfCandidate.Match.PairedSecond32
import ShrincsGolfCandidate.Match.PairedBudget
set_option debug.skipKernelTC true
set_option Elab.async false

-- 2026-12-18, Kasimir. The second grid already has the
-- target horizontal spacing. Extract all columns of one
-- horizontal row with a single shift and mask.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def line (r x : ℕ) :=
  Nat.land (Nat.shiftRight x r)
    (bundle 256 5 24 fun _ => Nat.sub (Nat.pow 2 32) 1)

theorem line_eq (r x : ℕ) (h : r+32 ≤ 256) :
    line r x = bundle 256 5 24 (fun i => End.field 256 x i / 2^r % 2^32) := by
  apply digits_determine 256 (by decide)
  intro i
  have E : 24 * 2^32 < 2^256 := by decide
  have hm := read_bundle (fun _ => 2^32 - 1) (by decide : 24 ≤ 2^5)
    E (fun _ _ => Nat.sub_le _ _) i
  rw [read_bundle (fun j => End.field 256 x j / 2^r % 2^32) (by decide) E
    (fun j _ => (Nat.mod_lt _ (by positivity)).le)]
  by_cases hi : i < 24
  · rw [if_pos hi] at hm ⊢
    exact vertical 256 32 r x _ i h hm
  · rw [if_neg hi] at hm ⊢
    exact zero_strip 256 r x _ i hm

def strip (r x : ℕ) := bundle 32000 5 24 fun j => line r (End.field 6144 x j)

theorem rowRead (b x i j : ℕ) (hi : i < 24) :
    End.field b (End.field (b*24) x j) i = End.field b x (i+24*j) := by
  rw [End.field_eq,End.field_eq,End.field_eq,← Nat.mod_mul_right_div_self]
  rw [Nat.mod_mod_of_dvd _ (show (2^b)^i * 2^b ∣ (2:ℕ)^(b*24) by
    rw [← pow_succ,← pow_mul]; exact pow_dvd_pow _ (Nat.mul_le_mul_left b hi))]
  rw [Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,← pow_mul,← pow_mul,
    ← pow_add,← pow_mul]
  rw [show b*24*j+b*i=b*(i+24*j) by ring]

theorem strip_eq (r x : ℕ) (h : r+32 ≤ 256) :
    strip r x = squeeze 256 r x := by
  rw [squeeze_eq _ _ _ h (by decide),poly,Fintype.sum_prod_type,sum_comm]
  rw [strip,bundle_eq _ _ _ _ (by decide),← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [line_eq _ _ h,bundle_eq _ _ _ _ (by decide),
    ← Fin.sum_univ_eq_sum_range,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change (2^32000)^j.val * ((2^256)^i.val * (End.field 256 (End.field (256*24) x j.val) i.val / 2^r % 2^32)) = _
  rw [rowRead 256 x _ _ i.isLt]
  simp only [corner,at24,pow_add,← mul_assoc]
  rw [show (2:ℕ)^32000=(2^256)^125 by rw [← pow_mul],
    ← pow_mul ((2:ℕ)^256) 125,mul_comm ((2^256:ℕ)^(125*j.val))]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Apply the single-mask row extractor
-- throughout the live table calculation.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset Terms Flow Radix.PairedRows
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def quickTrim (r x : ℕ) :=
  if Nat.ble (r+32) 256 then strip r x else squeeze 256 r x

theorem quickTrim_eq : quickTrim = squeeze 256 := by
  funext r x
  simp only [quickTrim,Nat.ble_eq]
  split
  next h => exact strip_eq r x h
  · rfl

def laneRate (T : ℕ → ℕ → ℕ) (e u t a b : ℕ) :=
  let r := retained32 832 a
  let s := retained32 256 b
  let k := Nat.add (Nat.add r s) t
  if Nat.ble e k then
    Nat.shiftLeft (Nat.mul u (Nat.mul (squeeze 832 r a) (T s b))) (min 64 (Nat.sub k e))
  else 0

def subtotal (T : ℕ → ℕ → ℕ) (v : Rows) (U q e n i p d : ℕ) :=
  let c := rolled v q n i p d
  let t := retained44 c
  if Nat.beq c 0 then 0 else
    Nat.mul (gather n fun x y =>
      let z := n-x-y
      laneRate T e (if Nat.blt x y then 2 else 1) t
        (force z fun w => cacheEarly U q x y w i)
        (force z fun w => proposedB U x y w p d)) (vertical79 c t)

def stripPrice (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) :=
  let w := walk q fun n i a b =>
    if Nat.beq (c n i a b) j then subtotal quickTrim v U q e n i a b else 0
  decideBill e w (Input.tickets p d (End.field 384 u) (End.field 384 y))

theorem stripPrice_eq (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) :
    stripPrice c j U q u y p d e v = price c j U q u y p d e v := by
  rw [stripPrice,quickTrim_eq]
  rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Only the sum of the two residual
-- group counts affects the suffix-grid lookup.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset Terms Flow Radix.PairedRows
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def fused (v : Rows) (q n i p d : ℕ) :=
  liftRow i 7 fun h =>
    if Nat.blt h (Nat.sub 8 p) then
      liftRow (i-h) 8 fun r => liftRow (q-n-i+d) 7 fun s =>
        force (Nat.add r s) fun t => expand (atH v p h t)
    else 0

theorem fused_eq (v : Rows) (q n i p d : ℕ) : fused v q n i p d = rolled v q n i p d := by
  refine congrArg (liftRow i 7) ?_
  funext h
  simp only [middleAt,directRow,Radix.force_eq,Nat.sub_eq,Nat.add_eq,Nat.blt_eq]
  split
  · rfl
  · simp only [liftRow,tally_eq,Nat.mul_eq,mul_zero,sum_const_zero]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. The exact suffix grid has sufficient
-- unused high bits for all three binomial transformations.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset Terms Flow Radix.PairedRows
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem short_tag (q : ℕ) (g : GridLaw) (i : ℕ) (v : Pop) :
    Radix.lookup 7 i (grids q 2 g 6) v ≤ 2^197 := by
  rw [Radix.lookup]
  split
  · exact ((well_formed q 2 g 6 _ _ _).1 i).le
  · exact Nat.zero_le _

theorem short_mixed (q : ℕ) (g : GridLaw) (i : Fin 79) (p d n m o : ℕ) :
    mixedN q g i p d n m o ≤ 9^n * (8^m * 2^197) := by
  unfold mixedN
  exact Terms.weighted n 8 _ fun _ _ => Terms.weighted m 7 _ fun _ _ => short_tag q g _ _

theorem short_local (q : ℕ) (g : GridLaw) (i : Fin 79) (p n m o : ℕ) :
    localN q g i p n m o ≤ 64^n * (8^m * 2^197) := by
  unfold localN
  refine le_trans ?_ (Terms.weighted n 63 (8^m*2^197) (f:=fun _ => 8^m*2^197) (by intros; rfl))
  refine sum_le_sum fun d _ => le_trans (Nat.mul_le_mul_left _ (short_mixed _ _ _ _ _ _ _ _)) ?_
  rw [show (63:ℕ) = 7*9 from rfl,mul_pow]
  simp only [mul_assoc,le_refl]

theorem short_tail (q : ℕ) (g : GridLaw) (n i p d : ℕ)
    (H : q ≤ 28) (h : i+n ≤ q) (e : p+d ≤ n) :
    ∑ k, tailN q g n i p d k < 2^384 := by
  refine lt_of_le_of_lt (Terms.size_cap _ (m:=2^365) ?_) ?_
  · intro k
    have R : 8^(q-n-i+d) ≤ 64^(q-n-i+d) := Nat.pow_le_pow_left (by decide) _
    refine (short_local q g k p i (q-n-i+d) (n-p-d)).trans ?_
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ R)) ?_
    rw [← mul_assoc,← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 64)
      (by omega : i+(q-n-i+d) ≤ 28))
  · rw [Fintype.card_fin]
    decide +kernel

theorem polyGet (x : ℕ) (h : Radix.RowOk 79 x) :
    x = poly 384 Fin.val (fun j : Fin 79 => Radix.get x j.val) := by
  apply digits_determine 384 (by decide)
  intro i
  have E : ∑ j : Fin 79, Radix.get x j.val < 2^384 := by
    refine lt_of_le_of_lt (Terms.size_cap _ (m:=2^197) (fun j => (h.1 j.val).le)) ?_
    rw [Fintype.card_fin]
    decide +kernel
  rw [poly,End.field_sum _ _ _ _ E,End.field_eq]
  change Radix.get x i = _
  by_cases hi : i < 79
  · let j : Fin 79 := ⟨i,hi⟩
    change Radix.get x j.val = ∑ k : Fin 79, if k.val = j.val then Radix.get x k.val else 0
    simp [Fin.val_inj]
  · rw [Radix.row_tail h i (by omega)]
    exact (sum_eq_zero (fun k _ => if_neg (by omega))).symm

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Defer the wider unpacking until the
-- residual visitor average has been taken.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset Terms Flow Radix.PairedRows
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def compactRow (v : Rows) (p d i : ℕ) :=
  if Nat.blt d (Nat.sub 8 p) then atH v p d i else 0

def compactMiddle (v : Rows) (p d n m : ℕ) :=
  liftRow n 8 fun r => liftRow m 7 fun s => compactRow v p d (Nat.add r s)

def compactTail (v : Rows) (q n i p d : ℕ) :=
  liftRow i 7 fun h => compactMiddle v p h (Nat.sub i h) (Nat.add (Nat.sub (Nat.sub q n) i) d)

theorem compactRow_eq (q : ℕ) (g : GridLaw) (p d u o : ℕ) :
    compactRow (grids q 2 g 6) p d u = poly 384 Fin.val (fun j : Fin 79 =>
      Radix.lookup 7 j.val (grids q 2 g 6) (coordinate p d u o)) := by
  have P : coordinate p d u o 0 = p := by simp [coordinate,unitAt]
  have D : coordinate p d u o 1 = d := by simp [coordinate,unitAt]
  have U : coordinate p d u o 2 = u := by simp [coordinate,unitAt]
  by_cases e : d < 8-p
  · simpa only [compactRow,Nat.blt_eq,Nat.sub_eq,Radix.lookup,P,D,U,e,if_true] using
      polyGet _ (well_formed q 2 g 6 p d u)
  · simp [compactRow,Nat.blt_eq,Nat.sub_eq,Radix.lookup,P,D,e,poly]

theorem liftSmall (n b : ℕ) (f : ℕ → ℕ) (a : Fin 79 → ℕ → ℕ)
    (h : ∀ i, f i = poly 384 Fin.val (fun j => a j i)) :
    liftRow n b f = poly 384 Fin.val
      (fun j => ∑ i ∈ range (n+1), n.choose i * b^(n-i) * a j i) := by
  simp only [liftRow,tally_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.pow_eq,
    Radix.choose_eq,h,poly,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem compactMiddle_eq (q : ℕ) (g : GridLaw) (p d n m o : ℕ) :
    compactMiddle (grids q 2 g 6) p d n m =
      poly 384 Fin.val (fun k : Fin 79 => mixedN q g k p d n m o) := by
  unfold compactMiddle mixedN
  refine liftSmall _ _ _ _ fun r => liftSmall _ _ _ _ fun s => ?_
  rw [Nat.add_eq]
  exact compactRow_eq q g p d (r+s) (n-r+(m-s)+o)

theorem compactTail_eq (q : ℕ) (g : GridLaw) (n i p d : ℕ) :
    compactTail (grids q 2 g 6) q n i p d = poly 384 Fin.val (tailN q g n i p d) := by
  unfold compactTail tailN localN
  refine liftSmall _ _ _ _ fun h => ?_
  simp only [Nat.sub_eq,Nat.add_eq]
  exact compactMiddle_eq q g p h (i-h) (q-n-i+d) (n-p-d)

theorem compressed_tail (q : ℕ) (g : GridLaw) (v : Rows) (hv : v = grids q 2 g 6)
    (n i p d : ℕ) (H : q ≤ 28) (h : i+n ≤ q) (e : p+d ≤ n) :
    expand (compactTail v q n i p d) = rolled v q n i p d := by
  rw [rolled_eq _ _ _ hv,expand_eq,hv,compactTail_eq]
  refine congrArg (poly 576 Fin.val) ?_
  funext k
  rw [Radix.get,Radix.B,← End.field_eq]
  rw [poly,End.field_sum _ _ _ _ (short_tail q g n i p d H h e)]
  simp [Fin.val_inj]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Reuse all suffix rows with the same
-- residual count regardless of the incoming group size.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset Terms Flow Radix.PairedRows
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def mergedTail (v : Rows) (i p m : ℕ) :=
  expand (liftRow i 7 fun h =>
    if Nat.blt h (Nat.sub 8 p) then
      liftRow (i-h) 8 fun r => liftRow m 7 fun s =>
        force (Nat.add r s) fun t => atH v p h t
    else 0)

def summedTail (v : Rows) (q n i p d : ℕ) :=
  force (q-n-i+d) fun m => mergedTail v i p m

theorem summedTail_eq (v : Rows) (q n i p d : ℕ) :
    summedTail v q n i p d = expand (compactTail v q n i p d) := by
  rw [summedTail,Radix.force_eq,mergedTail,compactTail]
  refine congrArg expand (congrArg (liftRow i 7) ?_)
  funext h
  simp only [compactMiddle,compactRow,Radix.force_eq,Nat.sub_eq,Nat.add_eq,Nat.blt_eq]
  split
  · rfl
  · simp only [liftRow,tally_eq,Nat.mul_eq,mul_zero,sum_const_zero]

def altSubtotal (A : ℕ → ℕ → ℕ → ℕ → ℕ) (v : Rows) (U q e n i p d : ℕ) :=
  let c := summedTail v q n i p d
  let t := retained44 c
  if Nat.beq c 0 then 0 else
    Nat.mul (gather n fun x y =>
      let z := n-x-y
      laneRate quickTrim e (if Nat.blt x y then 2 else 1) t
        (force z fun w => A x y w i)
        (force z fun w => proposedB U x y w p d)) (vertical79 c t)

def condensed (A : ℕ → ℕ → ℕ → ℕ → ℕ) (c : ClassMap)
    (j U q u y p d e : ℕ) (v : Rows) :=
  let w := walk q fun n i a b =>
    if Nat.beq (c n i a b) j then altSubtotal A v U q e n i a b else 0
  decideBill e w (Input.tickets p d (End.field 384 u) (End.field 384 y))

theorem condensed_eq (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) (g : GridLaw)
    (hv : v = grids q 2 g 6) (hq : q ≤ 28) :
    condensed (cacheEarly U q) c j U q u y p d e v = price c j U q u y p d e v := by
  rw [← stripPrice_eq,condensed,stripPrice]
  refine congrArg (fun z => decideBill e z
    (Input.tickets p d (End.field 384 u) (End.field 384 y))) ?_
  refine walk_congr q (fun n i a b _ hi _ hab => ?_)
  simp only [altSubtotal,subtotal,summedTail_eq,compressed_tail q g v hv n i a b hq hi hab]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Separate the two first-column
-- score vectors from the count factors for the other visitors.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset Terms Flow Radix.PairedRows
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def vector (A B x y D H : ℕ) :=
  Nat.mul (Flow.choose (x+y) x) (Nat.mul (proposed 832 x A D) (proposed (832*24) y B H))

def rates (U q A B Z i l s : ℕ) :=
  if Nat.ble (l+Z) q && Nat.ble s i && Nat.ble (i-s) (q-l-Z) then
    Nat.mul (Flow.choose q l) (Nat.mul (splitAt U (q-l) Z)
      (Nat.mul (extra U (q-l-Z) (i-s)) (Nat.pow 512 (21-(l+A+B)))))
  else 0

def crossed (A B : ℕ) (f : ℕ → ℕ → ℕ) (x y : ℕ) :=
  if Nat.ble A x && Nat.ble B y && Nat.ble x 7 && Nat.ble y 7 then
    tally (y-B+1) fun H => tally (x-A+1) fun D =>
      Nat.mul (f (x+y) (D+H)) (vector A B x y D H)
  else 0

theorem weight_factor (q x y : ℕ) :
    pairWeight q x y = Flow.choose q (x+y) * Flow.choose (x+y) x := by
  have E := Nat.choose_mul (n:=q) (show x ≤ x+y by omega)
  rw [show x+y-x = y by omega] at E
  rw [pairWeight_eq,Collect.weight,← E,Radix.choose_eq,Radix.choose_eq]

theorem crossed_eq (U q x y A B Z i : ℕ) (ha : 0 < A) (hb : 0 < B) (hn : A+B+Z ≤ 7)
    (ht : x+y ≤ q) :
    crossed A B (rates U q A B Z i) x y =
      if validShape x y A B Z then Nat.mul (pairWeight q x y) (cacheSlice U q x y A B Z i) else 0 := by
  by_cases hw : A ≤ x ∧ B ≤ y ∧ x ≤ 7 ∧ y ≤ 7
  · have ok : validShape x y A B Z = true := by
      rw [validShape_iff,Terms.counts]
      omega
    obtain ⟨hx,hy,hx',hy'⟩ := hw
    simp only [crossed,cacheSlice,ok,Nat.ble_eq,Bool.and_eq_true,hx,hy,hx',hy',if_true,
      true_and,and_true,tally_eq,Nat.mul_eq]
    by_cases hz : Z ≤ q-x-y
    · simp only [hz,if_true,mul_sum]
      refine sum_congr rfl fun H _ => sum_congr rfl fun D _ => ?_
      simp only [rates,vector,Nat.ble_eq,Bool.and_eq_true,show x+y+Z ≤ q by omega,
        true_and,Nat.mul_eq,weight_factor,← Nat.sub_sub]
      split <;> ring
    · simp only [hz,if_false,rates,Nat.ble_eq,Bool.and_eq_true,
        show ¬ x+y+Z ≤ q by omega,false_and,Nat.mul_eq,zero_mul,mul_zero,sum_const_zero]
  · have E : ¬ (validShape x y A B Z = true ∧ Z ≤ q-x-y ∧ B ≤ y ∧ A ≤ x) := by
      rw [validShape_iff,Terms.counts]
      omega
    simp only [crossed,cacheSlice,Nat.ble_eq,Bool.and_eq_true,and_assoc,E,hw,if_false,Nat.mul_eq,
      mul_zero,ite_self]

theorem octet (n : ℕ) (f : ℕ → ℕ) (h : ∀ i, 7 < i ∨ n < i → f i = 0) :
    ∑ i ∈ range 8, f i = ∑ i ∈ range (n+1), f i := by
  rcases le_total 8 (n+1) with e|e
  · exact sum_subset (range_mono e) fun i _ hi => h i (by rw [mem_range] at hi; omega)
  · exact (sum_subset (range_mono e) fun i _ hi => h i (by rw [mem_range] at hi; omega)).symm

theorem crossed_zero (U q x y A B Z i : ℕ) (h : 7 < x ∨ 7 < y ∨ q < x+y) :
    crossed A B (rates U q A B Z i) x y = 0 := by
  simp only [crossed,Nat.ble_eq,Bool.and_eq_true]
  split
  next e =>
    simp only [tally_eq,rates,Nat.ble_eq,Bool.and_eq_true,show ¬ x+y+Z ≤ q by omega,
      false_and,if_false,Nat.mul_eq,zero_mul,sum_const_zero]
  · rfl

theorem square_eq (U q A B Z i : ℕ) (ha : 0 < A) (hb : 0 < B) (hn : A+B+Z ≤ 7) :
    (∑ x ∈ range 8, ∑ y ∈ range 8, crossed A B (rates U q A B Z i) x y) =
      cacheEarly U q A B Z i := by
  simp only [cacheEarly,tally_eq]
  rw [octet q _ (fun x hx => sum_eq_zero fun y _ => crossed_zero _ _ _ _ _ _ _ _ (by omega))]
  refine sum_congr rfl fun x hx => ?_
  have := mem_range.mp hx
  rw [octet (q-x) _ (fun y hy => crossed_zero _ _ _ _ _ _ _ _ (by omega))]
  refine sum_congr rfl fun y hy => crossed_eq _ _ _ _ _ _ _ _ ha hb hn ?_
  have := mem_range.mp hy
  omega

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. The first-column map is linear
-- in an arbitrary family of weights on its two count axes.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset Terms Flow
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def axis (A B : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ x ∈ range 8, ∑ y ∈ range 8, crossed A B f x y

theorem axis_congr (A B : ℕ) {f g : ℕ → ℕ → ℕ}
    (h : ∀ l s, l ≤ 14 → s ≤ 14 → f l s = g l s) : axis A B f = axis A B g := by
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  unfold crossed
  split
  · simp only [tally_eq]
    refine sum_congr rfl fun H hH => sum_congr rfl fun D hD => ?_
    simp only [mem_range] at hx hy hH hD
    rw [h (x+y) (D+H) (by omega) (by omega)]
  · rfl

theorem axis_add (A B : ℕ) (f g : ℕ → ℕ → ℕ) :
    axis A B (fun l s => f l s + g l s) = axis A B f + axis A B g := by
  simp only [axis,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold crossed
  split <;> simp only [tally_eq,Nat.mul_eq,add_mul,sum_add_distrib,add_zero]

theorem axis_scale (A B r : ℕ) (f : ℕ → ℕ → ℕ) :
    axis A B (fun l s => r * f l s) = r * axis A B f := by
  simp only [axis,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold crossed
  split <;> simp only [tally_eq,Nat.mul_eq,mul_assoc,mul_sum,mul_zero]

theorem axis_sum (A B : ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    axis A B (fun l s => ∑ j ∈ S, f j l s) = ∑ j ∈ S, axis A B (f j) := by
  induction S using Finset.induction_on with
  | empty => simp [axis,crossed,tally_eq,Nat.mul_eq]
  | insert j S hj ih => simp only [sum_insert hj,axis_add,ih]

def indicator (l s j k : ℕ) : ℕ := if j = l ∧ k = s then 1 else 0

theorem axis_weigh (A B : ℕ) (f : ℕ → ℕ → ℕ) :
    axis A B f = ∑ l ∈ range 15, ∑ s ∈ range 15, f l s * axis A B (indicator l s) := by
  have E : axis A B f = axis A B (fun j k => ∑ l ∈ range 15, ∑ s ∈ range 15,
      f l s * indicator l s j k) := by
    refine axis_congr A B (fun j k hj hk => ?_)
    simp [indicator,ite_and,mul_ite,sum_ite_irrel,show j < 15 by omega,show k < 15 by omega]
  rw [E,axis_sum A B (range 15) (fun l j k => ∑ s ∈ range 15,
    f l s * indicator l s j k)]
  refine sum_congr rfl fun l _ => ?_
  rw [axis_sum A B (range 15) (fun s j k => f l s * indicator l s j k)]
  exact sum_congr rfl fun s _ => axis_scale A B _ _

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Propose the two-axis coefficients
-- once for the nine first-column count pairs.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset Terms Flow
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def rowPrice (left right : List (List Nat)) (A B l s : Nat) :=
  if A == 0 || A > B || A+B > 6 then 0 else
  ((List.range 8).map fun x =>
    let y := l-x
    if A > x || x > l || y > 7 || B > y then 0 else
      let g := Flow.choose l x
      let f := (left.getD (8*x+A) [])
      let h := (right.getD (8*y+B) [])
      ((List.range (x-A+1)).map fun D =>
        if D ≤ s && s-D ≤ y-B then g*f.getD D 0*h.getD (s-D) 0 else 0).sum).sum

def frontBlocks (w : Nat) : List (List Nat) :=
  let data := first w
  let left := data.map fun v => v.map (pack 832)
  let right := data.map fun v => v.map (pack (832*24))
  (List.range 360).map fun j =>
    (List.range 15).map (rowPrice left right (j/90) (j/15%6) (j%15))

-- 2026-12-19, Kasimir. Break each large coefficient into the same
-- 24-field slices used by the matrix. Skip empty slices and low zeros.
-- 2026-12-22: slice fields packed at the widest width; fieldSpread restores them.
def fStage (w h x : Nat) := Nat.land (Nat.lor x (Nat.shiftLeft x (h*(832-w))))
  (((2^26624-1)/(2^(1664*h)-1))*((2^(h*w)-1)*(1+2^(832*h))))

def fieldSpread (w z : Nat) :=
  fStage w 1 (fStage w 2 (fStage w 4 (fStage w 8 (fStage w 16 z))))

open Lean in
def blockNumeral (x : Nat) : Expr := Id.run do
  let mut acc := mkRawNatLit 0
  for i in [:x.log2 / 19968 + 1] do
    let y := (x >>> (19968*i)) % 2^19968
    let f := fun j => (y >>> (832*j)) % 2^832
    let w := (List.range 24).foldl (fun m j => max m (f j).log2) 0 + 1
    let z := (List.range 24).foldr (fun j t => (t <<< w) + f j) 0
    let e := if fieldSpread w z == y then mkApp2 (mkConst ``fieldSpread) (mkRawNatLit w) (mkRawNatLit z) else mkRawNatLit y
    if y != 0 then acc := mkApp2 (mkConst ``Nat.add) acc (mkApp2 (mkConst ``Nat.shiftLeft) e (mkRawNatLit (19968*i)))
  return acc

open Lean Elab Command in
elab "proposeBlocks " name:ident : command => do
  letI : P512G.Rl Nat := ⟨mkConst ``Nat, blockNumeral⟩
  Split.proofTable name.getId (frontBlocks entriesF)

proposeBlocks blockGrid

theorem source_count : blockGrid.length = 360 := by decide +kernel

end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Propose the two-axis coefficients
-- once for the nine first-column count pairs.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset Terms Flow
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable section

noncomputable def entry (A B l s : ℕ) :=
  High.Up.fetch (High.Up.fetch blockGrid (15*(6*A+B)+l) []) s 0

noncomputable def tab (A B l s : ℕ) :=
  tally 8 fun x => tally 8 fun y =>
    if Nat.beq (x+y) l && Nat.ble A x && Nat.ble B y then
      tally (y-B+1) fun H => tally (x-A+1) fun D =>
        if Nat.beq (D+H) s then vector A B x y D H else 0
    else 0

noncomputable def tableOK (A B : ℕ) :=
  High.Cache.scan 15 fun l => High.Cache.scan 15 fun s =>
    Nat.beq (entry A B l s) (tab A B l s)

theorem tab_eq (A B l s : ℕ) : tab A B l s = axis A B (indicator l s) := by
  simp only [tab,axis,tally_eq]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have h : x ≤ 7 := by have := mem_range.mp hx; omega
  have k : y ≤ 7 := by have := mem_range.mp hy; omega
  by_cases e : x+y = l <;>
    simp only [crossed,tally_eq,Nat.beq_eq,Nat.ble_eq,Bool.and_eq_true,h,k,e,
      true_and,and_true,false_and,Nat.mul_eq,indicator,ite_mul,one_mul,zero_mul,
      if_false,sum_const_zero,ite_self]

theorem fixed11 : tableOK 1 1 = true := by decide +kernel

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Apply the shared first-column table
-- with the exact remaining count coefficients at each load.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset Terms Flow
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem entry_eq (A B l s : ℕ) (h : tableOK A B = true) (hl : l < 15) (hs : s < 15) :
    entry A B l s = axis A B (indicator l s) := by
  rw [← tab_eq]
  have E := High.Cache.scanned (m:=15) (i:=l)
    (f:=fun a => High.Cache.scan 15 fun b => Nat.beq (entry A B a b) (tab A B a b)) h hl
  have H := High.Cache.scanned (m:=15) (i:=s)
    (f:=fun b => Nat.beq (entry A B l b) (tab A B l b)) E hs
  exact Nat.beq_eq.mp H

noncomputable def fromTable (U q A B Z i : ℕ) :=
  tally 15 fun l => tally 15 fun s =>
    force (rates U q A B Z i l s) fun k =>
      if Nat.beq k 0 then 0 else Nat.mul k (entry A B l s)

theorem fromTable_eq (U q A B Z i : ℕ) (h : tableOK A B = true)
    (ha : 0 < A) (hb : 0 < B) (hn : A+B+Z ≤ 7) :
    fromTable U q A B Z i = cacheEarly U q A B Z i := by
  refine Eq.trans ?_ (square_eq U q A B Z i ha hb hn)
  refine Eq.trans ?_ (axis_weigh A B (rates U q A B Z i)).symm
  simp only [fromTable,tally_eq,Radix.force_eq,Nat.beq_eq,Nat.mul_eq]
  refine sum_congr rfl fun l hl => sum_congr rfl fun s hs => ?_
  rw [entry_eq A B l s h (mem_range.mp hl) (mem_range.mp hs)]
  split
  next e => rw [e,zero_mul]
  · rfl

def AllQ := ∀ A B, 0 < A → A ≤ B → A+B ≤ 6 → tableOK A B = true

theorem fast_eq (c : ClassMap) (j U q u y p d e : ℕ) (v : Rows) (g : GridLaw)
    (hv : v = Radix.PairedRows.grids q 2 g 6) (hq : q ≤ 28) (hq' : AllQ) :
    condensed (fromTable U q) c j U q u y p d e v = price c j U q u y p d e v := by
  refine Eq.trans ?_ (condensed_eq c j U q u y p d e v g hv hq)
  simp only [condensed]
  refine congrArg (fun z => decideBill e z
    (Input.tickets p d (End.field 384 u) (End.field 384 y))) ?_
  refine walk_congr q (fun n i a b hn _ _ _ => ?_)
  split
  · simp only [altSubtotal,Radix.force_eq]
    split
    · rfl
    · refine congrArg (fun w => Nat.mul w
        (vertical79 (summedTail v q n i a b) (retained44 (summedTail v q n i a b)))) ?_
      refine gather_congr n (fun x y hx hy hxy => ?_)
      try dsimp only
      rw [fromTable_eq U q x y (n-x-y) i (hq' x y hx hy (by omega)) hx (by omega) (by omega)]
  · rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Check all nine first-plane blocks.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
noncomputable section
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

theorem fixed12 : tableOK 1 2 = true := by decide +kernel
theorem fixed13 : tableOK 1 3 = true := by decide +kernel
theorem fixed14 : tableOK 1 4 = true := by decide +kernel
theorem fixed15 : tableOK 1 5 = true := by decide +kernel
theorem fixed22 : tableOK 2 2 = true := by decide +kernel
theorem fixed23 : tableOK 2 3 = true := by decide +kernel
theorem fixed24 : tableOK 2 4 = true := by decide +kernel
theorem fixed33 : tableOK 3 3 = true := by decide +kernel

theorem shared_checked : AllQ := by
  intro x y hx hy hl
  have hx' : x ≤ 3 := by omega
  have hy' : y ≤ 6-x := by omega
  interval_cases x <;> interval_cases y
  exacts [fixed11,fixed12,fixed13,fixed14,fixed15,fixed22,fixed23,fixed24,fixed33]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Check disjoint marker classes
-- in separate kernel decisions and add their lower bounds.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
open Finset Terms Flow Radix.PairedRows
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def classes (q a : ℕ) : ClassMap := fun n i _ d =>
  if Nat.ble (d+2) n && Nat.ble a i then
    Nat.add (Nat.sub i a) (if Nat.beq n 6 then Nat.sub (Nat.sub q 1) a else 0)
  else 255

def row (U q a u y p d e : ℕ) (v : Rows) (j : ℕ) :=
  condensed (fromTable U q) (classes q a) j U q u y p d e v

def Covered (R : ℕ → ℕ) (u j x : ℕ) := x*u ≤ ∑ i ∈ range j, R i

theorem begin_row (R : ℕ → ℕ) (u : ℕ) : Covered R u 0 0 := by
  simp [Covered]

theorem next_row {R : ℕ → ℕ} {u j x : ℕ} (k : ℕ) (h : Covered R u j x)
    (e : k*u ≤ R j) : Covered R u (j+1) (x+k) := by
  rw [Covered,add_mul,sum_range_succ]
  exact Nat.add_le_add h e

theorem row_due (U q a u y p d e : ℕ) (v : Rows) (g : GridLaw)
    (hu : U ≤ 32) (hq : q ≤ 28) (hv : v = grids q 2 g 6) (hd : 0 < d)
    (hb : AllB U) {w j x z : ℕ} (h : Covered (row U q a u y p d e v) w j x)
    (hz : z ≤ x) : z*w ≤ pairedTest U q u y p d e v := by
  refine le_trans (Nat.mul_le_mul_right w hz) ?_
  refine le_trans h ?_
  refine le_trans ?_ (priceParts_le (classes q a) j U q u y p d e v g hu hq hv hd first_checked hb)
  refine sum_le_sum fun i _ => ?_
  exact (fast_eq (classes q a) i U q u y p d e v g hv hq shared_checked).le

end
end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. Expand a list of marker subtotals
-- into one kernel-checked inequality per class.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

open Lean Elab Command in
elab "markerSum " endName:ident R:ident u:ident "[" fields:num,* "]" : command => do
  let values := fields.getElems
  let label (j : Nat) := mkIdent (Name.mkSimple s!"{endName.getId}_step{j}")
  elabCommand (← `(theorem $(label 0):ident : Covered $R $u 0 0 := begin_row $R $u))
  let mut total := 0
  for i in [:values.size] do
    let x := values[i]!
    total := total + x.getNat
    let j := Syntax.mkNumLit (toString (i+1))
    let k := Syntax.mkNumLit (toString total)
    elabCommand (← `(theorem $(label (i+1)):ident : Covered $R $u $j $k :=
      next_row $x $(label i) (by decide +kernel)))
  let n := Syntax.mkNumLit (toString values.size)
  let t := Syntax.mkNumLit (toString total)
  elabCommand (← `(theorem $endName:ident : Covered $R $u $n $t := $(label values.size)))

namespace Pilot
def r (i : ℕ) := (i+1)*7
def s : ℕ := 7
markerSum issued r s [1,2,3]
theorem example_sum : Covered r s 3 6 := issued
end Pilot

end Pair54.Row.Live.ScoredOpening.Collect.Band.Proposal

-- 2026-12-18, Kasimir. The same lower-bound argument
-- connects each grouped witness with the live bill.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Pair54.Row.Live.ScoredOpening.Collect.Band
open Pair54.Row.Live.ScoredOpening.Collect.Terms
open ShrincsGolfCandidate.CodeW.Paired.Line
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def EarlyAt (k q U u y : ℕ) :=
  Bill.scaled (Repriced.merged k q) ≤ keptBill (U:=U) (q:=q)
    (nominal (WinH.numer k) (WinH.denom k) (marginal u) (marginal y))

def total (k U q a u y e : ℕ) (v : Flow.Rows) :=
  Proposal.row U q a u y (WinH.numer k) (WinH.denom k) e v

theorem reaches16 (q a u y e : ℕ) (g : GridLaw) (v : Flow.Rows) (lq : 2 ≤ q) (hq : q ≤ 28)
    (valid : Valid g) (hv : v = grids q 2 g 6) {j x : ℕ}
    (h : Proposal.Covered (total 0 16 q a u y e v) (8*unit24 16 q) j x)
    (hz : Repriced.merged 0 q ≤ x) : EarlyAt 0 q 16 u y := by
  have paid := Proposal.row_due 16 q a u y (WinH.numer 0) (WinH.denom 0) e v g
    (by decide) hq hv (by decide) Proposal.second16 h hz
  rw [pairedTest_eq 16 q u y _ _ e v g (by decide) hq hv] at paid
  exact ordered16 q g (WinH.numer 0) (WinH.denom 0) (marginal u) (marginal y)
    lq hq valid (by decide) _ e paid

theorem reaches32 (q a u y e : ℕ) (g : GridLaw) (v : Flow.Rows) (lq : 2 ≤ q) (hq : q ≤ 28)
    (valid : Valid g) (hv : v = grids q 2 g 6) {j x : ℕ}
    (h : Proposal.Covered (total 1 32 q a u y e v) (unit24 32 q) j x)
    (hz : Repriced.merged 1 q ≤ x) : EarlyAt 1 q 32 u y := by
  have paid := Proposal.row_due 32 q a u y (WinH.numer 1) (WinH.denom 1) e v g
    (by decide) hq hv (by decide) Proposal.second32 h hz
  rw [pairedTest_eq 32 q u y _ _ e v g (by decide) hq hv] at paid
  exact ordered32 q g (WinH.numer 1) (WinH.denom 1) (marginal u) (marginal y)
    lq hq valid (by decide) _ e paid

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch
