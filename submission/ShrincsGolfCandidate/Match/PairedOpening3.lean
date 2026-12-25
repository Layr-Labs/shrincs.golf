import ShrincsGolfCandidate.Match.PairedOpening2
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Pack the two joint opening tables,
-- the common suffix and a reversed credit table. Every score
-- lies in 0..124 and the stride is 125.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

abbrev Pair := Fin 24 × Fin 24
abbrev Spot := Fin 125 × Fin 125
abbrev Lane := Pair × Pair × Fin 79 × Spot

def corner (i : Pair) := i.1.val + 125*i.2.val
def diag (k : Fin 79) := 126*k.val
def back (u : Spot) := (124-u.1.val) + 125*(124-u.2.val)
def location (i : Lane) := corner i.1 + (corner i.2.1 + (diag i.2.2.1 + back i.2.2.2))
def target := 124 + 125*124

def pos (i j : Pair) (k : Fin 79) : Spot :=
  (⟨i.1.val+j.1.val+k.val, by omega⟩,⟨i.2.val+j.2.val+k.val, by omega⟩)

theorem location_hit (i j : Pair) (k : Fin 79) (u : Spot) :
    location (i,j,k,u) = target ↔ pos i j k = u := by
  simp only [location,corner,diag,back,target,pos,Prod.mk.injEq,Prod.ext_iff,Fin.ext_iff]
  omega

variable {α β : Type} [Fintype α] [Fintype β]

def poly (b : ℕ) (g v : α → ℕ) := ∑ x, (2^b)^(g x) * v x

theorem poly_mul (b : ℕ) (g v : α → ℕ) (h w : β → ℕ) :
    poly b g v * poly b h w = poly b
      (fun z : α × β => g z.1 + h z.2) (fun z => v z.1 * w z.2) := by
  simp only [poly,Fintype.sum_prod_type,pow_add,sum_mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

def weight (A B : Pair → ℕ) (C : Fin 79 → ℕ) (D : Spot → ℕ) (i : Lane) :=
  A i.1 * (B i.2.1 * (C i.2.2.1 * D i.2.2.2))

theorem weight_sum (A B : Pair → ℕ) (C : Fin 79 → ℕ) (D : Spot → ℕ) :
    ∑ i, weight A B C D i =
      (∑ i, A i) * ((∑ i, B i) * ((∑ i, C i) * (∑ i, D i))) := by
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,sum_mul,mul_sum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_sum,weight]

def evaluate (b : ℕ) (A B : Pair → ℕ) (C : Fin 79 → ℕ) (D : Spot → ℕ) :=
  End.field b
    (poly b corner A * (poly b corner B * (poly b diag C * poly b back D))) target

def charge (A B : Pair → ℕ) (C : Fin 79 → ℕ) (D : Spot → ℕ) :=
  ∑ i, ∑ j, ∑ k, A i * (B j * (C k * D (pos i j k)))

theorem evaluated (b : ℕ) (A B : Pair → ℕ) (C : Fin 79 → ℕ) (D : Spot → ℕ)
    (h : (∑ i, A i) * ((∑ i, B i) * ((∑ i, C i) * (∑ i, D i))) < 2^b) :
    evaluate b A B C D = charge A B C D := by
  rw [evaluate,poly_mul b diag,poly_mul b corner B,poly_mul b corner A]
  change End.field b (poly b location (weight A B C D)) target = _
  rw [poly,End.field_sum _ _ _ _ ((weight_sum A B C D).trans_lt h),charge,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  simp only [location_hit,sum_ite_eq,mem_univ,if_true,weight]

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Compute the reversed two-coordinate
-- discount with two outer products on the same row of prices.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def left (i : Fin 125) := 124-i.val
def right (i : Fin 125) := 125*(124-i.val)
def credit (n : ℕ) (p : Fin 125 → ℕ) (u : Spot) := n*n - p u.1*p u.2

def mirror (b n : ℕ) (p : Fin 125 → ℕ) :=
  poly b left (fun _ => n) * poly b right (fun _ => n) -
    poly b left p * poly b right p

theorem credit_le (n : ℕ) (p : Fin 125 → ℕ) :
    ∑ i, credit n p i ≤ 15625 * (n*n) := by
  refine le_trans (sum_le_sum (g:=fun _ => n*n) (fun i _ => Nat.sub_le _ _)) ?_
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_prod,Fintype.card_fin]

theorem mirror_eq (b n : ℕ) (p : Fin 125 → ℕ) (hp : ∀ i, p i ≤ n) :
    mirror b n p = poly b back (credit n p) := by
  rw [mirror,poly_mul,poly_mul]
  have E : poly b back (credit n p) +
      poly b back (fun v => p v.1 * p v.2) = poly b back (fun _ => n*n) := by
    simp only [poly,← sum_add_distrib,← mul_add,credit]
    exact sum_congr rfl fun v _ => by rw [Nat.sub_add_cancel (Nat.mul_le_mul (hp v.1) (hp v.2))]
  change poly b back (fun _ => n*n) - poly b back (fun v => p v.1 * p v.2) = _
  omega

def debit (b n : ℕ) (p : Fin 125 → ℕ) (A B : Pair → ℕ) (C : Fin 79 → ℕ) :=
  End.field b
    (poly b corner A * (poly b corner B * (poly b diag C * mirror b n p))) target

theorem debit_eq (b n : ℕ) (p : Fin 125 → ℕ) (hp : ∀ i, p i ≤ n)
    (A B : Pair → ℕ) (C : Fin 79 → ℕ)
    (h : (∑ i, A i) * ((∑ i, B i) * ((∑ i, C i) * (15625*(n*n)))) < 2^b) :
    debit b n p A B C = charge A B C (credit n p) := by
  rw [debit,mirror_eq _ _ _ hp]
  exact evaluated b A B C _ ((Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (credit_le n p)))).trans_lt h)

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Any upward dyadic tariff and lower
-- arrays certify a lower credit through the single integer field.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (joinMark pricedMark project)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def CoversRate (a : Fin 80 → ℚ) (n : ℕ) (p : Fin 125 → ℕ) :=
  ∀ i : Fin 125, a (ShrincsGolfCandidate.CodeW.Paired.Line.project (some i.val)) ≤ (p i : ℚ)/n ∧ p i ≤ n

theorem tariff_eq (a : Fin 80 → ℚ) (i j : Pair) (k : Fin 79) :
    tariff a k i j =
      1 - a (ShrincsGolfCandidate.CodeW.Paired.Line.project (some (pos i j k).1.val)) * a (ShrincsGolfCandidate.CodeW.Paired.Line.project (some (pos i j k).2.val)) := by
  have E (x y : Fin 24) : min 79 (x.val+y.val) = x.val+y.val := by omega
  simp only [tariff,shifted,pricedMark,joinMark,E,Option.map_some,pos]

theorem tariff_le (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (n : ℕ) (hn : 0 < n)
    (p : Fin 125 → ℕ) (hp : CoversRate a n p) (i j : Pair) (k : Fin 79) :
    (credit n p (pos i j k) : ℚ) / (n*n:ℚ) ≤ tariff a k i j := by
  rw [tariff_eq,credit,Nat.cast_sub (Nat.mul_le_mul (hp (pos i j k).1).2 (hp (pos i j k).2).2),
    Nat.cast_mul,Nat.cast_mul,sub_div,div_self (by positivity),← div_mul_div_comm]
  exact sub_le_sub_left (mul_le_mul (hp _).1 (hp _).1 (ha _).1 (by positivity)) 1

theorem hedge_swapped (a : Fin 80 → ℚ) (A B : PairFees) (C : Fin 79 → ℚ) :
    hedge a A B C =
      ∑ i, ∑ j, ∑ k, A i * (B j * (C k * tariff a k i j)) := by
  simp only [hedge,couple,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

def Lower {α : Type} (x : ℕ) (u : α → ℕ) (U : α → ℚ) :=
  ∀ i, (u i:ℚ) / x ≤ U i

theorem charge_le (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (n : ℕ) (hn : 0 < n)
    (p : Fin 125 → ℕ) (hp : CoversRate a n p) (x y z : ℕ)
    (A B : Pair → ℕ) (C : Fin 79 → ℕ) (u v : PairFees) (w : Fin 79 → ℚ)
    (hu : Lower x A u) (hv : Lower y B v) (hw : Lower z C w) :
    (charge A B C (credit n p) : ℚ) / (x*(y*(z*(n*n:ℚ)))) ≤ hedge a u v w := by
  rw [hedge_swapped,charge]
  simp only [Nat.cast_sum,sum_div]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  simp only [Nat.cast_mul]
  rw [← div_mul_div_comm,← div_mul_div_comm,← div_mul_div_comm]
  have e := tariff_le a ha n hn p hp i j k
  have H := (show (0:ℚ) ≤ A i / (x:ℚ) by positivity).trans (hu i)
  have G := (show (0:ℚ) ≤ B j / (y:ℚ) by positivity).trans (hv j)
  have F := (show (0:ℚ) ≤ C k / (z:ℚ) by positivity).trans (hw k)
  exact mul_le_mul (hu i) (mul_le_mul (hv j) (mul_le_mul (hw k) e (by positivity) F)
    (by positivity) G) (by positivity) H

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Upper tariffs with one unit of
-- directed rounding, including the fallback score.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open ShrincsGolfCandidate.CodeW.Paired.Line (nominal project nominal_range)
open ShrincsGolfCandidate.CodeW.PathClip (paidRate)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def upper (n p d m v : ℕ) :=
  if v = 0 then n else min n (n*p*m/(v*d)+1)

theorem upper_ok (n p d m v : ℕ) (hn : 0 < n) (hd : 0 < d) :
    paidRate p d m v ≤ (upper n p d m v : ℚ)/n ∧ upper n p d m v ≤ n := by
  by_cases hv : v = 0
  · simp [hv,upper,paidRate,div_self (by positivity : (n:ℚ) ≠ 0)]
  have hv' : 0 < (v:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hv
  have K : 0 < v*d := Nat.mul_pos (Nat.pos_of_ne_zero hv) hd
  have H (a b : ℕ) (hb : 0 < b) : a ≤ (a/b+1)*b := by
    have ht := Nat.mod_add_div a b
    have := Nat.mod_lt a hb
    rw [add_mul,one_mul,mul_comm (a/b)]
    omega
  rw [paidRate,if_neg hv'.ne',upper,if_neg hv]
  refine ⟨?_,min_le_left _ _⟩
  rcases le_total n (n*p*m/(v*d)+1) with e|e
  · rw [min_eq_left e,div_self (by positivity)]
    exact min_le_left _ _
  rw [min_eq_right e]
  refine (min_le_right _ _).trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
  rw [mul_comm _ (n:ℚ),← mul_assoc]
  exact_mod_cast H (n*p*m) (v*d) K

def ticket (n p d : ℕ) (m v : Fin 79 → ℕ) (j : Fin 125) :=
  if h : j.val < 79 then upper n p d (m ⟨j,h⟩) (v ⟨j,h⟩) else n

theorem ticket_ok (n p d : ℕ) (m v : Fin 79 → ℕ) (hn : 0 < n) (hd : 0 < d) :
    CoversRate (nominal p d m v) n (ticket n p d m v) := by
  intro i
  rw [ShrincsGolfCandidate.CodeW.Paired.Line.project,ticket]
  split
  next h => exact upper_ok n p d (m ⟨i,h⟩) (v ⟨i,h⟩) hn hd
  next h =>
    rw [div_self (by positivity)]
    exact ⟨(nominal_range _ _ _ _ _).2,le_rfl⟩

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. End-to-end certificate from packed
-- dyadic lower histograms to the true common-suffix credit.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (nominal nominal_range)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def safe (b n : ℕ) (A B : Pair → ℕ) (C : Fin 79 → ℕ) :=
  (∑ i, A i) * ((∑ i, B i) * ((∑ i, C i) * (15625*(n*n)))) < 2^b

theorem approved (b n p d : ℕ) (m v : Fin 79 → ℕ) (hn : 0 < n) (hd : 0 < d) (x y z : ℕ)
    (A B : Pair → ℕ) (C : Fin 79 → ℕ) (u w : PairFees) (t : Fin 79 → ℚ)
    (hu : Lower x A u) (hw : Lower y B w) (ht : Lower z C t) (h : safe b n A B C) :
    (debit b n (ticket n p d m v) A B C : ℚ) / (x*(y*(z*(n*n:ℚ)))) ≤
      hedge (nominal p d m v) u w t := by
  have K := ticket_ok n p d m v hn hd
  rw [debit_eq _ _ _ (fun i => (K i).2) _ _ _ h]
  exact charge_le _ (nominal_range _ _ _ _) _ hn _ K _ _ _ _ _ _ _ _ _ hu hw ht

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Apply the suffix histogram once per
-- total incoming population and low and direct counts.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

abbrev Suffix := Fin 79 → ℚ
def sampleRow (q : ℕ) (g : GridLaw) (i : Fin 79) : Ledger :=
  fun p d h o => rows q g (coordinate p d h o) i

def suffixTable (q : ℕ) (g : GridLaw) (p n m o : ℕ) : Suffix :=
  fun i => localFee (sampleRow q g i) p n m o

theorem suffix_linear (q : ℕ) (g : GridLaw) (a : Fin 80 → ℚ) (A B : PairFees)
    (w p n m o : ℕ) :
    localFee (broadcast q g a A B w) p n m o =
      hedge a A B (suffixTable q g p n m o) / 512^(4+w) := by
  let c := couple a
  let R (i : Fin 79) := c i A B
  have E (d r s : ℕ) :
      broadcast q g a A B w p d r s =
        ∑ i, R i * rows q g (coordinate p d r s) i / 512^(4+w) := by
    simp only [broadcast,hedge,sum_div,R,c]
  simp only [localFee,distributeFee,E,mul_sum]
  simp only [hedge,suffixTable,localFee,distributeFee,sampleRow,mul_sum,sum_div]
  rw [sum_comm (s := (univ : Finset (Fin 79)))]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm (s := (univ : Finset (Fin 79)))]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm (s := (univ : Finset (Fin 79)))]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  unfold R c
  ring

def tailRow (q : ℕ) (g : GridLaw) (n i p d : ℕ) :=
  suffixTable q g p i (q-n-i+d) (n-p-d)

theorem tail_reindex (q x y z X D Y H r d : ℕ) (e : x+y ≤ q)
    (hx : X+D ≤ x) (hy : Y+H ≤ y) (hz : z ≤ q-x-y) (hr : r ≤ q-x-y-z) :
    x-X-D+(y-Y-H)+d+(q-x-y-z-r) =
      q-(X+Y+z)-(D+H+r)+d := by
  omega

def background (U c h : ℕ) :=
  (c.choose h : ℚ)*(popLow U:ℚ)^h*((6*popScale U:ℕ):ℚ)^(c-h)

theorem perPair_sum (U q : ℕ) (g : GridLaw) (a : Fin 80 → ℚ) (x y z X D Y H : ℕ)
    (A B : PairFees) (p d : ℕ) (e : x+y ≤ q) (hx : X+D ≤ x)
    (hy : Y+H ≤ y) (hz : z ≤ q-x-y) :
    perPair U q g a x y (q-x-y) z X D Y H A p d B =
      ∑ r ∈ range (q-x-y-z+1), background U (q-x-y-z) r *
        (hedge a A B (tailRow q g (X+Y+z) (D+H+r) p d) /
          512^(4+(x+y+X+Y))) := by
  unfold perPair pointMap
  change area U (D+H) (x-X-D+(y-Y-H)) (q-x-y-z) p d (X+Y+z-p-d)
    (broadcast q g a A B (x+y+X+Y)) = _
  rw [area]
  refine sum_congr rfl fun r hr => ?_
  rw [suffix_linear,tail_reindex _ _ _ _ _ _ _ _ _ _ e hx hy hz
    (Nat.le_of_lt_succ (mem_range.mp hr))]
  rfl

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Index the active second shapes by
-- direct left, direct right, shared and nearby counts.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

abbrev Core := ℕ × ℕ × ℕ × ℕ
def incoming (c : Core) := c.1 + c.2.1 + c.2.2.1
def indexSet (q : ℕ) :=
  ((range 8) ×ˢ ((range 8) ×ˢ ((range 8) ×ˢ (range (q+1))))).filter fun c =>
    0 < c.1 ∧ 0 < c.2.1 ∧ incoming c ≤ 7 ∧ incoming c + c.2.2.2 ≤ q

def payLane (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) (c : Core) :
    PairFees →ₗ[ℚ] ℚ :=
  ∑ p ∈ range (incoming c+1), ∑ d ∈ range (incoming c-p+1),
    hedgeLeft a (rearBin U s t c.1 c.2.1 c.2.2.1 p d)
      (tailRow q g (incoming c) c.2.2.2 p d)

theorem index_mem (q x y z X D Y H r : ℕ) (e : x+y ≤ q)
    (hx : X+D ≤ x) (hy : Y+H ≤ y) (hz : z ≤ q-x-y) (hr : r ≤ q-x-y-z)
    (h : counts x y X Y z) :
    (X,Y,z,D+H+r) ∈ indexSet q := by
  unfold counts at h
  refine Finset.mem_filter.mpr ⟨?_,?_⟩
  · have h1 : X ∈ range 8 := mem_range.mpr (by omega)
    have h2 : Y ∈ range 8 := mem_range.mpr (by omega)
    have h3 : z ∈ range 8 := mem_range.mpr (by omega)
    have h4 : D+H+r ∈ range (q+1) := mem_range.mpr (by omega)
    exact Finset.mem_product.mpr ⟨h1, Finset.mem_product.mpr
      ⟨h2, Finset.mem_product.mpr ⟨h3,h4⟩⟩⟩
  · simp only [incoming]
    omega

theorem payLane_eq (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) (c : Core)
    (A : PairFees) :
    payLane U q g s t a c A =
      range2 (incoming c) fun p d =>
        hedge a A (rearBin U s t c.1 c.2.1 c.2.2.1 p d)
          (tailRow q g (incoming c) c.2.2.2 p d) := by
  simp only [payLane,range2,LinearMap.sum_apply]
  rfl

theorem compressed_active (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (x y z X D Y H : ℕ) (A : PairFees) (e : x+y ≤ q) (hx : X+D ≤ x)
    (hy : Y+H ≤ y) (hz : z ≤ q-x-y) (h : counts x y X Y z) :
    compressed U q g s t a x y (q-x-y) z X D Y H A =
      ∑ r ∈ range (q-x-y-z+1), background U (q-x-y-z) r *
        (payLane U q g s t a (X,Y,z,D+H+r) A / 512^(4+(x+y+X+Y))) := by
  rw [compressed,if_pos h]
  simp only [range2,payLane_eq,incoming,sum_div,mul_sum]
  rw [sum_comm (s := range (q-x-y-z+1))]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm (s := range (q-x-y-z+1))]
  refine sum_congr rfl fun d _ => ?_
  exact perPair_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e hx hy hz

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Accumulate all first-root
-- multiplicities before reading a second-column array.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

abbrev Accounts := Core → PairFees

def invoiceAll (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) :
    Accounts →ₗ[ℚ] ℚ :=
  ∑ c ∈ indexSet q, (payLane U q g s t a c).comp (LinearMap.proj c)

def single (c : Core) (A : PairFees) : Accounts := fun j => if c = j then A else 0

theorem single_bill (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (c : Core) (hc : c ∈ indexSet q) (A : PairFees) :
    invoiceAll U q g s t a (single c A) = payLane U q g s t a c A := by
  simp only [invoiceAll,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,single]
  rw [sum_eq_single_of_mem c hc]
  · simp
  · intro j _ hj
    rw [if_neg (Ne.symm hj),map_zero]

def allocate (U q x y z X D Y H : ℕ) (A : PairFees) : Accounts :=
  if counts x y X Y z then
    ∑ r ∈ range (q-x-y-z+1), (background U (q-x-y-z) r / 512^(4+(x+y+X+Y))) •
      single (X,Y,z,D+H+r) A
  else 0

theorem allocate_eq (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (x y z X D Y H : ℕ) (A : PairFees) (e : x+y ≤ q) (hx : X+D ≤ x)
    (hy : Y+H ≤ y) (hz : z ≤ q-x-y) :
    invoiceAll U q g s t a (allocate U q x y z X D Y H A) =
      compressed U q g s t a x y (q-x-y) z X D Y H A := by
  rw [allocate]
  split
  next h =>
    rw [compressed_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ e hx hy hz h,map_sum]
    refine sum_congr rfl fun r hr => ?_
    have hc := index_mem _ _ _ _ _ _ _ _ r e hx hy hz (Nat.le_of_lt_succ (mem_range.mp hr)) h
    rw [map_smul,single_bill _ _ _ _ _ _ _ hc,smul_eq_mul]
    ring
  next h => rw [map_zero,compressed,if_neg h]

def prepay (U q x y X D Y H : ℕ) :=
  ∑ z ∈ range (q-x-y+1), splitWeight U (q-x-y) z •
    allocate U q x y z X D Y H (jointFees (firstBin x X D) (firstBin y Y H))

theorem prepay_eq (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (x y X D Y H : ℕ) (e : x+y ≤ q) (hx : X+D ≤ x) (hy : Y+H ≤ y) :
    invoiceAll U q g s t a (prepay U q x y X D Y H) =
      compressionSum U q g s t a x y (q-x-y) X D Y H
        (jointFees (firstBin x X D) (firstBin y Y H)) := by
  simp only [prepay,map_sum,map_smul,compressionSum,LinearMap.sum_apply,LinearMap.smul_apply]
  refine sum_congr rfl fun z hz => ?_
  rw [compression_eq,allocate_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ e hx hy
    (Nat.le_of_lt_succ (mem_range.mp hz))]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. One bill entry for each active
-- second count and arriving background population.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def firstSlice (U q x y : ℕ) :=
  ∑ Y ∈ range (y+1), ∑ H ∈ range (y-Y+1),
    ∑ X ∈ range (x+1), ∑ D ∈ range (x-X+1), prepay U q x y X D Y H

theorem slice_bill (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (x y : ℕ) (e : x+y ≤ q) :
    invoiceAll U q g s t a (firstSlice U q x y) = grouped U q g s t a x y := by
  simp only [firstSlice,map_sum,grouped,range2]
  refine sum_congr rfl fun Y hY => sum_congr rfl fun H hH =>
    sum_congr rfl fun X hX => sum_congr rfl fun D hD => ?_
  simp only [mem_range] at hY hH hX hD
  exact prepay_eq _ _ _ _ _ _ _ _ _ _ _ _ e (by omega) (by omega)

def firstAll (U q : ℕ) :=
  ∑ x ∈ range (q+1), ∑ y ∈ range (q-x+1),
    ((weight q x y:ℚ) / (U*256:ℚ)^q) • firstSlice U q x y

theorem full_bill (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) :
    invoiceAll U q g s t a (firstAll U q) = groupedTotal U q g s t a := by
  simp only [firstAll,map_sum,map_smul,smul_eq_mul,groupedTotal,range2,sum_div]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  simp only [mem_range] at hx hy
  rw [slice_bill _ _ _ _ _ _ _ _ (by omega),div_mul_eq_mul_div]

def booked (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) :=
  ∑ c ∈ indexSet q, range2 (incoming c) fun p d =>
    hedge a (firstAll U q c) (rearBin U s t c.1 c.2.1 c.2.2.1 p d)
      (tailRow q g (incoming c) c.2.2.2 p d)

theorem booked_eq (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    total U q g s t a = booked U q g s t a := by
  rw [grouped_eq _ _ _ _ _ _ ha,← full_bill]
  simp only [booked,invoiceAll,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    payLane_eq]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Empty sub-certificates may be
-- supplied for any subset of the nonnegative opening arrays.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

theorem enum_coord {ι : Type} (n : ℕ) (g : Shape → ι → ℚ) (i : ι) :
    enumerate n g i = enumerate n fun v => g v i := by
  simp only [enumerate,← nsmul_eq_mul,Finset.sum_apply,Pi.smul_apply]

theorem enum_nn {ι : Type} (n : ℕ) (g : Shape → ι → ℚ)
    (h : ∀ v, size v = n → ∀ i, 0 ≤ g v i) (i : ι) :
    0 ≤ enumerate n g i := by
  rw [enum_coord]
  have E : enumerate n (fun _ => (0:ℚ)) = 0 := by simp [enumerate]
  exact E.symm.le.trans (enum_le n (f:=fun _ => 0) (g:=fun v => g v i) (fun v hv => h v hv i))

theorem first_nn (x X D : ℕ) (hx : x ≤ 7) (i : Fin 24) : 0 ≤ firstBin x X D i := by
  unfold firstBin bin
  refine enum_nn x _ (fun u hu j => ?_) _
  split
  · have H : 0 ≤ firstWeight u := by unfold firstWeight; positivity
    exact mul_nonneg H (fees_nn _ _ (by decide : (0:Fin 15).val < 2) _ _ (hu.le.trans hx) j)
  · exact le_rfl

theorem rear_nn (U : ℕ) (s t : Bool) (x y z p d : ℕ) (h : x+y+z ≤ 7)
    (b : Fin 24 × Fin 24) : 0 ≤ rearBin U s t x y z p d b := by
  simp only [rearBin,Finset.sum_apply]
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun l _ =>
    enum_nn x _ (fun X hX v => enum_nn y _ (fun Y hY w =>
      enum_nn z _ (fun Z _ c => ?_) w) v) _
  split
  · simp only [rearFees,Pi.smul_apply,smul_eq_mul,nextPair,jointFees]
    refine mul_nonneg (by positivity) (mul_nonneg ?_ ?_)
    · exact fees_nn U s (r:=1) (by decide) _ X (by omega) _
    · exact fees_nn U t (r:=1) (by decide) _ Y (by omega) _
  · exact le_rfl

theorem suffix_nn (q : ℕ) (g : GridLaw) (n i p d : ℕ) (k : Fin 79) :
    0 ≤ tailRow q g n i p d k := by
  unfold tailRow suffixTable localFee
  refine sum_nonneg fun j _ => mul_nonneg (by positivity) ?_
  unfold distributeFee
  refine sum_nonneg fun v _ => mul_nonneg (by positivity)
    (sum_nonneg fun w _ => mul_nonneg (by positivity) ?_)
  unfold sampleRow rows
  positivity

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Any dropped count remains available
-- to the gross charge. Only the retained terms earn credits.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (credit_nonneg)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

theorem deposit_nn (U q x y X D Y H : ℕ) (c : Core) (b : Fin 24 × Fin 24) :
    0 ≤ prepay U q x y X D Y H c b := by
  simp only [prepay,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_nonneg fun z _ => mul_nonneg (by unfold splitWeight; positivity) ?_
  unfold allocate
  split
  next h =>
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine sum_nonneg fun r _ => mul_nonneg (by unfold background; positivity) ?_
    unfold single
    split
    · exact mul_nonneg (first_nn _ _ _ h.1.2 b.1) (first_nn _ _ _ h.2.1.2 b.2)
    · exact le_rfl
  · exact le_rfl

theorem firstAll_nn (U q : ℕ) (c : Core) (b : Fin 24 × Fin 24) :
    0 ≤ firstAll U q c b := by
  simp only [firstAll,firstSlice,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (by positivity) ?_
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => deposit_nn _ _ _ _ _ _ _ _ _ _

theorem recorded_nn (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (c : Core) (hc : c ∈ indexSet q) (p d : ℕ) :
    0 ≤ hedge a (firstAll U q c) (rearBin U s t c.1 c.2.1 c.2.2.1 p d)
      (tailRow q g (incoming c) c.2.2.2 p d) := by
  have H := (mem_filter.mp hc).2.2.2.1
  refine sum_nonneg fun k _ => mul_nonneg ?_ (suffix_nn _ _ _ _ _ _ _)
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (credit_nonneg a ha _ _ _)
      (mul_nonneg (firstAll_nn U q c i) (rear_nn U s t _ _ _ p d H j))

def limited (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ) (L : ℕ) :=
  ∑ c ∈ (indexSet q).filter (fun c => incoming c ≤ L), range2 (incoming c) fun p d =>
    hedge a (firstAll U q c) (rearBin U s t c.1 c.2.1 c.2.2.1 p d)
      (tailRow q g (incoming c) c.2.2.2 p d)

theorem limited_le (U q : ℕ) (g : GridLaw) (s t : Bool) (a : Fin 80 → ℚ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (L : ℕ) :
    limited U q g s t a L ≤ total U q g s t a := by
  rw [booked_eq _ _ _ _ _ _ ha]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c hc _ =>
    sum_nonneg fun p _ => sum_nonneg fun d _ => recorded_nn U q g s t a ha c hc p d

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Apply the common integer tariff to an
-- explicitly retained set of joint price histograms.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset Terms
open ShrincsGolfCandidate.CodeW.Paired.Line (nominal nominal_range)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

structure Histograms where
  x : ℕ
  y : ℕ
  z : ℕ
  A : Core → Pair → ℕ
  B : ℕ → ℕ → ℕ → ℕ → ℕ → Pair → ℕ
  C : ℕ → ℕ → ℕ → ℕ → Fin 79 → ℕ

namespace Histograms

def keys (q L : ℕ) := (indexSet q).filter fun c => incoming c ≤ L

def right (h : Histograms) (c : Core) (i j : ℕ) := h.B c.1 c.2.1 c.2.2.1 i j
def below (h : Histograms) (c : Core) (i j : ℕ) := h.C (incoming c) c.2.2.2 i j

def Ok (h : Histograms) (b n L U q : ℕ) (g : GridLaw) (s t : Bool) :=
  ∀ c ∈ keys q L, ∀ i j, i+j ≤ incoming c →
    Lower h.x (h.A c) (firstAll U q c) ∧
    Lower h.y (h.right c i j) (rearBin U s t c.1 c.2.1 c.2.2.1 i j) ∧
    Lower h.z (h.below c i j) (tailRow q g (incoming c) c.2.2.2 i j) ∧
    safe b n (h.A c) (h.right c i j) (h.below c i j)

def net (h : Histograms) (b n L q : ℕ) (r : Fin 125 → ℕ) :=
  ∑ c ∈ keys q L, ∑ i ∈ range (incoming c+1), ∑ j ∈ range (incoming c-i+1),
    debit b n r (h.A c) (h.right c i j) (h.below c i j)

theorem priced (h : Histograms) (b n L U q p d : ℕ) (g : GridLaw) (s t : Bool)
    (m v : Fin 79 → ℕ) (hn : 0 < n) (hd : 0 < d) (ok : h.Ok b n L U q g s t) :
    (h.net b n L q (ticket n p d m v) : ℚ) / (h.x*(h.y*(h.z*(n*n:ℚ)))) ≤
      total U q g s t (nominal p d m v) := by
  refine le_trans ?_ (limited_le U q g s t _ (nominal_range _ _ _ _) L)
  simp only [limited,range2,net,Nat.cast_sum,sum_div]
  refine sum_le_sum fun c hc => sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  simp only [mem_range] at hi hj
  obtain ⟨hl,hr,ht,H⟩ := ok c hc i j (by omega)
  exact approved b n p d m v hn hd _ _ _ _ _ _ _ _ _ hl hr ht H

end Histograms
end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Natural-number score and occupancy
-- tables agree entry by entry with their rational versions.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def feeN (U : ℕ) (s : Bool) (r : Fin 15) (m : Finset ℕ) (u : Shape) (i : Fin 24) :=
  (unpacked (fastPrice U s r m u) i).toNat

theorem fee_cast (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (m : Finset ℕ) (u : Shape) (h : size u ≤ 7) (i : Fin 24) :
    (feeN U s r m u i : ℚ) = fees U s r m u i := by
  have H := fees_nn U s hr m u h i
  unfold fees at H
  have h' : (0 : ℤ) ≤ unpacked (fastPrice U s r m u) i := by exact_mod_cast H
  rw [feeN,fees,← Int.cast_natCast,Int.toNat_of_nonneg h']

def enumerateN (n : ℕ) (g : Shape → ℕ) :=
  ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
  ∑ c ∈ range (n-a-b+1), ∑ d ∈ range (n-a-b-c+1),
    ways n a b c d * g ![n-a-b-c-d,d,c,b,a]

theorem enumerate_cast (n : ℕ) (g : Shape → ℕ) :
    (enumerateN n g : ℚ) = enumerate n fun v => (g v:ℚ) := by
  simp only [enumerateN,enumerate,Nat.cast_sum,Nat.cast_mul]

def firstN (x X D : ℕ) (i : Fin 24) :=
  enumerateN x fun u => if u 4 = X ∧ near u = D then
    factor u * 2^outer u * feeN 16 false 0 ∅ u i else 0

theorem first_cast (x X D : ℕ) (h : x ≤ 7) (i : Fin 24) :
    (firstN x X D i : ℚ) = firstBin x X D i := by
  rw [firstN,enumerate_cast,firstBin,bin,enum_coord]
  refine enum_congr _ fun u hu => ?_
  split
  · simp only [leadFees,firstWeight,firstFees,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,fee_cast 16 false (r:=0) (by decide) ∅ u (hu.le.trans h) i]
  · simp

def rearN (U : ℕ) (s t : Bool) (x y z p d : ℕ) (b : Fin 24 × Fin 24) :=
  ∑ i : Bool, ∑ j : Bool, ∑ l : Bool,
    enumerateN x fun X => enumerateN y fun Y => enumerateN z fun Z =>
      if (X+Y+Z) 4 = p ∧ (X+Y+Z) 0 = d then
        multiplicity i j l (X+Y+Z) *
          (feeN U s 1 (bits i j l) X b.1 * feeN U t 1 (bits i j l) Y b.2)
      else 0

theorem rear_cast (U : ℕ) (s t : Bool) (x y z p d : ℕ) (h : x+y+z ≤ 7)
    (b : Fin 24 × Fin 24) :
    (rearN U s t x y z p d b : ℚ) = rearBin U s t x y z p d b := by
  simp only [rearN,rearBin,Nat.cast_sum,enumerate_cast,Finset.sum_apply,enum_coord]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
    enum_congr _ fun X hX => enum_congr _ fun Y hY => enum_congr _ fun Z hZ => ?_
  split
  · simp only [rearFees,Pi.smul_apply,smul_eq_mul,nextPair,jointFees,Nat.cast_mul,
      fee_cast U s (r:=1) (by decide) _ X (by omega),
      fee_cast U t (r:=1) (by decide) _ Y (by omega)]
  · simp

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Accumulate exact first fees on
-- denominator (256 U)^q times the common rank scale.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable

def splitN (U k z : ℕ) := k.choose z * popScale U^z
def crowdN (U c h : ℕ) := c.choose h * popLow U^h * (6*popScale U)^(c-h)

def allocateN (U q x y z X D Y H : ℕ) (c : Core) (b : Fin 24 × Fin 24) :=
  if counts x y X Y z then
    ∑ r ∈ range (q-x-y-z+1), crowdN U (q-x-y-z) r * 512^(21-(x+y+X+Y)) *
      (if (X,Y,z,D+H+r) = c then firstN x X D b.1 * firstN y Y H b.2 else 0)
  else 0

def prepayN (U q x y X D Y H : ℕ) (c : Core) (b : Fin 24 × Fin 24) :=
  ∑ z ∈ range (q-x-y+1), splitN U (q-x-y) z * allocateN U q x y z X D Y H c b

theorem power_scale (x y X Y z : ℕ) (h : counts x y X Y z) :
    (512:ℚ)^(21-(x+y+X+Y)) / 512^25 = 1 / 512^(4+(x+y+X+Y)) := by
  have H : 21-(x+y+X+Y)+(4+(x+y+X+Y)) = 25 := by unfold counts at h; omega
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul,← pow_add,H]

theorem allocate_cast (U q x y z X D Y H : ℕ) (c : Core) (b : Fin 24 × Fin 24) :
    (allocateN U q x y z X D Y H c b : ℚ) / 512^25 =
      allocate U q x y z X D Y H (jointFees (firstBin x X D) (firstBin y Y H)) c b := by
  rw [allocateN,allocate]
  split
  next h =>
    simp only [Nat.cast_sum,sum_div,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine sum_congr rfl fun r _ => ?_
    unfold single
    split
    · simp only [jointFees,crowdN,background,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        first_cast x X D h.1.2 b.1,first_cast y Y H h.2.1.2 b.2]
      rw [mul_div_right_comm,mul_div_assoc,power_scale x y X Y z h]
      ring
    · simp
  · simp

theorem prepay_cast (U q x y X D Y H : ℕ) (c : Core) (b : Fin 24 × Fin 24) :
    (prepayN U q x y X D Y H c b : ℚ) / 512^25 = prepay U q x y X D Y H c b := by
  simp only [prepayN,prepay,Nat.cast_sum,sum_div,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [Nat.cast_mul,mul_div_assoc,allocate_cast]
  simp only [splitN,splitWeight,Nat.cast_mul,Nat.cast_pow]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Only the common dyadic suffix grid
-- is rounded. All subsequent binomial sums are exact integers.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def mixedN (q : ℕ) (g : GridLaw) (i : Fin 79) (p d n m o : ℕ) :=
  ∑ r ∈ range (n+1), (n.choose r * 8^(n-r)) *
    ∑ s ∈ range (m+1), (m.choose s * 7^(m-s)) *
      Radix.lookup 7 i.val (grids q 2 g 6) (coordinate p d (r+s) (n-r+(m-s)+o))

def localN (q : ℕ) (g : GridLaw) (i : Fin 79) (p n m o : ℕ) :=
  ∑ d ∈ range (n+1), (n.choose d * 7^(n-d)) * mixedN q g i p d (n-d) m o

def tailN (q : ℕ) (g : GridLaw) (n i p d : ℕ) (k : Fin 79) :=
  localN q g k p i (q-n-i+d) (n-p-d)

theorem tail_cast (q : ℕ) (g : GridLaw) (n i p d : ℕ) (k : Fin 79) :
    (tailN q g n i p d k : ℚ) / 2^196 = tailRow q g n i p d k := by
  simp only [tailN,tailRow,suffixTable,localN,mixedN,localFee,distributeFee,
    sampleRow,rows,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_div_assoc,← sum_div]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Exact natural-number inputs for
-- the signed joint price calculation.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def firstSliceN (U q x y : ℕ) (c : Core) (b : Fin 24 × Fin 24) :=
  ∑ Y ∈ range (y+1), ∑ H ∈ range (y-Y+1),
    ∑ X ∈ range (x+1), ∑ D ∈ range (x-X+1), prepayN U q x y X D Y H c b

theorem slice_cast (U q x y : ℕ) (c : Core) (b : Fin 24 × Fin 24) :
    (firstSliceN U q x y c b : ℚ) / 512^25 = firstSlice U q x y c b := by
  simp only [firstSliceN,firstSlice,Nat.cast_sum,sum_div,Finset.sum_apply,prepay_cast]

def firstAllN (U q : ℕ) (c : Core) (b : Fin 24 × Fin 24) :=
  ∑ x ∈ range (q+1), ∑ y ∈ range (q-x+1), weight q x y * firstSliceN U q x y c b

def scale (U q : ℕ) := (U*256)^q * 512^25

theorem firstAll_cast (U q : ℕ) (c : Core) (b : Fin 24 × Fin 24) :
    (firstAllN U q c b : ℚ) / scale U q = firstAll U q c b := by
  simp only [firstAllN,firstAll,Nat.cast_sum,sum_div,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← div_mul_div_comm,slice_cast]

def book (U q : ℕ) (g : GridLaw) (s t : Bool) : Band.Histograms where
  x := scale U q
  y := 1
  z := 2^196
  A := firstAllN U q
  B := rearN U s t
  C := tailN q g

def Room (U q : ℕ) (g : GridLaw) (s t : Bool) (b n L : ℕ) :=
  ∀ c ∈ Band.Histograms.keys q L, ∀ i j, i+j ≤ incoming c →
    Band.safe b n (firstAllN U q c) (rearN U s t c.1 c.2.1 c.2.2.1 i j)
      (tailN q g (incoming c) c.2.2.2 i j)

theorem book_ok (U q : ℕ) (g : GridLaw) (s t : Bool) (b n L : ℕ)
    (h : Room U q g s t b n L) :
    (book U q g s t).Ok b n L U q g s t := by
  intro c hc i j hj
  have H : incoming c ≤ 7 := (mem_filter.mp (mem_filter.mp hc).1).2.2.2.1
  refine ⟨fun v => (firstAll_cast U q c v).le,fun v => ?_,fun k => ?_,h c hc i j hj⟩
  · change (rearN U s t c.1 c.2.1 c.2.2.1 i j v : ℚ) / (↑(1:ℕ):ℚ) ≤ _
    rw [Nat.cast_one,div_one,rear_cast _ _ _ _ _ _ _ _ H]
  · change (tailN q g (incoming c) c.2.2.2 i j k : ℚ) / (↑(2^196:ℕ):ℚ) ≤ _
    rw [Nat.cast_pow,Nat.cast_ofNat,tail_cast]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Bound the total capacity used by the
-- exact natural-number accumulators, including signed CDF digits.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

theorem fee_cap (U : ℕ) (s : Bool) {r : Fin 15} (hr : r.val < 2)
    (m : Finset ℕ) (u : Shape) (h : size u ≤ 7) (i : Fin 24) :
    feeN U s r m u i ≤ 2^90 := by
  have E (j : Fin 24) := price_bound U s j hr m u h
  rw [feeN,fast_eq,packed_price,packed_read _ E]
  have H := (abs_le.mp (E i)).2
  omega

theorem enumN_cap (n m : ℕ) (g : Shape → ℕ)
    (h : ∀ u, size u = n → g u ≤ m) :
    enumerateN n g ≤ 5^n * m := by
  have H : enumerate n (fun _ => (1:ℚ)) = 5^n := by
    have H := five_pow (A:=ℚ) (fun _ => 1) n
    have E : monomial (fun _ => (1:ℚ)) = fun _ => 1 := by
      funext v
      simp [monomial]
    rw [E] at H
    norm_num at H
    exact H.symm
  have E : enumerate n (fun _ => (m:ℚ)) = 5^n * m := by
    rw [mul_comm,← H,enum_scale]
    simp
  have F : (enumerateN n g : ℚ) ≤ 5^n * m := by
    rw [enumerate_cast,← E]
    exact enum_le n fun u hu => by exact_mod_cast h u hu
  exact_mod_cast F

theorem first_cap (x X D : ℕ) (h : x ≤ 7) (i : Fin 24) : firstN x X D i ≤ 2^121 := by
  refine le_trans (enumN_cap x (2^14 * 2^90) _ ?_) ?_
  · intro u hu
    split
    · refine Nat.mul_le_mul ?_ (fee_cap _ _ (by decide : (0:Fin 15).val < 2) _ _ (by omega) _)
      rw [factor,outer,← pow_add]
      rw [size_eq] at hu
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact Nat.zero_le _
  exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 5) h))
    (by decide)

theorem hits_cap : ∀ i : Fin 3, ∀ j : Fin 8, ∀ b : Bool, hits (2^i.val) j.val b ≤ 2^14 := by
  decide +kernel

theorem mult_cap (i j k : Bool) (x : Shape) (h : size x ≤ 7) :
    multiplicity i j k x ≤ 2^42 := by
  rw [size_eq] at h
  change hits 1 (x 3) i * hits 2 (x 2) j * hits 4 (x 1) k ≤ 2^14 * 2^14 * 2^14
  exact Nat.mul_le_mul (Nat.mul_le_mul (hits_cap 0 ⟨x 3,by omega⟩ i)
    (hits_cap 1 ⟨x 2,by omega⟩ j)) (hits_cap 2 ⟨x 1,by omega⟩ k)

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Capacity of each retained second-column
-- array and the exact binomial propagation of the residual grid.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 512

theorem bool_cap (n : ℕ) {f : Bool → ℕ} (H : ∀ i, f i ≤ n) : ∑ i, f i ≤ 2*n := by
  simpa only [sum_const,card_univ,Fintype.card_bool,smul_eq_mul] using
    sum_le_sum (s:=univ) (g:=fun _ => n) (fun i _ => H i)

theorem rear_cap (U : ℕ) (s t : Bool) (x y z p d : ℕ) (h : x+y+z ≤ 7)
    (b : Fin 24 × Fin 24) : rearN U s t x y z p d b ≤ 2^242 := by
  let k := 2^42*(2^90*2^90)
  let m := 5^x*(5^y*(5^z*k))
  unfold rearN
  refine le_trans (bool_cap (2*(2*m)) ?_) ?_
  · intro i
    refine bool_cap (2*m) (fun j => bool_cap m fun l => ?_)
    refine enumN_cap _ _ _ (fun X hX => enumN_cap _ _ _ (fun Y hY =>
      enumN_cap _ _ _ (fun Z hZ => ?_)))
    split
    · exact Nat.mul_le_mul (mult_cap i j l (X+Y+Z) (by rw [plus_size,plus_size,hX,hY,hZ]; omega))
        (Nat.mul_le_mul (fee_cap U s (r:=1) (by decide) _ X (by omega) _)
          (fee_cap U t (r:=1) (by decide) _ Y (by omega) _))
    · exact Nat.zero_le _
  · have H : m ≤ 5^7 * k := by
      unfold m
      simp only [← mul_assoc,← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    exact le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 H)))
      (by unfold k; decide +kernel)

theorem weighted (n a m : ℕ) {f : ℕ → ℕ} (h : ∀ i ≤ n, f i ≤ m) :
    ∑ i ∈ range (n+1), n.choose i * a^(n-i) * f i ≤ (1+a)^n * m := by
  rw [add_pow,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [one_pow,one_mul,mul_comm (a^(n-i))]
  exact Nat.mul_le_mul_left _ (h i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem mixed_cap (q : ℕ) (g : GridLaw) (i : Fin 79) (p d n m o : ℕ) :
    mixedN q g i p d n m o ≤ 9^n * (8^m * 2^384) := by
  unfold mixedN
  refine weighted n 8 _ fun _ _ => weighted m 7 _ fun _ _ => ?_
  rw [Radix.lookup]
  split
  · exact (Nat.mod_lt _ (by decide : 0 < 2^384)).le
  · exact Nat.zero_le _

theorem local_cap (q : ℕ) (g : GridLaw) (i : Fin 79) (p n m o : ℕ) :
    localN q g i p n m o ≤ 64^n * (8^m * 2^384) := by
  unfold localN
  refine le_trans ?_ (weighted n 63 (8^m*2^384) (f:=fun _ => 8^m*2^384) (by intros; rfl))
  refine sum_le_sum fun d _ => le_trans (Nat.mul_le_mul_left _ (mixed_cap _ _ _ _ _ _ _ _)) ?_
  rw [show (63:ℕ) = 7*9 from rfl,mul_pow]
  simp only [mul_assoc,le_refl]

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Capacity of the integer first-column
-- accumulator for 16- and 32-owner entries through load 28.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2600000

theorem sum_cap {f : ℕ → ℕ} (k m : ℕ) (hk : k ≤ 28) (h : ∀ i ≤ k, f i ≤ m) :
    ∑ i ∈ range (k+1), f i ≤ 32*m := by
  refine le_trans (sum_le_sum (g:=fun _ => m) (fun i hi =>
    h i (Nat.le_of_lt_succ (mem_range.mp hi)))) ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem choose_cap {x : ℕ} (hx : x ≤ 28) (k : ℕ) :
    x.choose k ≤ 2^28 :=
  (Nat.choose_le_two_pow x k).trans (Nat.pow_le_pow_right (by decide) hx)

theorem crowd_cap (U c h : ℕ) (hu : U ≤ 32) (hc : c ≤ 28) (hh : h ≤ c) :
    crowdN U c h ≤ 2^224 := by
  have P : popLow U ≤ 128 := by unfold popLow popScale; omega
  have Q : 6*popScale U ≤ 128 := by unfold popScale; omega
  rw [crowdN,mul_assoc]
  change _ ≤ 2^28*128^28
  refine Nat.mul_le_mul (choose_cap hc h) (show _ ≤ 128^28 from ?_)
  refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left P h) (Nat.pow_le_pow_left Q (c-h))) ?_
  rw [← pow_add,Nat.add_sub_of_le hh]
  exact Nat.pow_le_pow_right (by decide : 0 < 128) hc

theorem deposit_cap (U q x y X D Y H : ℕ) (c : Core) (b : Fin 24 × Fin 24)
    (hu : U ≤ 32) (hq : q ≤ 28) : prepayN U q x y X D Y H c b ≤ 2^721 := by
  rw [show (2:ℕ)^721 = 32*(2^56*(32*(2^224*512^21*(2^121*2^121)))) by decide]
  unfold prepayN
  refine sum_cap _ _ (by omega) ?_
  intro z hz
  rw [allocateN]
  split
  next h =>
    unfold counts at h
    refine Nat.mul_le_mul ?_ (sum_cap _ _ (by omega) ?_)
    · have h1 : popScale U^z ≤ 16^7 :=
        (Nat.pow_le_pow_left (by unfold popScale; omega : popScale U ≤ 16) z).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      change _ ≤ 2^28*16^7
      exact Nat.mul_le_mul (choose_cap (by omega) _) h1
    intro r hr
    refine Nat.mul_le_mul (Nat.mul_le_mul (crowd_cap U _ _ hu (by omega) hr)
      (Nat.pow_le_pow_right (by decide) (by omega))) ?_
    split
    · exact Nat.mul_le_mul (first_cap _ _ _ h.1.2 _) (first_cap _ _ _ h.2.1.2 _)
    · exact Nat.zero_le _
  · rw [mul_zero]; exact Nat.zero_le _

theorem firstAll_cap (U q : ℕ) (c : Core) (b : Fin 24 × Fin 24)
    (hu : U ≤ 32) (hq : q ≤ 28) : firstAllN U q c b ≤ 2^807 := by
  let M := 32*(32*(32*(32*2^721)))
  rw [show (2:ℕ)^807 = 32*(32*(2^56*M)) by unfold M; decide]
  unfold firstAllN
  refine sum_cap _ (32*(2^56*M)) hq fun x hx =>
    sum_cap _ (2^56*M) (by omega) fun y hy => ?_
  rw [weight]
  change _ ≤ 2^28 * 2^28 * M
  refine Nat.mul_le_mul (Nat.mul_le_mul (choose_cap hq x) (choose_cap (by omega) y)) ?_
  unfold M
  refine sum_cap _ _ (by omega) fun Y hY => sum_cap _ _ (by omega) fun H hH =>
    sum_cap _ _ (by omega) fun X hX => sum_cap _ _ (by omega) fun D hD => ?_
  exact deposit_cap U q x y X D Y H c b hu hq

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. A 1792-bit stride suffices for
-- the exact integer formulation without any intermediate rounding.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2048

theorem tail_cap (q : ℕ) (g : GridLaw) (n i p d : ℕ) (k : Fin 79)
    (H : q ≤ 28) (h : i + n ≤ q) (e : p+d ≤ n) : tailN q g n i p d k ≤ 2^552 := by
  have R : 8^(q-n-i+d) ≤ 64^(q-n-i+d) := Nat.pow_le_pow_left (by decide) _
  refine (local_cap q g k p i (q-n-i+d) (n-p-d)).trans ?_
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ R)) ?_
  rw [← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 64)
      (by omega : i+(q-n-i+d) ≤ 28))

theorem size_cap {α : Type} [Fintype α] (f : α → ℕ) {m : ℕ} (h : ∀ i, f i ≤ m) :
    ∑ i, f i ≤ Fintype.card α * m := by
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s:=univ) (g:=fun _ => m) (fun i _ => h i)

theorem enough (U q : ℕ) (g : GridLaw) (s t : Bool) (L : ℕ)
    (hu : U ≤ 32) (hq : q ≤ 28) : Room U q g s t 1792 (2^64) L := by
  intro c hc i j hij
  have E := (mem_filter.mp (mem_filter.mp hc).1).2
  have H : incoming c ≤ 7 := E.2.2.1
  have G : incoming c + c.2.2.2 ≤ q := E.2.2.2
  have A := size_cap _ (fun b => firstAll_cap U q c b hu hq)
  have B := size_cap _ (fun b => rear_cap U s t c.1 c.2.1 c.2.2.1 i j H b)
  have C := size_cap _ (fun b => tail_cap q g (incoming c) c.2.2.2 i j b hq (by omega) hij)
  unfold Band.safe
  refine lt_of_le_of_lt (Nat.mul_le_mul A (Nat.mul_le_mul B (Nat.mul_le_mul_right _ C))) ?_
  simp only [Fintype.card_prod,Fintype.card_fin]
  decide +kernel

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. End-to-end natural-number test for
-- the two nonzero opening credits, with the original 196-bit units.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset
open ShrincsGolfCandidate.CodeW.Paired.Line (nominal nominal_range keptBill)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2048

def earned (U q : ℕ) (g : GridLaw) (p d : ℕ) (m v : Fin 79 → ℕ) (s t : Bool) :=
  (book U q g s t).net 1792 (2^64) 6 q (Band.ticket (2^64) p d m v)

def denom (U q : ℕ) := scale U q * 2^128

theorem denom_pos (U q : ℕ) (h : 0 < U) : 0 < (denom U q : ℚ) := by
  unfold denom scale
  positivity

theorem earned_le (U q : ℕ) (g : GridLaw) (p d : ℕ) (m v : Fin 79 → ℕ) (s t : Bool)
    (hu : U ≤ 32) (hq : q ≤ 28) (hd : 0 < d) :
    (earned U q g p d m v s t : ℚ) / (denom U q * (2:ℚ)^196) ≤
      total U q g s t (nominal p d m v) := by
  have E := Band.Histograms.priced (book U q g s t) 1792 (2^64) 6 U q p d g s t m v
    (by decide) hd (book_ok _ _ _ _ _ _ _ _ (enough U q g s t 6 hu hq))
  let B := book U q g s t
  have e : (denom U q : ℚ) * 2^196 =
      B.x * (B.y * (B.z * (((2:ℕ)^64:ℕ) * (((2:ℕ)^64:ℕ):ℚ)))) := by
    simp only [denom,B,book,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,one_mul,Nat.cast_ofNat]
    ring
  rw [e]
  exact E

def weighted16 (F : Bool → Bool → ℕ) :=
  20 * F false false + 30 * min (F false true) (F true false) + 6 * F true true

theorem weighted16_le (F : Bool → Bool → ℕ) (f : Bool → Bool → ℚ) (w z : ℕ)
    (hw : 0 < (w:ℚ)) (h : ∀ s t, (F s t:ℚ) / (w*(2:ℚ)^196) ≤ f s t)
    (e : z * (8*w) ≤ weighted16 F) :
    (z:ℚ)/2^196 ≤ (20*f false false + 30*min (f false true) (f true false) + 6*f true true)/8 := by
  let V := (w:ℚ)*2^196
  have P : 0 < V := by unfold V; positivity
  have E : (z:ℚ) * (8*w) ≤ (weighted16 F:ℚ) := by exact_mod_cast e
  have H (s t : Bool) := (div_le_iff₀ P).mp (h s t)
  have J : ((min (F false true) (F true false):ℕ):ℚ) ≤ min (f false true) (f true false) * V := by
    rcases le_total (f false true) (f true false) with X|X
    · rw [min_eq_left X]
      exact le_trans (by exact_mod_cast min_le_left (F false true) (F true false)) (H false true)
    · rw [min_eq_right X]
      exact le_trans (by exact_mod_cast min_le_right (F false true) (F true false)) (H true false)
  have L := H true true
  have M := H false false
  unfold V at L M J
  simp only [weighted16,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at E
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ hw
  linarith only [E,J,L,M]

theorem price16_cert (q : ℕ) (g : GridLaw) (p d : ℕ) (m v : Fin 79 → ℕ)
    (lq : 2 ≤ q) (hq : q ≤ 28) (valid : Valid g) (hd : 0 < d) (z : ℕ)
    (e : z * (8*denom 16 q) ≤ weighted16 (earned 16 q g p d m v)) :
    (z:ℚ)/2^196 ≤ keptBill (U:=16) (q:=q) (nominal p d m v) := by
  refine le_trans ?_ (opening_small _ (nominal_range _ _ _ _) lq hq valid)
  exact weighted16_le _ (fun s t => total 16 q g s t (nominal p d m v)) _ _
    (denom_pos _ _ (by decide)) (fun s t => earned_le 16 q g p d m v s t (by decide) hq hd) e

theorem weighted32_le (F : ℕ) (f : ℚ) (w z : ℕ) (hw : 0 < (w:ℚ))
    (h : (F:ℚ) / (w*(2:ℚ)^196) ≤ f) (e : z * w ≤ 15*F) :
    (z:ℚ)/2^196 ≤ 15*f := by
  have E : (z:ℚ)*w ≤ 15*F := by exact_mod_cast e
  have H := (div_le_iff₀ (by positivity)).mp h
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hw
  linarith only [E,H]

theorem price32_cert (q : ℕ) (g : GridLaw) (p d : ℕ) (m v : Fin 79 → ℕ)
    (lq : 2 ≤ q) (hq : q ≤ 28) (valid : Valid g) (hd : 0 < d) (z : ℕ)
    (e : z * denom 32 q ≤ 15*earned 32 q g p d m v false false) :
    (z:ℚ)/2^196 ≤ keptBill (U:=32) (q:=q) (nominal p d m v) := by
  refine le_trans ?_ (opening_medium _ (nominal_range _ _ _ _) lq hq valid)
  exact weighted32_le _ _ _ _ (denom_pos 32 q (by decide))
    (earned_le 32 q g p d m v false false (by decide) hq hd) e

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Executable shifts for the
-- three table layouts and the reversed tariff vector.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
set_option Elab.async false
set_option maxHeartbeats 480000

def tally : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.add (tally n f) (f n)

theorem tally_eq (f : ℕ → ℕ) (n : ℕ) : tally n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,Nat.add_eq,ih,sum_range_succ]

theorem tally_fin (f : ℕ → ℕ) (n : ℕ) : tally n f = ∑ i : Fin n, f i.val := by
  rw [tally_eq,Fin.sum_univ_eq_sum_range f]

def lane (w b z : ℕ) := Nat.shiftLeft w (Nat.mul b z)

theorem lane_eq (w b z : ℕ) : lane w b z = (2^b)^z * w := by
  rw [lane,Head.shl,Nat.mul_eq,pow_mul,mul_comm]

def track (b : ℕ) (A : ℕ → ℕ → ℕ) :=
  tally 24 fun j => lane (tally 24 fun i => lane (A i j) b i) b (Nat.mul 125 j)
def shared (b : ℕ) (C : ℕ → ℕ) :=
  tally 79 fun i => lane (C i) b (Nat.mul 126 i)
def reverse (b t : ℕ) (p : ℕ → ℕ) :=
  tally 125 fun i => lane (p i) b (Nat.mul t (Nat.sub 124 i))

theorem track_eq (b : ℕ) (A : ℕ → ℕ → ℕ) :
    track b A = poly b corner (fun v => A v.1.val v.2.val) := by
  rw [track,poly,Fintype.sum_prod_type,sum_comm]
  simp only [corner,tally_fin,lane_eq,Nat.mul_eq,pow_add,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,← mul_assoc]

theorem shared_eq (b : ℕ) (C : ℕ → ℕ) :
    shared b C = poly b diag (fun i => C i.val) := by
  simp only [shared,tally_fin,lane_eq,Nat.mul_eq,poly,diag]

theorem reverse_eq (b t : ℕ) (p : ℕ → ℕ) :
    reverse b t p =
      poly b (fun i : Fin 125 => t*(124-i.val)) (fun i => p i.val) := by
  simp only [reverse,tally_fin,lane_eq,Nat.mul_eq,Nat.sub_eq,poly]

def rebate (b n : ℕ) (p : ℕ → ℕ) :=
  Nat.sub (Nat.mul (reverse b 1 (fun _ => n)) (reverse b 125 (fun _ => n)))
    (Nat.mul (reverse b 1 p) (reverse b 125 p))

theorem rebate_eq (b n : ℕ) (p : ℕ → ℕ) :
    rebate b n p = mirror b n (fun i => p i.val) := by
  simp only [rebate,Nat.mul_eq,Nat.sub_eq,reverse_eq,one_mul,mirror]
  rfl

def invoice (b n : ℕ) (p : ℕ → ℕ) (A B : ℕ → ℕ → ℕ) (C : ℕ → ℕ) :=
  End.field b
    (Nat.mul (track b A) (Nat.mul (track b B) (Nat.mul (shared b C) (rebate b n p)))) target

theorem invoice_eq (b n : ℕ) (p : ℕ → ℕ) (A B : ℕ → ℕ → ℕ) (C : ℕ → ℕ) :
    invoice b n p A B C =
      debit b n (fun i => p i.val) (fun v => A v.1.val v.2.val)
        (fun v => B v.1.val v.2.val) (fun i => C i.val) := by
  simp only [invoice,Nat.mul_eq,track_eq,shared_eq,rebate_eq,debit]

end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. A single packed tariff product
-- charges the entire finite set of retained opening credits.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
variable {α β : Type} [Fintype β]

theorem field_merge (S : Finset α) (b j : ℕ) (g : β → ℕ) (v : α → β → ℕ)
    (h : ∑ i ∈ S, ∑ k, v i k < 2^b) :
    End.field b (∑ i ∈ S, poly b g (v i)) j =
      ∑ i ∈ S, End.field b (poly b g (v i)) j := by
  have H := End.field_sum (S ×ˢ (univ : Finset β)) b (fun x => g x.2)
    (fun x => v x.1 x.2) (by rwa [sum_product]) j
  rw [sum_product,sum_product] at H
  unfold poly
  rw [H]
  refine sum_congr rfl fun i hi => ?_
  have hi' : ∑ k, v i k < 2^b :=
    lt_of_le_of_lt (single_le_sum (f:=fun i => ∑ k, v i k) (fun _ _ => Nat.zero_le _) hi) h
  exact (End.field_sum univ b g (v i) hi' j).symm

def sizeBill (n : ℕ) (A B : Pair → ℕ) (C : Fin 79 → ℕ) :=
  (∑ i, A i) * ((∑ i, B i) * ((∑ i, C i) * (15625*(n*n))))

theorem combined (S : Finset α) (b n : ℕ) (p : Fin 125 → ℕ) (hp : ∀ i, p i ≤ n)
    (A B : α → Pair → ℕ) (C : α → Fin 79 → ℕ)
    (h : ∑ i ∈ S, sizeBill n (A i) (B i) (C i) < 2^b) :
    End.field b
      ((∑ i ∈ S, poly b corner (A i) * poly b corner (B i) * poly b diag (C i)) *
        mirror b n p) target =
        ∑ i ∈ S, debit b n p (A i) (B i) (C i) := by
  let V i := weight (A i) (B i) (C i) (credit n p)
  have Hv : ∑ i ∈ S, ∑ k, V i k < 2^b := by
    refine lt_of_le_of_lt (sum_le_sum fun i _ => ?_) h
    unfold V
    rw [weight_sum]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (credit_le n p)))
  simp only [debit,mirror_eq b n p hp,sum_mul,mul_assoc]
  have e (i : α) : poly b corner (A i) * (poly b corner (B i) *
      (poly b diag (C i) * poly b back (credit n p))) = poly b location (V i) := by
    rw [poly_mul b diag,poly_mul b corner (B i),poly_mul b corner (A i)]
    rfl
  simp only [e]
  exact field_merge S b target location V Hv

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. The aggregate across all keys
-- also lies under the same 1792-bit stride.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset Band
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

def maxBill : ℕ := (24*24*2^807)*((24*24*2^242)*((79*2^552)*(15625*(2^64*2^64))))

theorem one_bill (U q : ℕ) (g : GridLaw) (s t : Bool) (L : ℕ)
    (hu : U ≤ 32) (hq : q ≤ 28) (c : Core) (hc : c ∈ Histograms.keys q L)
    (i j : ℕ) (hij : i+j ≤ incoming c) :
    sizeBill (2^64) ((book U q g s t).A c) ((book U q g s t).right c i j)
      ((book U q g s t).below c i j) ≤ maxBill := by
  have E := (mem_filter.mp (mem_filter.mp hc).1).2
  have H : incoming c ≤ 7 := E.2.2.1
  have G : incoming c + c.2.2.2 ≤ q := E.2.2.2
  have A := size_cap _ (fun b => firstAll_cap U q c b hu hq)
  have B := size_cap _ (fun b => rear_cap U s t c.1 c.2.1 c.2.2.1 i j H b)
  have C := size_cap _ (fun b => tail_cap q g (incoming c) c.2.2.2 i j b hq (by omega) hij)
  simp only [Fintype.card_prod,Fintype.card_fin] at A B C
  exact Nat.mul_le_mul A (Nat.mul_le_mul B (Nat.mul_le_mul_right _ C))

theorem number_keys (q L : ℕ) (hq : q ≤ 28) :
    (Histograms.keys q L).card ≤ 8*(8*(8*29)) := by
  unfold Histograms.keys indexSet
  refine le_trans (card_filter_le _ _) (le_trans (card_filter_le _ _) ?_)
  simp only [card_product,card_range]
  omega

theorem eight (m N : ℕ) (hm : m ≤ 7) {f : ℕ → ℕ} (h : ∀ i ≤ m, f i ≤ N) :
    ∑ i ∈ range (m+1), f i ≤ 8*N := by
  refine le_trans (sum_le_sum (g:=fun _ => N) (fun i hi =>
    h i (Nat.le_of_lt_succ (mem_range.mp hi)))) ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

def loadTotal (h : Histograms) (n q L : ℕ) :=
  ∑ c ∈ Histograms.keys q L, ∑ i ∈ range (incoming c+1), ∑ j ∈ range (incoming c-i+1),
    sizeBill n (h.A c) (h.right c i j) (h.below c i j)

theorem fit (U q : ℕ) (g : GridLaw) (s t : Bool) (L : ℕ) (hu : U ≤ 32) (hq : q ≤ 28) :
    loadTotal (book U q g s t) (2^64) q L < 2^1792 := by
  refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => 8*(8*maxBill)) ?_) ?_
  · intro c hc
    have H : incoming c ≤ 7 := (mem_filter.mp (mem_filter.mp hc).1).2.2.2.1
    refine eight _ _ H fun i hi => eight _ _ (by omega) fun j hj => ?_
    exact one_bill U q g s t L hu hq c hc i j (by omega)
  · rw [sum_const,smul_eq_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (number_keys q L hq)) (by decide +kernel)

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Apply the tariff once per load.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset Terms
noncomputable section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

abbrev Key := Σ _ : Core, Σ _ : ℕ, ℕ

def allKeys (q L : ℕ) : Finset Key :=
  (Histograms.keys q L).sigma fun c =>
    (range (incoming c+1)).sigma fun i => range (incoming c-i+1)

def openingWord (h : Histograms) (b q L : ℕ) :=
  ∑ c ∈ Histograms.keys q L, ∑ i ∈ range (incoming c+1), ∑ j ∈ range (incoming c-i+1),
    poly b corner (h.A c) * poly b corner (h.right c i j) *
      poly b diag (h.below c i j)

theorem combined_net (h : Histograms) (b q L n : ℕ)
    (p : Fin 125 → ℕ) (hp : ∀ i, p i ≤ n) (H : loadTotal h n q L < 2^b) :
    End.field b (openingWord h b q L * mirror b n p) target =
      h.net b n L q p := by
  have E := combined (allKeys q L) b n p hp
    (fun z => h.A z.1)
    (fun z => h.right z.1 z.2.1 z.2.2)
    (fun z => h.below z.1 z.2.1 z.2.2) (by
      simp only [allKeys,sum_sigma]
      exact H)
  simp only [allKeys,sum_sigma] at E
  exact E

def settle (U q : ℕ) (g : GridLaw) (p d : ℕ) (m v : Fin 79 → ℕ) (s t : Bool) :=
  End.field 1792
    (openingWord (Terms.book U q g s t) 1792 q 6 * mirror 1792 (2^64) (ticket (2^64) p d m v))
    target

theorem settle_eq (U q : ℕ) (g : GridLaw) (p d : ℕ) (m v : Fin 79 → ℕ) (s t : Bool)
    (hu : U ≤ 32) (hq : q ≤ 28) (hd : 0 < d) :
    settle U q g p d m v s t = earned U q g p d m v s t :=
  combined_net (Terms.book U q g s t) 1792 q 6 (2^64) (ticket (2^64) p d m v)
    (fun i => (ticket_ok (2^64) p d m v (by decide) hd i).2) (fit U q g s t 6 hu hq)

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Balanced packing for long coefficient
-- vectors limits the memory needed for the intermediate shifts.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
set_option Elab.async false
set_option maxHeartbeats 1600000

def levels (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, o => f o
  | n+1, o =>
    let k := Nat.pow 2 n
    Nat.add (levels b f n o) (lane (levels b f n (Nat.add o k)) b k)

theorem levels_eq (b : ℕ) (f : ℕ → ℕ) (n o : ℕ) :
    levels b f n o = ∑ i ∈ range (2^n), (2^b)^i*f (o+i) := by
  induction n generalizing o with
  | zero => simp [levels]
  | succ n ih =>
    rw [levels,pow_succ,mul_two,sum_range_add]
    simp only [Nat.pow_eq,Nat.add_eq,lane_eq,ih,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [pow_add,mul_assoc,add_assoc]

def bundle (b n count : ℕ) (f : ℕ → ℕ) :=
  levels b (fun i => if Nat.blt i count then f i else 0) n 0

theorem bundle_eq (b n count : ℕ) (f : ℕ → ℕ) (h : count ≤ 2^n) :
    bundle b n count f = ∑ i ∈ range count, (2^b)^i * f i := by
  rw [bundle,levels_eq]
  have sub : range count ⊆ range (2^n) := range_mono h
  rw [← sum_subset sub]
  · exact sum_congr rfl fun i hi => by simp [Nat.blt_eq,mem_range.mp hi]
  · intro i _ hi
    have H := mt mem_range.mpr hi
    simp [Nat.blt_eq,H]

theorem bundled (b t n count : ℕ) (f : ℕ → ℕ) (h : count ≤ 2^n) :
    bundle (Nat.mul b t) n count f =
      tally count (fun i => lane (f i) b (Nat.mul t i)) := by
  simp only [bundle_eq _ _ _ _ h,tally_eq,lane_eq,Nat.mul_eq,pow_mul]

def radial (b : ℕ) (C : ℕ → ℕ) := bundle (Nat.mul b 126) 7 79 C

theorem radial_eq (b : ℕ) (C : ℕ → ℕ) : radial b C = shared b C :=
  bundled b 126 7 79 C (by decide)

def turn (b t : ℕ) (p : ℕ → ℕ) :=
  bundle (Nat.mul b t) 7 125 fun i => p (Nat.sub 124 i)

theorem turn_eq (b t : ℕ) (p : ℕ → ℕ) : turn b t p = reverse b t p := by
  rw [turn,bundled b t 7 125 _ (by decide),reverse,tally_eq,tally_eq]
  rw [← sum_range_reflect (fun i => lane (p (Nat.sub 124 i)) b (Nat.mul t i))]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [Nat.sub_eq,show 124 - (125-1-i) = i by omega]
  rfl

def payback (b n : ℕ) (p : ℕ → ℕ) :=
  Nat.sub (Nat.mul (turn b 1 (fun _ => n)) (turn b 125 (fun _ => n)))
    (Nat.mul (turn b 1 p) (turn b 125 p))

theorem payback_eq (b n : ℕ) (p : ℕ → ℕ) : payback b n p = rebate b n p := by
  simp only [payback,turn_eq,rebate]

end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Downward shifts may differ by row.
-- Retaining at most 36, 36 and 100 bits of mass in the three
-- arrays leaves enough room for a directed 24-bit tariff.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
variable {α : Type} [Fintype α]

def trim (k w : ℕ) (f : α → ℕ) (i : α) :=
  if ∑ j, f j / 2^k ≤ 2^w then f i / 2^k else 0

theorem trim_sum (k w : ℕ) (f : α → ℕ) :
    ∑ i, trim k w f i ≤ 2^w := by
  by_cases e : ∑ j, f j / 2^k ≤ 2^w
  · simpa only [trim,e,if_true] using e
  · simp [trim,e]

theorem trim_lower (k w : ℕ) (f : α → ℕ) (i : α) :
    2^k * trim k w f i ≤ f i := by
  unfold trim
  split
  · exact Nat.mul_div_le _ _
  · simp

theorem scaled_mul (e r s t a b c x y z u : ℕ) (h : e ≤ r+s+t)
    (ha : 2^r*a ≤ x) (hb : 2^s*b ≤ y) (hc : 2^t*c ≤ z) :
    2^e*(a*(b*(c*u))) ≤ x*(y*(z*u)) := by
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)) ?_
  rw [pow_add,pow_add]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul_right _ hc)))
  ring

theorem shifted_charge (A B : Pair → ℕ) (C : Fin 79 → ℕ) (D : Spot → ℕ)
    (e r s t : ℕ) (h : e ≤ r+s+t) :
    2^e * charge (trim r 36 A) (trim s 36 B) (trim t 100 C) D ≤
      charge A B C D := by
  simp only [charge,mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
    scaled_mul _ _ _ _ _ _ _ _ _ _ _ h
      (trim_lower r 36 A i) (trim_lower s 36 B j) (trim_lower t 100 C k)

def bound256 : ℕ := 2^36*(2^36*(2^100*(15625*(2^24*2^24))))

theorem trimmed_cap (A B : Pair → ℕ) (C : Fin 79 → ℕ) (r s t : ℕ) :
    sizeBill (2^24) (trim r 36 A) (trim s 36 B) (trim t 100 C) ≤ bound256 :=
  Nat.mul_le_mul (trim_sum r 36 A) (Nat.mul_le_mul (trim_sum s 36 B)
    (Nat.mul_le_mul_right _ (trim_sum t 100 C)))

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. One 256-bit coefficient for a whole
-- load after truncating each array toward zero.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset Terms
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

variable {α : Type}

def value256 (S : Finset α) (e : ℕ) (p : Fin 125 → ℕ)
    (A B : α → Pair → ℕ) (C : α → Fin 79 → ℕ) (r s : α → ℕ) :=
  End.field 256 ((∑ i ∈ S,
    poly 256 corner (trim (r i) 36 (A i)) * poly 256 corner (trim (s i) 36 (B i)) *
    poly 256 diag (trim (e-r i-s i) 100 (C i))) * mirror 256 (2^24) p) target

theorem digits_fit (S : Finset α) (e : ℕ)
    (A B : α → Pair → ℕ) (C : α → Fin 79 → ℕ) (r s : α → ℕ)
    (hl : S.card ≤ 8*(8*(8*29))*(8*8)) :
    ∑ i ∈ S, sizeBill (2^24) (trim (r i) 36 (A i)) (trim (s i) 36 (B i))
        (trim (e-r i-s i) 100 (C i)) < 2^256 := by
  refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => bound256)
    (fun i _ => trimmed_cap _ _ _ _ _ _)) ?_
  rw [sum_const,smul_eq_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) (by decide +kernel)

theorem compressed256 (S : Finset α) (e : ℕ) (p : Fin 125 → ℕ)
    (A B : α → Pair → ℕ) (C : α → Fin 79 → ℕ) (r s : α → ℕ)
    (hl : S.card ≤ 8*(8*(8*29))*(8*8)) (hp : ∀ i, p i ≤ 2^24)
    (H : ∀ i ∈ S, safe 1792 (2^24) (A i) (B i) (C i)) :
    2^e * value256 S e p A B C r s ≤
      ∑ i ∈ S, debit 1792 (2^24) p (A i) (B i) (C i) := by
  have E := digits_fit S e A B C r s hl
  rw [value256,combined S 256 _ _ hp
    (fun i => trim (r i) 36 (A i)) (fun i => trim (s i) 36 (B i))
    (fun i => trim (e-r i-s i) 100 (C i)) E,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h : safe 256 (2^24) (trim (r i) 36 (A i)) (trim (s i) 36 (B i))
        (trim (e-r i-s i) 100 (C i)) :=
    lt_of_le_of_lt (single_le_sum (f:=fun i => sizeBill (2^24)
      (trim (r i) 36 (A i)) (trim (s i) 36 (B i))
      (trim (e-r i-s i) 100 (C i))) (fun _ _ => Nat.zero_le _) hi) E
  rw [debit_eq _ _ _ hp _ _ _ h,debit_eq _ _ _ hp _ _ _ (H i hi)]
  exact shifted_charge _ _ _ _ _ _ _ _ (by omega)

theorem number_all (q L : ℕ) (hq : q ≤ 28) :
    (allKeys q L).card ≤ 8*(8*(8*29))*(8*8) := by
  have H (c : Core) (hc : c ∈ Histograms.keys q L) :
      ∑ i ∈ range (incoming c+1), (range (incoming c-i+1)).card ≤ 8*8 := by
    have hc' : incoming c ≤ 7 := (mem_filter.mp (mem_filter.mp hc).1).2.2.2.1
    refine Terms.eight _ _ hc' fun i _ => ?_
    rw [card_range]
    omega
  rw [allKeys,card_sigma]
  simp only [card_sigma]
  refine le_trans (sum_le_sum H) ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (number_keys q L hq)

end
end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. The smaller tariff and adaptive
-- mass shifts preserve the true opening bound independently
-- for each orientation of the two rank columns.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open Finset Band
open ShrincsGolfCandidate.CodeW.Paired.Line (nominal)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

def reduce (f : Pair → ℕ) := Nat.log2 (∑ i, f i) + 1 - 36

def reward (h : Histograms) (q e : ℕ) (p : Fin 125 → ℕ) :=
  2^e * value256 (allKeys q 6) e p
    (fun z => h.A z.1)
    (fun z => h.right z.1 z.2.1 z.2.2)
    (fun z => h.below z.1 z.2.1 z.2.2)
    (fun z => reduce (h.A z.1))
    (fun z => reduce (h.right z.1 z.2.1 z.2.2))

theorem reward_le (h : Histograms) (q e : ℕ) (p : Fin 125 → ℕ)
    (hq : q ≤ 28) (hp : ∀ i, p i ≤ 2^24)
    (H : ∀ c ∈ Histograms.keys q 6, ∀ i j, i+j ≤ incoming c →
      safe 1792 (2^24) (h.A c) (h.right c i j) (h.below c i j)) :
    reward h q e p ≤ h.net 1792 (2^24) 6 q p := by
  have E := compressed256 (allKeys q 6) e p
    (fun z => h.A z.1)
    (fun z => h.right z.1 z.2.1 z.2.2)
    (fun z => h.below z.1 z.2.1 z.2.2)
    (fun z => reduce (h.A z.1))
    (fun z => reduce (h.right z.1 z.2.1 z.2.2))
    (number_all q 6 hq) hp (by
      rintro ⟨c,i,j⟩ hkey
      simp only [allKeys,mem_sigma,mem_range] at hkey
      exact H c hkey.1 i j (by omega))
  simp only [allKeys,sum_sigma] at E
  exact E

theorem room24 (U q : ℕ) (g : GridLaw) (s t : Bool) (hu : U ≤ 32) (hq : q ≤ 28) :
    Room U q g s t 1792 (2^24) 6 := by
  intro c hc i j hij
  refine lt_of_le_of_lt ?_ (enough U q g s t 6 hu hq c hc i j hij)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (by decide : 15625*((2:ℕ)^24*2^24) ≤ 15625*(2^64*2^64))))

def amount256 (U q : ℕ) (g : GridLaw) (p d : ℕ) (m v : Fin 79 → ℕ) (e : ℕ) (s t : Bool) :=
  reward (book U q g s t) q e (ticket (2^24) p d m v)

def unit24 (U q : ℕ) := scale U q * 2^48

theorem amount256_le (U q : ℕ) (g : GridLaw) (p d : ℕ) (m v : Fin 79 → ℕ) (e : ℕ) (s t : Bool)
    (hu : U ≤ 32) (hq : q ≤ 28) (hd : 0 < d) :
    (amount256 U q g p d m v e s t : ℚ) / (unit24 U q * (2:ℚ)^196) ≤
      total U q g s t (nominal p d m v) := by
  let B := book U q g s t
  have E := Histograms.priced B 1792 (2^24) 6 U q p d g s t m v
    (by decide) hd (book_ok _ _ _ _ _ _ _ _ (room24 U q g s t hu hq))
  have J : (unit24 U q : ℚ) * 2^196 =
      B.x * (B.y * (B.z * (((2:ℕ)^24:ℕ) * (((2:ℕ)^24:ℕ):ℚ)))) := by
    simp only [unit24,B,book,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,one_mul,Nat.cast_ofNat]
    ring
  refine le_trans ?_ E
  have R := reward_le B q e (ticket (2^24) p d m v) hq
    (fun i => (ticket_ok (2^24) p d m v (by decide) hd i).2) (room24 U q g s t hu hq)
  have P : 0 ≤ (unit24 U q : ℚ) * 2^196 :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by decide : (0:ℚ) ≤ 2) _)
  rw [← J]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr R) P

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. The 256-bit natural comparisons
-- imply the required 16- and 32-owner opening bounds.
namespace Pair54.Row.Live.ScoredOpening.Collect.Terms
open ShrincsGolfCandidate.CodeW.Paired.Line (nominal nominal_range keptBill)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

theorem unit24_pos (U q : ℕ) (h : 0 < U) : 0 < (unit24 U q : ℚ) := by
  unfold unit24 scale
  positivity

theorem entry16 (q : ℕ) (g : GridLaw) (p d : ℕ) (m v : Fin 79 → ℕ)
    (lq : 2 ≤ q) (hq : q ≤ 28) (valid : Valid g) (hd : 0 < d) (z e : ℕ)
    (h : z * (8*unit24 16 q) ≤ weighted16 (amount256 16 q g p d m v e)) :
    (z:ℚ)/2^196 ≤ keptBill (U:=16) (q:=q) (nominal p d m v) := by
  refine le_trans ?_ (opening_small _ (nominal_range _ _ _ _) lq hq valid)
  exact weighted16_le _ (fun s t => total 16 q g s t (nominal p d m v)) _ _
    (unit24_pos _ _ (by decide)) (fun s t => amount256_le 16 q g p d m v e s t (by decide) hq hd) h

theorem entry32 (q : ℕ) (g : GridLaw) (p d : ℕ) (m v : Fin 79 → ℕ)
    (lq : 2 ≤ q) (hq : q ≤ 28) (valid : Valid g) (hd : 0 < d) (z e : ℕ)
    (h : z * unit24 32 q ≤ 15*amount256 32 q g p d m v e false false) :
    (z:ℚ)/2^196 ≤ keptBill (U:=32) (q:=q) (nominal p d m v) := by
  refine le_trans ?_ (opening_medium _ (nominal_range _ _ _ _) lq hq valid)
  exact weighted32_le _ _ _ _ (unit24_pos 32 q (by decide))
    (amount256_le 32 q g p d m v e false false (by decide) hq hd) h

end
end Pair54.Row.Live.ScoredOpening.Collect.Terms

-- 2026-12-18, Kasimir. Balanced packing for executable
-- lower tables and the 24-bit tariff.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset Terms
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Plane := ℕ → ℕ → ℕ

def restrict24 (f : Plane) (i : Pair) := f i.1.val i.2.val

def planeWord (f : Plane) :=
  bundle (Nat.mul 256 125) 5 24 fun j => bundle 256 5 24 fun i => f i j

theorem planeWord_eq (f : Plane) : planeWord f = poly 256 corner (restrict24 f) := by
  rw [← show track 256 f = poly 256 corner (restrict24 f) from track_eq 256 f]
  rw [planeWord,bundled 256 125 5 24 _ (by decide),track]
  have H (g : ℕ → ℕ) :
      bundle 256 5 24 g = tally 24 fun i => lane (g i) 256 i := by
    simpa only [Nat.mul_eq,mul_one,one_mul] using bundled 256 1 5 24 g (by decide)
  simp only [H]

def mass24 (f : Plane) := tally 24 fun i => tally 24 (f i)

theorem mass24_eq (f : Plane) : mass24 f = ∑ i, restrict24 f i := by
  simp only [mass24,tally_fin,Fintype.sum_prod_type,restrict24]

def lower24 (r : ℕ) (f : Plane) :=
  let v : Plane := fun i j => Nat.shiftRight (f i j) r
  if Nat.ble (mass24 v) (Nat.pow 2 36) then planeWord v else 0

theorem shifted_div (v r : ℕ) : Nat.shiftRight v r = v / 2^r :=
  Nat.shiftRight_eq_div_pow _ _

theorem lower24_eq (r : ℕ) (f : Plane) :
    lower24 r f = poly 256 corner (trim r 36 (restrict24 f)) := by
  simp only [lower24,Nat.ble_eq,Nat.pow_eq,mass24_eq,planeWord_eq,
    restrict24,shifted_div]
  split <;> rename_i h <;> simp [poly,trim,h,restrict24]

def lower79 (r : ℕ) (f : ℕ → ℕ) :=
  let v := fun i => Nat.shiftRight (f i) r
  if Nat.ble (tally 79 v) (Nat.pow 2 100) then radial 256 v else 0

theorem lower79_eq (r : ℕ) (f : ℕ → ℕ) :
    lower79 r f = poly 256 diag (trim r 100 (fun i => f i.val)) := by
  simp only [lower79,Nat.ble_eq,Nat.pow_eq,tally_fin,radial_eq,shared_eq,shifted_div]
  split <;> rename_i h <;> simp [poly,trim,h,restrict24]

def planeShift (f : Plane) := Nat.sub (Nat.add (Nat.log2 (mass24 f)) 1) 36

theorem planeShift_eq (f : Plane) : planeShift f = Terms.reduce (restrict24 f) := by
  rw [planeShift,mass24_eq]
  rfl

end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Enumerate retained keys in fixed
-- loops over the opening populations and suffix counts.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset Terms
set_option Elab.async false
set_option maxHeartbeats 2400000

def selected (q : ℕ) (c : Core) :=
  Nat.blt 0 c.1 && Nat.blt 0 c.2.1 &&
  Nat.ble (incoming c) 6 && Nat.ble (Nat.add (incoming c) c.2.2.2) q

theorem selected_iff (q : ℕ) (c : Core) :
    selected q c = true ↔
      (0 < c.1 ∧ 0 < c.2.1 ∧ incoming c ≤ 7 ∧ incoming c+c.2.2.2 ≤ q) ∧ incoming c ≤ 6 := by
  simp only [selected,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.add_eq]
  omega

def loop (q : ℕ) (f : Core → ℕ → ℕ → ℕ) :=
  tally 8 fun x => tally 8 fun y => tally 8 fun z => tally (Nat.add q 1) fun h =>
    let c : Core := (x,y,z,h)
    if selected q c then
      tally (Nat.add (incoming c) 1) fun i =>
        tally (Nat.add (Nat.sub (incoming c) i) 1) (f c i)
    else 0

theorem loop_eq (q : ℕ) (f : Core → ℕ → ℕ → ℕ) :
    loop q f = ∑ z ∈ allKeys q 6, f z.1 z.2.1 z.2.2 := by
  classical
  simp only [loop,tally_eq,Nat.add_eq,Nat.sub_eq,allKeys,sum_sigma,Histograms.keys,
    indexSet,filter_filter,sum_filter,sum_product,selected_iff]

structure Input where
  A : Core → Plane
  B : Core → ℕ → ℕ → Plane
  C : Core → ℕ → ℕ → ℕ → ℕ

namespace Input

def fold (h : Input) (e : ℕ) (c : Core) (i j : ℕ) :=
  let a := h.A c
  let b := h.B c i j
  let r := planeShift a
  let s := planeShift b
  let t := Nat.sub (Nat.sub e r) s
  Nat.mul (Nat.mul (lower24 r a) (lower24 s b)) (lower79 t (h.C c i j))

def run (h : Input) (q e : ℕ) (p : ℕ → ℕ) :=
  Nat.shiftLeft (End.field 256
    (Nat.mul (loop q (h.fold e)) (payback 256 (Nat.pow 2 24) p)) target) e

def Matches (h : Input) (g : Histograms) :=
  (∀ c, restrict24 (h.A c) = g.A c) ∧
  (∀ c i j, restrict24 (h.B c i j) = g.right c i j) ∧
  (∀ c i j, (fun k : Fin 79 => h.C c i j k.val) = g.below c i j)

end Input

end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Link the executable opening subtotal
-- to the exact comparison for arbitrary validated input tables.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band.Input
open Finset Terms
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

theorem run_eq (h : Input) (g : Histograms) (ok : Matches h g) (q e : ℕ) (p : ℕ → ℕ) :
    h.run q e p = reward g q e (fun i => p i.val) := by
  obtain ⟨A,B,C⟩ := ok
  rw [run,Head.shl,mul_comm]
  simp only [reward,value256,loop_eq,fold,Nat.mul_eq,Nat.sub_eq,Nat.pow_eq,
    payback_eq,rebate_eq,lower24_eq,lower79_eq,planeShift_eq,A,B,C]

def tickets (p d : ℕ) (m v : ℕ → ℕ) (i : ℕ) :=
  if Nat.blt i 79 then upper (Nat.pow 2 24) p d (m i) (v i)
  else Nat.pow 2 24

theorem tickets_eq (p d : ℕ) (m v : ℕ → ℕ) :
    (fun i : Fin 125 => tickets p d m v i.val) =
      ticket (2^24) p d (fun i => m i.val) (fun i => v i.val) := by
  funext i
  by_cases e : i.val < 79 <;> simp [tickets,Nat.blt_eq,Nat.pow_eq,ticket,e]

theorem amount_eq (h : Input) (U q : ℕ) (g : GridLaw) (s t : Bool)
    (ok : Matches h (Terms.book U q g s t)) (e p d : ℕ) (m v : ℕ → ℕ) :
    h.run q e (tickets p d m v) =
      amount256 U q g p d (fun i => m i.val) (fun i => v i.val) e s t := by
  rw [run_eq h _ ok,tickets_eq]
  rfl

end Pair54.Row.Live.ScoredOpening.Collect.Band.Input

-- 2026-12-18, Kasimir. Pack all 79 suffix scores together
-- while computing linear combinations of exact integer rows.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Finset Terms Flow
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

def expand (w : ℕ) := bundle 576 7 79 (End.field 384 w)

theorem expand_eq (w : ℕ) :
    expand w = poly 576 Fin.val (fun i : Fin 79 => Radix.get w i.val) := by
  rw [expand,bundle_eq _ _ _ _ (by decide),poly]
  simp only [End.field_eq,Radix.get,Radix.B]
  exact (Fin.sum_univ_eq_sum_range
    (fun i => ((2:ℕ)^576)^i * (w / (2^384)^i % (2^384))) 79).symm

def directRow (v : Rows) (p d u : ℕ) :=
  if Nat.blt d (Nat.sub 8 p) then expand (atH v p d u) else 0

theorem directRow_eq (v : Rows) (p d u o : ℕ) :
    directRow v p d u =
      poly 576 Fin.val (fun i : Fin 79 => Radix.lookup 7 i.val v (coordinate p d u o)) := by
  have P : coordinate p d u o 0 = p := by simp [coordinate,unitAt]
  have D : coordinate p d u o 1 = d := by simp [coordinate,unitAt]
  have U : coordinate p d u o 2 = u := by simp [coordinate,unitAt]
  by_cases e : d < 8-p <;>
    simp [directRow,Nat.blt_eq,Nat.sub_eq,expand_eq,Radix.lookup,P,D,U,e,poly]

def liftRow (n b : ℕ) (f : ℕ → ℕ) :=
  tally (Nat.add n 1) fun i =>
    Nat.mul (Nat.mul (Flow.choose n i) (Nat.pow b (Nat.sub n i))) (f i)

theorem liftRow_eq (n b : ℕ) (f : ℕ → ℕ) (a : Fin 79 → ℕ → ℕ)
    (h : ∀ i, f i = poly 576 Fin.val (fun j => a j i)) :
    liftRow n b f =
      poly 576 Fin.val (fun j => ∑ i ∈ range (n+1), n.choose i * b^(n-i) * a j i) := by
  simp only [liftRow,tally_eq,Nat.add_eq,Nat.mul_eq,Nat.pow_eq,Nat.sub_eq,
    Radix.choose_eq,h,poly,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem poly_read (f : Fin 79 → ℕ) (h : ∀ i, f i ≤ 2^552) (j : Fin 79) :
    End.field 576 (poly 576 Fin.val f) j.val = f j := by
  have H := Terms.size_cap f h
  rw [Fintype.card_fin] at H
  have G : ∑ i, f i < 2^576 := lt_of_le_of_lt H (by decide +kernel)
  rw [poly,End.field_sum _ _ _ _ G]
  simp [Fin.val_inj]

end Pair54.Row.Live.ScoredOpening.Collect.Band

-- 2026-12-18, Kasimir. Recover the exact suffix row from
-- the same sixth transition used by the diagonal score proof.
namespace Pair54.Row.Live.ScoredOpening.Collect.Band
open Terms Flow Radix.PairedRows
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 2048

def middleAt (v : Rows) (p d n m : ℕ) :=
  liftRow n 8 fun r => liftRow m 7 fun s => directRow v p d (Nat.add r s)

def rolled (v : Rows) (q n i p d : ℕ) :=
  liftRow i 7 fun h => middleAt v p h (Nat.sub i h) (Nat.add (Nat.sub (Nat.sub q n) i) d)

theorem middleAt_eq (v : Rows) (q : ℕ) (g : GridLaw) (hv : v = grids q 2 g 6)
    (p d n m o : ℕ) :
    middleAt v p d n m =
      poly 576 Fin.val (fun k : Fin 79 => mixedN q g k p d n m o) := by
  subst v
  unfold middleAt mixedN
  refine liftRow_eq _ _ _ _ fun r => liftRow_eq _ _ _ _ fun s => ?_
  rw [Nat.add_eq]
  exact directRow_eq _ p d (r+s) (n-r+(m-s)+o)

theorem rolled_eq (v : Rows) (q : ℕ) (g : GridLaw) (hv : v = grids q 2 g 6)
    (n i p d : ℕ) :
    rolled v q n i p d =
      poly 576 Fin.val (fun k : Fin 79 => tailN q g n i p d k) := by
  unfold rolled tailN localN
  refine liftRow_eq _ _ _ _ fun h => ?_
  simp only [Nat.sub_eq,Nat.add_eq]
  exact middleAt_eq v q g hv p h (i-h) (q-n-i+d) (n-p-d)

theorem rolled_read (v : Rows) (q : ℕ) (g : GridLaw) (hv : v = grids q 2 g 6)
    (n i p d : ℕ) (h : q ≤ 28) (hn : i+n ≤ q) (hp : p+d ≤ n) (k : Fin 79) :
    End.field 576 (rolled v q n i p d) k.val = tailN q g n i p d k := by
  rw [rolled_eq v q g hv]
  exact poly_read _ (fun j => tail_cap _ _ _ _ _ _ j h hn hp) k

end Pair54.Row.Live.ScoredOpening.Collect.Band
