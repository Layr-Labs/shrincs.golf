-- 2026-12-18, Kasimir. Exact dyadic scalar checks for all eight
-- stride ranges. Each still requires its own paired-route estimate.
import ShrincsGolfCandidate.Match.CodeWJ9Bands
import ShrincsGolfCandidate.Match.PairedScored
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open KeyW
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

namespace WinH

def b : ℚ := 117056532064170522901031/2^208
def e : ℚ := 806463273608603404960610653711413/2^219
def x : ℚ := 14393154845713080105412788501/2^318

theorem small : Sheet.acc*firstMean inputH < Match2769.c := by decide +kernel
theorem slope : 4*(Match2769.c-Sheet.acc*firstMean inputH+b) ≤ Sheet.acc*e := by decide +kernel
theorem weighted :
    Sheet.acc^2*(x+(firstMean inputH)^2/10^6) ≤ 4*b*(Match2769.c-Sheet.acc*firstMean inputH+b) :=
  by decide +kernel
theorem within : b+Sheet.acc*top inputH ≤ signedBand.excess := by decide +kernel

end WinH

namespace WinI

def b : ℚ := 119369958761268794539613/2^208
def e : ℚ := 1594301099018578418441472881368721/2^220
def x : ℚ := 58032477711947382208090233965/2^320

theorem small : Sheet.acc*firstMean inputI < Match2769.c := by decide +kernel
theorem slope : 4*(Match2769.c-Sheet.acc*firstMean inputI+b) ≤ Sheet.acc*e := by decide +kernel
theorem weighted :
    Sheet.acc^2*(x+(firstMean inputI)^2/10^6) ≤ 4*b*(Match2769.c-Sheet.acc*firstMean inputI+b) :=
  by decide +kernel
theorem within : b+Sheet.acc*top inputI ≤ rowI.relaxed.excess := by decide +kernel

end WinI

namespace WinJ

def b : ℚ := 62638025249754034717639/2^207
def e : ℚ := 776197785805407667927803014531973/2^219
def x : ℚ := 59302927070182624916756912817/2^320

theorem small : Sheet.acc*firstMean inputJ < Match2769.c := by decide +kernel
theorem slope : 4*(Match2769.c-Sheet.acc*firstMean inputJ+b) ≤ Sheet.acc*e := by decide +kernel
theorem weighted :
    Sheet.acc^2*(x+(firstMean inputJ)^2/10^6) ≤ 4*b*(Match2769.c-Sheet.acc*firstMean inputJ+b) :=
  by decide +kernel
theorem within : b+Sheet.acc*top inputJ ≤ rowJ.relaxed.excess := by decide +kernel

end WinJ

namespace WinK

def b : ℚ := 68640867823784316638643/2^207
def e : ℚ := 730747018435266963707601012249645/2^219
def x : ℚ := 30590415469936354185463900109/2^319

theorem small : Sheet.acc*firstMean inputK < Match2769.c := by decide +kernel
theorem slope : 4*(Match2769.c-Sheet.acc*firstMean inputK+b) ≤ Sheet.acc*e := by decide +kernel
theorem weighted :
    Sheet.acc^2*(x+(firstMean inputK)^2/10^6) ≤ 4*b*(Match2769.c-Sheet.acc*firstMean inputK+b) :=
  by decide +kernel
theorem within : b+Sheet.acc*top inputK ≤ rowK.relaxed.excess := by decide +kernel

end WinK

namespace WinL

def b : ℚ := 10147043929096453639153/2^204
def e : ℚ := 1312059806271524472889850405108923/2^220
def x : ℚ := 64955888616315381551083903647/2^320

theorem small : Sheet.acc*firstMean inputL < Match2769.c := by decide +kernel
theorem slope : 4*(Match2769.c-Sheet.acc*firstMean inputL+b) ≤ Sheet.acc*e := by decide +kernel
theorem weighted :
    Sheet.acc^2*(x+(firstMean inputL)^2/10^6) ≤ 4*b*(Match2769.c-Sheet.acc*firstMean inputL+b) :=
  by decide +kernel
theorem within : b+Sheet.acc*top inputL ≤ rowL.relaxed.excess := by decide +kernel

end WinL

namespace WinM

def b : ℚ := 110780803329963820818377/2^207
def e : ℚ := 1114042924357394796515131696544343/2^220
def x : ℚ := 75266489674662625123095098197/2^320

theorem small : Sheet.acc*firstMean inputM < Match2769.c := by decide +kernel
theorem slope : 4*(Match2769.c-Sheet.acc*firstMean inputM+b) ≤ Sheet.acc*e := by decide +kernel
theorem weighted :
    Sheet.acc^2*(x+(firstMean inputM)^2/10^6) ≤ 4*b*(Match2769.c-Sheet.acc*firstMean inputM+b) :=
  by decide +kernel
theorem within : b+Sheet.acc*top inputM ≤ rowM.relaxed.excess := by decide +kernel

end WinM

namespace WinN

def b : ℚ := 309509239667108020647101/2^208
def e : ℚ := 926356489831116848354058009386595/2^220
def x : ℚ := 21857317221175913385775456973/2^318

theorem small : Sheet.acc*firstMean inputN < Match2769.c := by decide +kernel
theorem slope : 4*(Match2769.c-Sheet.acc*firstMean inputN+b) ≤ Sheet.acc*e := by decide +kernel
theorem weighted :
    Sheet.acc^2*(x+(firstMean inputN)^2/10^6) ≤ 4*b*(Match2769.c-Sheet.acc*firstMean inputN+b) :=
  by decide +kernel
theorem within : b+Sheet.acc*top inputN ≤ rowN.relaxed.excess := by decide +kernel

end WinN

namespace WinO

def b : ℚ := 430700845834743814781499/2^208
def e : ℚ := 377323845721346580496730224164379/2^219
def x : ℚ := 12388959588282560413188967987/2^317

theorem small : Sheet.acc*firstMean inputO < Match2769.c := by decide +kernel
theorem slope : 4*(Match2769.c-Sheet.acc*firstMean inputO+b) ≤ Sheet.acc*e := by decide +kernel
theorem weighted :
    Sheet.acc^2*(x+(firstMean inputO)^2/10^6) ≤ 4*b*(Match2769.c-Sheet.acc*firstMean inputO+b) :=
  by decide +kernel
theorem within : b+Sheet.acc*top inputO ≤ rowO.relaxed.excess := by decide +kernel

end WinO

end ShrincsGolfCandidate.J9.Stride91.Price.Batch

-- 2026-12-18, Kasimir. Check all 24 route multipliers against H.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open KeyW
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

namespace WinH

def numer : ℕ → ℕ := fun k => if k = 0 then 603385440051338396495 else if k = 1 then 2011284800171127988317 else 1676070666809273323597
def denom : ℕ → ℕ := fun k => if k = 0 then 39614081257132168796771975168 else if k = 1 then 79228162514264337593543950336 else 39614081257132168796771975168

end WinH

abbrev Tariff (e : ℚ) (num den : ℕ → ℕ) (k : ℕ) :=
  0 < den k ∧ threshold e k ≤ (num k:ℚ)/den k ∧
  (0 ≤ threshold e k ∧ threshold e k ≤ threshold WinH.e k) ∧
  (num k:ℚ)/den k ≤ (WinH.numer k:ℚ)/WinH.denom k

namespace WinH

theorem rows (k : ℕ) (hk : k < 3) : Tariff e numer denom k := by
  interval_cases k <;> decide +kernel

end WinH

namespace WinI

def numer : ℕ → ℕ := fun k => if k = 0 then 1192835559518026044143 else if k = 1 then 1988059265863376740239 else 414179013721536820883
def denom : ℕ → ℕ := fun k => if k = 0 then 79228162514264337593543950336 else if k = 1 then 79228162514264337593543950336 else 9903520314283042199192993792

theorem rows (k : ℕ) (hk : k < 3) : Tariff e numer denom k := by
  interval_cases k <;> decide +kernel

end WinI

namespace WinJ

def numer : ℕ → ℕ := fun k => if k = 0 then 290370595835942886841 else if k = 1 then 1935803972239619245607 else 1613169976866349371339
def denom : ℕ → ℕ := fun k => if k = 0 then 19807040628566084398385987584 else if k = 1 then 79228162514264337593543950336 else 39614081257132168796771975168

theorem rows (k : ℕ) (hk : k < 3) : Tariff e numer denom k := by
  interval_cases k <;> decide +kernel

end WinJ

namespace WinK

def numer : ℕ → ℕ := fun k => if k = 0 then 546735512594163670001 else if k = 1 then 227806463580901529167 else 3037419514412020388893
def denom : ℕ → ℕ := fun k => if k = 0 then 39614081257132168796771975168 else if k = 1 then 9903520314283042199192993792 else 79228162514264337593543950336

theorem rows (k : ℕ) (hk : k < 3) : Tariff e numer denom k := by
  interval_cases k <;> decide +kernel

end WinK

namespace WinL

def numer : ℕ → ℕ := fun k => if k = 0 then 981666257458164710845 else if k = 1 then 1636110429096941184741 else 2726850715161568641235
def denom : ℕ → ℕ := fun k => if k = 0 then 79228162514264337593543950336 else if k = 1 then 79228162514264337593543950336 else 79228162514264337593543950336

theorem rows (k : ℕ) (hk : k < 3) : Tariff e numer denom k := by
  interval_cases k <;> decide +kernel

end WinL

namespace WinM

def numer : ℕ → ℕ := fun k => if k = 0 then 833512575398071428911 else if k = 1 then 1389187625663452381519 else 2315312709439087302531
def denom : ℕ → ℕ := fun k => if k = 0 then 79228162514264337593543950336 else if k = 1 then 79228162514264337593543950336 else 79228162514264337593543950336

theorem rows (k : ℕ) (hk : k < 3) : Tariff e numer denom k := by
  interval_cases k <;> decide +kernel

end WinM

namespace WinN

def numer : ℕ → ℕ := fun k => if k = 0 then 693088001094063343171 else if k = 1 then 72196666780631598247 else 962622223741754643293
def denom : ℕ → ℕ := fun k => if k = 0 then 79228162514264337593543950336 else if k = 1 then 4951760157141521099596496896 else 39614081257132168796771975168

theorem rows (k : ℕ) (hk : k < 3) : Tariff e numer denom k := by
  interval_cases k <;> decide +kernel

end WinN

namespace WinO

def numer : ℕ → ℕ := fun k => if k = 0 then 282308844237503052679 else if k = 1 then 941029480791676842263 else 1568382467986128070437
def denom : ℕ → ℕ := fun k => if k = 0 then 39614081257132168796771975168 else if k = 1 then 79228162514264337593543950336 else 79228162514264337593543950336

theorem rows (k : ℕ) (hk : k < 3) : Tariff e numer denom k := by
  interval_cases k <;> decide +kernel

end WinO

end ShrincsGolfCandidate.J9.Stride91.Price.Batch

-- 2026-12-18, Kasimir. Use one paired price table for all signed windows.

-- 2026-12-18, Kasimir. Apply the same paired score books to all three
-- routes, then divide by the common path count at the final threshold.
namespace Pair54.Row.Live.Radix.PairedRows
open Flow Finset ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Rules)
open High.Cache.Paired (pairedMean)
open ShrincsGolfCandidate.CodeW.Paired (Selection)
open ShrincsGolfCandidate.CodeW.Paired.Line (dampPairs)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {U q m p d u y z : ℕ}

def amount (U m u y p d z : ℕ) :=
  ((totalCost m (returnAt u y p d) z : ℚ)/2^320) / (U*2^44 : ℕ)

def terms (U q : ℕ) [NeZero U] (u y p d z : ℕ) (t : ℚ) : Prop :=
  umean (Fin q → Selection) (dampPairs t (ratio (U:=U) u y p d)) ≤ (z:ℚ)/2^320

theorem account [NeZero U] (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    (card : Fintype.card (Pth U) = U*2^44)
    {g : High.Cache.Paired.Face.Laws} (valid : Rules 1 g ∧ Rules 2 g)
    {t : ℚ} (ht : 0 ≤ t) (hd : 0 < d) (hp : t*(U*2^44 : ℕ) ≤ (p:ℚ)/d)
    (hc : Checked g U q u y) (hs : pairedMean U q 2 ≤ High.Up.units m)
    (hz : terms U q u y p d z (t*(U*2^44 : ℕ))) :
    View.avgSig q (fun S => PathClip.charge t (View.Route.covDir U S)) ≤ amount U m u y p d z := by
  have H := ledger hu lq hq valid (Head.Strip.power1.route hu) (Head.Strip.power2.route hu)
    (mul_nonneg ht (Nat.cast_nonneg _)) hd hp hc hs (z:=z) hz
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  rw [card,mul_div_cancel_right₀ _ (by positivity)] at H
  exact H

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Apply the paired score to a panel of up to
-- twenty-eight loads, using the elementary estimate on the first four.
namespace Pair54.Row.Live.Radix.PairedRows
open ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Rules)
open High.Cache.Paired (pairedMean)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

structure Prices where
  first : ℕ → ℕ
  second : ℕ → ℕ
  upper : ℕ → ℕ
  pair : ℕ → ℕ
  num : ℕ
  den : ℕ

namespace Prices

def total (a : Prices) (U q : ℕ) (t M : ℚ) : ℚ :=
  if q ≤ 4 then 2*t*M
  else amount U (a.upper q) (a.first q) (a.second q) a.num a.den (a.pair q)

structure Valid (a : Prices) (g : High.Cache.Paired.Face.Laws)
    (U : ℕ) [NeZero U] (t : ℚ) : Prop where
  positive : 0 < a.den
  threshold : t*(U*2^44 : ℕ) ≤ (a.num:ℚ)/a.den
  rows : ∀ q, 5 ≤ q → q ≤ 28 → Checked g U q (a.first q) (a.second q)
  second : ∀ q, 5 ≤ q → q ≤ 28 → pairedMean U q 2 ≤ High.Up.units (a.upper q)
  terms_ok : ∀ q, 5 ≤ q → q ≤ 28 →
    terms U q (a.first q) (a.second q) a.num a.den (a.pair q) (t*(U*2^44 : ℕ))

theorem estimate {a : Prices} {U q : ℕ} [NeZero U] (hu : Lane.Route U)
    (hq : q ≤ 28) (card : Fintype.card (Pth U) = U*2^44)
    {t M : ℚ} (ht : 0 ≤ t) (hm : View.avgSig q (View.Route.covDir U) ≤ M)
    {g : High.Cache.Paired.Face.Laws} (valid : Rules 1 g ∧ Rules 2 g)
    (ha : a.Valid g U t) :
    View.avgSig q (fun S => PathClip.charge t (View.Route.covDir U S)) ≤ a.total U q t M := by
  by_cases small : q ≤ 4
  · rw [total,if_pos small]
    exact PathClip.linear ht hm
  rw [total,if_neg small]
  have h : 5 ≤ q := by omega
  exact account hu (by omega) hq card valid ht ha.positive ha.threshold
    (ha.rows q h hq) (ha.second q h hq) (ha.terms_ok q h hq)

end Prices
end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. One integer denominator for both branches of
-- the path account, so the existing Grid.diag_le sweep applies.
namespace Pair54.Row.Live.Radix.PairedRows.Prices
open ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Rules)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000

def scale (a : Prices) (U : ℕ) := a.den * (U*2^44) * 2^320

def units (a : Prices) (q b : ℕ) :=
  if q ≤ 4 then 2*a.num*b*2^120
  else a.den * totalCost (a.upper q) (returnAt (a.first q) (a.second q) a.num a.den) (a.pair q)

theorem direct {t : ℚ} {d p C : ℕ} (b : ℕ) (hd : 0 < d) (hc : 0 < C)
    (ht : t*C ≤ (p:ℚ)/d) :
    2*t*((b:ℚ)/2^200) ≤ ((2*p*b*2^120 : ℕ):ℚ)/(d*C*2^320 : ℕ) := by
  have H := (le_div_iff₀ (by positivity : 0 < (d:ℚ))).mp ht
  have H' := mul_le_mul_of_nonneg_right H (Nat.cast_nonneg (α:=ℚ) b)
  push_cast
  field_simp
  nlinarith only [H']

theorem scaled {a : Prices} {U q : ℕ} [NeZero U] {t : ℚ} (b : ℕ)
    (hd : 0 < a.den) (ht : t*(U*2^44 : ℕ) ≤ (a.num:ℚ)/a.den) :
    a.total U q t ((b:ℚ)/2^200) ≤ (a.units q b:ℚ)/a.scale U := by
  have hU : 0 < U := Nat.pos_of_ne_zero (NeZero.ne U)
  unfold total units scale
  by_cases small : q ≤ 4
  · rw [if_pos small,if_pos small]
    exact direct b hd (by positivity) ht
  rw [if_neg small,if_neg small,amount]
  push_cast
  exact le_of_eq (by field_simp <;> ring)

theorem charged {a : Prices} {U q : ℕ} [NeZero U] (hu : Lane.Route U)
    (hq : q ≤ 28) (card : Fintype.card (Pth U) = U*2^44)
    {t : ℚ} {b : ℕ} (ht : 0 ≤ t)
    (hm : View.avgSig q (View.Route.covDir U) ≤ (b:ℚ)/2^200)
    {g : High.Cache.Paired.Face.Laws} (valid : Rules 1 g ∧ Rules 2 g)
    (ha : a.Valid g U t) :
    View.avgSig q (fun S => PathClip.charge t (View.Route.covDir U S)) ≤
      (a.units q b:ℚ)/a.scale U :=
  (estimate hu hq card ht hm valid ha).trans (scaled b ha.positive ha.threshold)

end
end Pair54.Row.Live.Radix.PairedRows.Prices

-- 2026-12-18, Kasimir. Error allowance when the archived opening
-- first moment is raised by a known amount. Each coefficient keeps
-- full price at an empty second bin.
namespace ShrincsGolfCandidate.CodeW.PathClip
open Finset
set_option maxHeartbeats 1300000

def paidRate (p d m v : ℚ) := if v = 0 then 1 else min 1 (p*m/(v*d))
def paidDiff (p d e v : ℚ) := if v = 0 then 0 else min 1 (p*e/(v*d))

theorem paidRange {p d m v : ℚ} (hp : 0 ≤ p) (hd : 0 ≤ d) (hm : 0 ≤ m) (hv : 0 ≤ v) :
    0 ≤ paidRate p d m v ∧ paidRate p d m v ≤ 1 := by
  unfold paidRate
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩

theorem paidShift {p d m v e : ℚ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hm : 0 ≤ m) (hv : 0 ≤ v) (he : 0 ≤ e) :
    paidRate p d (m+e) v ≤ paidRate p d m v + paidDiff p d e v := by
  by_cases h : v = 0
  · simp [paidRate,paidDiff,h]
  simp only [paidRate,paidDiff,if_neg h,mul_add,add_div]
  have a : 0 ≤ p*m/(v*d) := by positivity
  have b : 0 ≤ p*e/(v*d) := by positivity
  rcases le_total 1 (p*m/(v*d)) with i | i
  · rw [min_eq_left i]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one b))
  rw [min_eq_right i]
  rcases le_total 1 (p*e/(v*d)) with j | j
  · rw [min_eq_left j]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left a)
  rw [min_eq_right j]
  exact min_le_right _ _

theorem priceDelta {a A b B x y : ℚ}
    (la : 0 ≤ a) (ua : a ≤ 1) (lb : 0 ≤ B) (ub : B ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : A ≤ a+x) (hb : B ≤ b+y) :
    A*B ≤ a*b+x+y := by
  linarith only [mul_le_mul_of_nonneg_right ha lb,mul_le_mul_of_nonneg_left hb la,
    mul_le_mul_of_nonneg_right ua hy,mul_le_mul_of_nonneg_left ub hx]

def shiftFee (d t u : ℚ) := (d^2+t^2)*u^2

theorem shiftPair {a A b B x y u v t : ℚ}
    (h : A*B ≤ a*b+x+y) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    2*t*(A*B*(u*v)) ≤ 2*t*(a*b*(u*v)) + shiftFee x t u + shiftFee y t v := by
  unfold shiftFee
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 2*t*u*v by positivity),
    sq_nonneg (x*u-t*v),sq_nonneg (y*v-t*u)]

variable {ι : Type}

theorem shiftSum (s : Finset ι) (a A b B x y u v p : ι → ℚ) {t : ℚ} (ht : 0 ≤ t)
    (hw : ∀ i ∈ s, 0 ≤ p i) (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (h : ∀ i ∈ s, A i * B i ≤ a i * b i + x i + y i)
    {r : ℚ} (hf : ∑ i ∈ s, p i * shiftFee (x i) t (u i) ≤ r)
    (hg : ∑ i ∈ s, p i * shiftFee (y i) t (v i) ≤ r) :
    2*t*(∑ i ∈ s, p i * (A i * B i * (u i * v i))) ≤
      2*t*(∑ i ∈ s, p i * (a i * b i * (u i * v i))) + r + r := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl hf) hg)
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm (2*t) (p i),mul_left_comm (2*t) (p i),← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (shiftPair (h i hi) (hu i hi) (hv i hi) ht) (hw i hi)

end ShrincsGolfCandidate.CodeW.PathClip

-- 2026-12-18, Kasimir. The common clipping threshold also limits
-- the cost of each marginal rounding increment, even when the
-- other coordinate has an arbitrarily high score.
namespace ShrincsGolfCandidate.CodeW.PathClip
open Finset
set_option maxHeartbeats 1300000

theorem capShift {a b d : ℚ} (t : ℚ) (hd : 0 ≤ d) (h : b ≤ a+d) :
    min t b ≤ min t a + d := by
  rcases le_total t a with e|e
  · rw [min_eq_left e]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hd)
  rw [min_eq_right e]
  exact (min_le_right _ _).trans h

theorem linearShift {x y t a b A B u v : ℚ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (h : A ≤ a+u) (g : B ≤ b+v) :
    damp t A B x y ≤ a*b*(x*y) + t*(u*x + v*y) := by
  have du := mul_nonneg hu hx
  have dv := mul_nonneg hv hy
  have ex := capShift (a:=a*x) (b:=A*x) t du
    (by simpa only [add_mul] using mul_le_mul_of_nonneg_right h hx)
  have ey := capShift (a:=b*y) (b:=B*y) t dv
    (by simpa only [add_mul] using mul_le_mul_of_nonneg_right g hy)
  have ax := mul_nonneg ha hx
  have by' := mul_nonneg hb hy
  have bx := le_min ht ax
  have qy := le_min ht (mul_nonneg hB hy)
  unfold damp cap
  refine (min_le_left _ _).trans ?_
  have step := mul_le_mul_of_nonneg_right ex qy
  have step' := mul_le_mul_of_nonneg_left ey bx
  have base := mul_le_mul (min_le_right t (a*x)) (min_le_right t (b*y)) (le_min ht by') ax
  linarith only [step,step',base,mul_le_mul_of_nonneg_left (min_le_left t (B*y)) du,
    mul_le_mul_of_nonneg_right (min_le_left t (a*x)) dv]

end ShrincsGolfCandidate.CodeW.PathClip

-- 2026-12-18, Kasimir. Translate the chosen integer fractions to
-- the clipped rates charged in the common-suffix comparison.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open PathClip
set_option maxHeartbeats 1300000

theorem chosen_paid (p d m v : ℕ) (hd : 0 < d) :
    1 - chosen p d m v = paidRate p d m v := by
  by_cases hv : v = 0
  · simp [hv,chosen,paidRate]
  have hv' : 0 < (v:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hv
  have hd' : 0 < (d:ℚ) := by positivity
  have hm := mul_pos hv' hd'
  rw [paidRate,if_neg hv'.ne',chosen]
  split
  next h =>
    have u : (v:ℚ)*d ≤ (p:ℚ)*m := by exact_mod_cast h
    have le : 1 ≤ (p:ℚ)*m/(v*d) := (le_div_iff₀ hm).mpr (by simpa using u)
    rw [sub_zero,min_eq_left le]
  next h =>
    have u : (p:ℚ)*m ≤ (v:ℚ)*d := by exact_mod_cast (le_of_not_ge h)
    have le : (p:ℚ)*m/(v*d) ≤ 1 := (div_le_iff₀ hm).mpr (by simpa using u)
    rw [min_eq_right le]
    field_simp
    <;> ring

theorem chosen_shift (p d m v e : ℕ) (hd : 0 < d) :
    1 - chosen p d (m+e) v ≤ paidRate p d m v + paidDiff p d e v := by
  rw [chosen_paid _ _ _ _ hd,Nat.cast_add]
  exact paidShift (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)

theorem paidDiff_nn (p d e v : ℕ) : 0 ≤ paidDiff p d e v := by
  unfold paidDiff
  split
  · exact le_rfl
  · exact le_min zero_le_one (by positivity)

theorem chosen_pair (p d m n v w e : ℕ) (hd : 0 < d)
    {t x y : ℚ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    damp t (1-chosen p d (m+e) v) (1-chosen p d (n+e) w) x y ≤
    paidRate p d m v * paidRate p d n w * (x*y) +
      t * (paidDiff p d e v * x + paidDiff p d e w * y) := by
  have H (i j : ℕ) : 0 ≤ paidRate p d i j :=
    (paidRange (by positivity) (by positivity) (by positivity) (by positivity)).1
  refine linearShift ht hx hy (paidDiff_nn _ _ _ _) (paidDiff_nn _ _ _ _) (H _ _) (H _ _)
    ?_ (chosen_shift _ _ _ _ _ hd) (chosen_shift _ _ _ _ _ hd)
  rw [chosen_paid _ _ _ _ hd]
  exact H _ _

end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Transport a common charged pair table to
-- another threshold with the same marginal bins. Decreasing both
-- thresholds can use the original price unchanged.
namespace ShrincsGolfCandidate.CodeW.PathClip
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem paid_scale {P D p d m v s : ℚ} (hs : 1 ≤ s) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (h : P/D ≤ s*(p/d)) :
    paidRate P D m v ≤ s*paidRate p d m v := by
  by_cases e : v = 0
  · simpa only [paidRate,e,if_true,mul_one] using hs
  have n : 0 ≤ s := zero_le_one.trans hs
  rw [paidRate,paidRate,if_neg e,if_neg e,mul_min_of_nonneg _ _ n,mul_one]
  refine min_le_min hs ?_
  have A (a b : ℚ) : a*m/(v*b) = a/b * (m/v) := by
    rw [div_mul_div_comm,mul_comm b v]
  rw [A,A p,← mul_assoc s]
  exact mul_le_mul_of_nonneg_right h (div_nonneg hm hv)

theorem damp_scale {s T t A B a b x y : ℚ}
    (hs : 0 ≤ s) (hT : 0 ≤ T) (ht : T ≤ s*t) (hy : 0 ≤ y) (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hA : A ≤ s*a) (hb : B ≤ s*b) :
    damp T A B x y ≤ s^2*damp t a b x y := by
  have pos : 0 ≤ s*t := hT.trans ht
  have E {p q z : ℚ} (e : p ≤ s*q) (h : 0 ≤ z) :
      min T (p*z) ≤ s * min t (q*z) := by
    rw [mul_min_of_nonneg _ _ hs,← mul_assoc]
    exact min_le_min ht (mul_le_mul_of_nonneg_right e h)
  unfold damp cap
  rw [mul_min_of_nonneg _ _ (sq_nonneg s)]
  refine min_le_min ?_ ?_
  · have H : 0 ≤ s*min t (a*x) := by
      rw [mul_min_of_nonneg _ _ hs]
      exact le_min pos (mul_nonneg hs (mul_nonneg ha hx))
    refine (mul_le_mul (E hA hx) (E hb hy) (le_min hT (mul_nonneg hB hy)) H).trans_eq ?_
    ring
  · linarith only [mul_self_le_mul_self hT ht]

end ShrincsGolfCandidate.CodeW.PathClip

namespace Pair54.Row.Live.Radix.PairedRows
open Flow Fold Stripe Finset ShrincsGolfCandidate.CodeW
open Mean PathClip
open ShrincsGolfCandidate.CodeW.Paired (Selection)
open ShrincsGolfCandidate.CodeW.Paired.Line
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1700000
attribute [local instance 10] Classical.propDecidable

variable {U q u y P D p d : ℕ} [NeZero U]

theorem scaled_cost (hd : 0 < d) {s : ℚ} (hs : 1 ≤ s)
    (h : (P:ℚ)/D ≤ s*((p:ℚ)/d)) (hD : 0 < D)
    (H : Fin q → Selection) (i : Pth U) :
    0 ≤ scaledRate (ratio u y p d) H i ∧
    scaledRate (ratio u y P D) H i ≤ s*scaledRate (ratio u y p d) H i := by
  let j := index (position H i)
  let m := adjust (2^196) (fun k => get u k.val + Clip.err) j
  let v := adjust 0 (fun k => get y k.val) j
  change 0 ≤ 1 - chosen p d m v ∧ 1 - chosen P D m v ≤ s * (1 - chosen p d m v)
  rw [chosen_paid _ _ _ _ hd,chosen_paid _ _ _ _ hD]
  exact ⟨(paidRange (by positivity) (by positivity) (by positivity) (by positivity)).1,
    paid_scale hs (by positivity) (by positivity) h⟩

theorem scale_terms {z Z : ℕ} {s t T : ℚ} (hs : 1 ≤ s) (hT : 0 ≤ T) (ht : T ≤ s*t)
    (hd : 0 < d) (hD : 0 < D) (h : (P:ℚ)/D ≤ s*((p:ℚ)/d))
    (hZ : s^2*z ≤ (Z:ℚ)) (hz : terms U q u y p d z t) :
    terms U q u y P D Z T := by
  unfold terms at hz ⊢
  have E : 0 ≤ s := zero_le_one.trans hs
  have F (H : Fin q → Selection) (i : Pth U) :
      0 ≤ View.Route.pathCov U (Set.range H) i := by
    unfold View.Route.pathCov
    exact umean_nonneg fun _ => by split <;> norm_num
  have H := mul_le_mul_of_nonneg_left hz (sq_nonneg s)
  rw [← mul_div_assoc,← umean_mul_left] at H
  refine le_trans ?_ (H.trans (div_le_div_of_nonneg_right hZ (by positivity)))
  refine umean_mono fun f => ?_
  unfold dampPairs
  rw [← umean_mul_left]
  refine umean_mono fun i => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = i
  · rw [if_pos e,if_pos e,mul_zero]
  rw [if_neg e,if_neg e]
  have A := scaled_cost (u:=u) (y:=y) hd hs h hD f i
  have B := scaled_cost (u:=u) (y:=y) hd hs h hD f j
  have C := scaled_cost (u:=u) (y:=y) hD le_rfl
    (show (P:ℚ)/D ≤ 1*((P:ℚ)/D) by simp) hD f j
  exact damp_scale E hT ht (F f j) (F f i) A.1 C.1 A.2 B.2

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Apply the common paired price proved for H
-- unchanged to windows with smaller clip and smaller bin thresholds.
namespace Pair54.Row.Live.Radix.PairedRows
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {U q u y P D p d z : ℕ} [NeZero U] {t T : ℚ}

theorem cheaper_terms (hd : 0 < d) (hD : 0 < D)
    (ht : 0 ≤ T ∧ T ≤ t) (h : (P:ℚ)/D ≤ (p:ℚ)/d)
    (hz : terms U q u y p d z t) :
    terms U q u y P D z T :=
  scale_terms (s:=1) le_rfl ht.1 (by simpa only [one_mul] using ht.2)
    hd hD (by simpa only [one_mul] using h) (by simp) hz

theorem cheaper_table (hd : 0 < d) (hD : 0 < D)
    (ht : 0 ≤ T ∧ T ≤ t) (h : (P:ℚ)/D ≤ (p:ℚ)/d)
    {a b price : ℕ → ℕ}
    (hz : ∀ i, 5 ≤ i → i ≤ 28 → terms U i (a i) (b i) p d (price i) t) :
    ∀ i, 5 ≤ i → i ≤ 28 → terms U i (a i) (b i) P D (price i) T :=
  fun i hl hr => cheaper_terms hd hD ht h (hz i hl hr)

end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Apply the full common-table score to the
-- paired fee windows. The joint clipping proof replaces the separate
-- diagonal and pair budget in the WinClose argument of Sikloon-btc PR
-- 1008, extending PiHiker's update to matejbester PR 974.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live.High.Cache.Paired
open Input Routes.Joint KeyW
open Pair54.Row.Live.Radix.PairedRows (Prices terms)
open Pair54.Row.Live.High.Cache.Paired.Face (Laws Rules)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

abbrev Receipts := ℕ → ℕ → ℕ × ℕ

structure Measured (r : Receipts) : Prop where
  evidence : ∃ g : Laws, (Rules 1 g ∧ Rules 2 g) ∧
    ∀ U, Lane.Route U → ∀ q, 5 ≤ q → q ≤ 28 →
      Live.Radix.PairedRows.Checked g U q (r U q).1 (r U q).2

structure Charges where
  observed : Receipts
  num : ℕ → ℕ
  den : ℕ → ℕ
  pair : ℕ → ℕ → ℕ

namespace Charges

def panel (s : Charges) (k : ℕ) : Prices where
  first q := (s.observed (Sheet.own k) q).1
  second q := (s.observed (Sheet.own k) q).2
  upper q := limitFor k q 2
  pair := s.pair k
  num := s.num k
  den := s.den k

def score (s : Charges) (k q : ℕ) := (s.panel k).units q (base k q)
def scale (s : Charges) (k : ℕ) := (s.panel k).scale (Sheet.own k)
def fees (s : Charges) : Rates := fun k q => (s.score k q : ℚ)/s.scale k

theorem total_le (d : Input) (s : Charges) :
    d.diag 1 28 s.fees ≤ Grid.diagB d 1 28 s.score s.scale :=
  Grid.diag_le d (by decide) (fun _ _ _ => rfl)

def Valid (s : Charges) (e : ℚ) : Prop :=
  ∀ k < 3, 0 < s.den k ∧ threshold e k ≤ (s.num k:ℚ)/s.den k ∧
    ∀ [NeZero (Sheet.own k)], ∀ q, 5 ≤ q → q ≤ 28 →
      terms (Sheet.own k) q ((s.panel k).first q) ((s.panel k).second q)
        (s.num k) (s.den k) (s.pair k q) (threshold e k)

theorem second_ok (k : ℕ) (hk : k < 3) (q : ℕ) (hq : 5 ≤ q) (h : q ≤ 28) :
    pairedMean (Sheet.own k) q 2 ≤ Live.High.Up.units (limitFor k q 2) := by
  rw [show Sheet.own k = owners k by interval_cases k <;> rfl]
  exact paid_limit hk (.inr rfl) (through28 (by omega) h).2

theorem sound {s : Charges} {e : ℚ} (he : 0 ≤ e) (ok : s.Valid e) (hr : Measured s.observed) :
    PriceLe e s.fees := by
  obtain ⟨allTables,all_laws,covers⟩ := hr.evidence
  intro k hk i hi
  haveI : NeZero (Sheet.own k) := ⟨by interval_cases k <;> decide⟩
  have ht : 0 ≤ cut e k := div_nonneg (factor_nn he _) (by norm_num)
  have hc : (s.panel k).Valid allTables (Sheet.own k) (cut e k) :=
    ⟨(ok k hk).1,(ok k hk).2.1,covers _ (classes hk),second_ok k hk,(ok k hk).2.2⟩
  exact Prices.charged (b:=base k (i+1)) (q:=i+1) (classes hk) (by omega) (CodeW.Cen.card_path _)
    ht (by simpa only [means,unit,Nat.cast_pow,Nat.cast_ofNat] using mean_ok k hk i hi) all_laws hc

theorem close {e b x : ℚ} {w : Window} {d : Input} {s : Charges}
    (hi : d.Checked) (hw : w.cap = d.w.cap) (he : 0 ≤ e)
    (h : EndPrices) (p : s.Valid e) (hr : Measured s.observed)
    (vx : Grid.diagB d 1 28 s.score s.scale ≤ x)
    (small : Sheet.acc*firstMean d < Match2769.c) (hb : 0 ≤ b)
    (slope : 4*(Match2769.c-Sheet.acc*firstMean d+b) ≤ Sheet.acc*e)
    (hv : Sheet.acc^2*(x+(firstMean d)^2/10^6) ≤ 4*b*(Match2769.c-Sheet.acc*firstMean d+b))
    (cost : b+Sheet.acc*top d ≤ w.excess) : w.Strong :=
  paid hi hw (pieces he (sound he p hr) mean_ok) (local_rest h)
    (base_le d) ((total_le d s).trans vx) (top_le d) small hb slope hv cost

end Charges
end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch

-- 2026-12-18, Kasimir. One common estimate on all route pairs is
-- enough for the eight windows after updating their marginal prices.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live.Radix.PairedRows
open Input Routes.Joint KeyW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

abbrev Charges.Raw := ℕ → ℕ → ℕ

def JointUpper (r : Receipts) (z : Charges.Raw) : Prop :=
  ∀ k < 3, ∀ [NeZero (Sheet.own k)], ∀ q, 5 ≤ q → q ≤ 28 →
    terms (Sheet.own k) q
      (r (Sheet.own k) q).1
      (r (Sheet.own k) q).2
      (WinH.numer k) (WinH.denom k) (z k q) (threshold WinH.e k)

theorem charges_of_common {obs : Receipts} {z : Charges.Raw} {e : ℚ} {n d : ℕ → ℕ}
    (h : JointUpper obs z) (r : ∀ k < 3, Tariff e n d k) :
    (Charges.mk obs n d z).Valid e := by
  intro k hk
  obtain ⟨hd,hp,ht,hr⟩ := r k hk
  refine ⟨hd,hp,?_⟩
  intro inst q hq hq'
  exact cheaper_terms (WinH.rows k hk).1 hd ht hr (h k hk q hq hq')


def subtotal (r : Receipts) (z : Charges.Raw) (n d : ℕ → ℕ) (i : Input) :=
  let s := Charges.mk r n d z
  Grid.diagB i 1 28 s.score s.scale

structure Totaled (r : Receipts) (z : Charges.Raw) : Prop where
  atH : subtotal r z WinH.numer WinH.denom inputH ≤ WinH.x
  atI : subtotal r z WinI.numer WinI.denom inputI ≤ WinI.x
  atJ : subtotal r z WinJ.numer WinJ.denom inputJ ≤ WinJ.x
  atK : subtotal r z WinK.numer WinK.denom inputK ≤ WinK.x
  atL : subtotal r z WinL.numer WinL.denom inputL ≤ WinL.x
  atM : subtotal r z WinM.numer WinM.denom inputM ≤ WinM.x
  atN : subtotal r z WinN.numer WinN.denom inputN ≤ WinN.x
  atO : subtotal r z WinO.numer WinO.denom inputO ≤ WinO.x

theorem common_coverage {r : Receipts} {z : Charges.Raw} (m : Measured r) (h : EndPrices)
    (j : JointUpper r z) (v : Totaled r z) : SignedCoverage := by
  apply signed_of_maxima
  · exact Charges.close (w:=signedBand) checkedH rfl (by decide +kernel : 0 ≤ WinH.e) h
      (charges_of_common j WinH.rows) m v.atH WinH.small (by decide +kernel : 0 ≤ WinH.b)
      WinH.slope WinH.weighted WinH.within
  · exact Charges.close (w:=rowI.relaxed) checkedI rfl (by decide +kernel : 0 ≤ WinI.e) h
      (charges_of_common j WinI.rows) m v.atI WinI.small (by decide +kernel : 0 ≤ WinI.b)
      WinI.slope WinI.weighted WinI.within
  · exact Charges.close (w:=rowJ.relaxed) checkedJ rfl (by decide +kernel : 0 ≤ WinJ.e) h
      (charges_of_common j WinJ.rows) m v.atJ WinJ.small (by decide +kernel : 0 ≤ WinJ.b)
      WinJ.slope WinJ.weighted WinJ.within
  · exact Charges.close (w:=rowK.relaxed) checkedK rfl (by decide +kernel : 0 ≤ WinK.e) h
      (charges_of_common j WinK.rows) m v.atK WinK.small (by decide +kernel : 0 ≤ WinK.b)
      WinK.slope WinK.weighted WinK.within
  · exact Charges.close (w:=rowL.relaxed) checkedL rfl (by decide +kernel : 0 ≤ WinL.e) h
      (charges_of_common j WinL.rows) m v.atL WinL.small (by decide +kernel : 0 ≤ WinL.b)
      WinL.slope WinL.weighted WinL.within
  · exact Charges.close (w:=rowM.relaxed) checkedM rfl (by decide +kernel : 0 ≤ WinM.e) h
      (charges_of_common j WinM.rows) m v.atM WinM.small (by decide +kernel : 0 ≤ WinM.b)
      WinM.slope WinM.weighted WinM.within
  · exact Charges.close (w:=rowN.relaxed) checkedN rfl (by decide +kernel : 0 ≤ WinN.e) h
      (charges_of_common j WinN.rows) m v.atN WinN.small (by decide +kernel : 0 ≤ WinN.b)
      WinN.slope WinN.weighted WinN.within
  · exact Charges.close (w:=rowO.relaxed) checkedO rfl (by decide +kernel : 0 ≤ WinO.e) h
      (charges_of_common j WinO.rows) m v.atO WinO.small (by decide +kernel : 0 ≤ WinO.b)
      WinO.slope WinO.weighted WinO.within

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch

-- 2026-12-18, Kasimir. Paired score certificate, PathObserved.

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace Q5K1
scoredMarks money16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0x6,0x38,0x171,0x874,0x2e05,0xea5a,0x46304,0x13e0d9,0x5588cd,0x15ebb72,0x55ea2a8,0x142a8968,0x48b89a81,0xfc3a9152,0x34a9a14f7,0xa9a166c63,0x20f4decd46,0x62efc2c7fc,0x11efd690243,0x324bd5fa153,0x8861269a1e3,0x165b056a3387,0x38b9f1dc573b,0x8b4a331286dd,0x14b0a489cb0e1,0x2f9ab073414fa,0x6a100b9726c69,0xe4e4bd41e8f01,0x1dea09a74746a9,0x3ca16ca71e6c31,0x7728f8bd88b273,0xe3305976422f9c,0x1a4680ced59541b,0x2f3711bfb9fb000,0x526eba4b50b95a4,0x8be917c4ce2db83,0xe6fda9374a475bc,0x1733163b95d45982,0x244f40ba071abde3,0x37624715e26581e3,0x52630d5a9121da28,0x779a918fdd8048d2,0xa99211eb415de497,0xeaf53ba2979293e0,0x13e6905d2ec263fe5,0x1a659c2d8eb7fcc64,0x224c4cf81bfd136df,0x2bb03baa409cf1d90,0x3699f70b9b2a6a4d3,0x43031aaf72c34d845,0x50d598a901c1a5ecb,0x5fec60de13a4c9a8c,0x7015643a308140a0d,0x8114c3d00e775d286,0x92a8d3fb70273aa1d,0xa48e809805a032b52,0xb68595b772335bff1,0xc85478f2c8af6b9f1,0xd9caf821133717705,0xeac3f5c04db7416bf,0xfb25e31658937941a,0x10ae21d641c79ebd2a,0x119f36144d4d94a029,0x1285b9a83fb0b5437b,0x136215eb07d32ea582,0x1434d5eaffaa2c8f5d]
scoredMarks money32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0xa,0x41,0x17d,0x81a,0x2916,0xc43a,0x376f2,0xee246,0x3cfb3e,0xeefc38,0x3820ae3,0xcaa4c60,0x2c01c719,0x935b6a9e,0x1dc0969d0,0x5ccf57afe,0x117c1c9b2a,0x32f50c470b,0x8fa65bdca8,0x187d92aef19,0x40a9b9407a9,0xa54cb18f196,0x199367523b76,0x3d54435f2602,0x8e7bd8133297,0x140cbd4b859de,0x2bc1de49e9609,0x5c986fc9048b9,0xbe0b88e4532ac,0x17a6f2e8caf27c,0x2db60090733727,0x55c58d4e935d9d,0x9c51797a45835a,0x114d19d6253c371,0x1dc87c5376f6fa3,0x31dcd6e8f8165f8,0x513a4324fdeb3b5,0x80d1d927205e4ab,0xc700124dd87cbd8,0x12b9f688e0aa64fe,0x1b7f7091e750bcc7,0x2767b40f23bc6951,0x37259c2704d53c28,0x4b6d2cbc027d9e26,0x64e68a9d5f6f78f2,0x841f7a519cd0072b,0xa97cf56dda96055f,0xd52ea1a216e80911,0x10725e9cf9f7a91ae,0x13f12235936e673c1,0x17c6291ed65fa63b8,0x1be4e597050cc7b92,0x203e1a0ca420a2883,0x24c0e74844be29712,0x295bf7c3d3bf1693c,0x2dfea66523526a43e,0x329a00ed8909b61e1,0x37218cfc99a86d201,0x3b8bc00ec290d176a,0x3fd2258eafbe41140,0x43f13811d24e94790,0x47e7facb1d9197b33,0x4bb76565a907c99ac,0x4f61b6b8ad5dead80,0x52e9c27b37eae9db6]
scoredMarks money64 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x7,0x2f,0x10e,0x573,0x1a66,0x78f1,0x20e98,0x88b1f,0x21f2ad,0x815ff3,0x1d9d739,0x686b139,0x162ea57f,0x48c41a46,0xe694ee62,0x2c2566066,0x82ce0a2cc,0x1770f3a343,0x411118b887,0xaee40591dc,0x1c74e585417,0x47c4b60527e,0xaf602a72353,0x19f4bfb526f9,0x3b92976cab85,0x8489c6c24846,0x11de2f149547c,0x255f9e3bb241e,0x4bd1c4dc12de8,0x9538019701fe2,0x11cf998e84461b,0x2104628f773ef9,0x3b6e22b7baf3f5,0x67e8dca394dd53,0xb08cfd992da804,0x123a5257d35e7c9,0x1d4a39f9229d6e3,0x2dcf165e50f10e5,0x45c66538524e24c,0x6793618da7485e1,0x95f22e005e2d452,0xd3dd72df5aa2ca4,0x124663ea09df62eb,0x18a8023fb61a629a,0x208c5d7724be2dea,0x2a13c7b894da42fa,0x3551ceefa49df5bd,0x424aa78e70e2a1fe,0x50f1cfdaaa5b6199,0x612a29ac5069c5c9,0x72c797b37feb45e2,0x8591f6b84c445ded,0x99491c12928b2e7c,0xada9611d4cfbae9f,0xc2703539dabdc77f,0xd76036b259a8a8d9,0xec446bd753fa47f6,0x100f25b16de53d78f,0x1154aeac7deb164f9,0x1293a1883eefba0aa,0x13cb5b6a3d5cabee1,0x14fbb72045d5b31ce,0x1624e6a8d9be13813,0x17474a7d32fb1514a]
end Q5K1

namespace Q5K2
scoredMarks money16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2,0xc,0x39,0xe1,0x345,0xb6e,0x25de,0x7759,0x16732,0x40b16,0xb2e55,0x1db97a,0x4c1517,0xbbb7ca,0x1bee232,0x4034128,0x8e977a0,0x1321d530,0x27b7466b,0x4fbea2b7,0x9ae8f56d,0x1233309f8,0x211d071f2,0x3a5315e2a,0x6379aaef1,0xa453bc079,0x1070148115,0x197f830be1,0x26592b9eaf,0x37f1599049,0x4f32174b3f,0x6cda05267c,0x915627b01c,0xbc9c030172,0xee0ac9018b,0x1245a96d88d,0x15d9f686dff,0x1976296057e,0x1ced1d961a0,0x200fecb38d7,0x22b2675c3c6,0x24af6caf65e,0x25ec7f5efba,0x265c1953dab,0x25fe76e6808,0x24e0d4b8697,0x231b58df95e,0x20ce0d8ebd6,0x1e1d69e33be,0x1b2ee419bb2,0x1825f34ce52,0x1521c574ba9,0x123bc8f4716,0xf8706e3195,0xd1031522cf,0xade395ab9b,0x8f33b72d79,0x74d9386d7b,0x5e8f2bdec2,0x4bf5bce3f8,0x3c9f5e564d,0x301afc5172,0x25fb3eb18d,0x1ddb33d1c5]
scoredMarks money32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x1,0x9,0x26,0x91,0x1fb,0x693,0x14b5,0x3e52,0xb3b2,0x1f17d,0x52cde,0xd46ef,0x20da3c,0x4e7a43,0xb51edc,0x1941c6a,0x3681486,0x71cfac2,0xe60523d,0x1c21627a,0x354dd737,0x61d5e6d2,0xadf9269b,0x12bca71b3,0x1f4bd1eb9,0x32aeab763,0x4f99d4e99,0x79492bc72,0xb356e9315,0x1016f8b804,0x166e1bf3ad,0x1e61154051,0x27fdd58c14,0x3331195674,0x3fc002a474,0x4d45ee699b,0x5b37be51ac,0x68ecefb222,0x75adc39c16,0x80c4b28a93,0x8990aaa372,0x8f955ae974,0x9287203a47,0x9250f55546,0x8f13da6409,0x892041d3ed,0x80eaf3f39e,0x76ff60d328,0x6bf173632d,0x6050b63bc7,0x549e17c977,0x4944fdb9db,0x3e97c056ad,0x34cf2e846f,0x2c0c6eb506,0x245c7164f7,0x1dbc2f7996,0x181d0e603c,0x1368f0893c,0xf85a7dacf,0xc57a93fc4,0x9c400424d,0x7b1968566]
scoredMarks money64 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x4,0x12,0x43,0xe6,0x2e3,0x8d2,0x19d0,0x4881,0xc3e9,0x1fe21,0x5018e,0xc2550,0x1c7b51,0x409847,0x8dc11f,0x12d2143,0x26b6b73,0x4d21053,0x94dc4f0,0x1165f584,0x1f875196,0x37602a70,0x5e476048,0x9b9e2683,0xf913160c,0x182a44087,0x24639e6b3,0x352b8388c,0x4b67753c2,0x67d2e0b52,0x8ad822baa,0xb4697a1d6,0xe3e13c39d,0x117f0fa5f4,0x14ea5ce844,0x18584c4454,0x1b9bde1601,0x1e86fb5cbd,0x20ef1c1c92,0x22b1a5905d,0x23b7561c7b,0x23f642f29a,0x23722fb348,0x223b523f8f,0x206bd3f9a1,0x1e248a3124,0x1b896ca265,0x18be44dc6b,0x15e3f32187,0x13167e3a74,0x106bfcb246,0xdf445ccac,0xbb942fb3e,0x9bfb06832,0x8081adee9,0x68ff01e90,0x55281474f,0x449e2bb63,0x36f9f619b,0x2bd3d8140,0x22c9908d0]
end Q5K2

namespace Q6K1
scoredMarks money16 [0,0,0,0,0,0,0,0,0,0,0,0x1,0x15,0xaa,0x47d,0x1bc9,0x9f00,0x34f36,0x1082f5,0x4d8136,0x157b065,0x5a4f19b,0x1691448b,0x5609bbf0,0x1397cc335,0x445bd6ba5,0xe4c1995d7,0x2df47cd8fa,0x8e0cf1a915,0x1a6b4a5db45,0x4bc0795ae7e,0xd174e77437b,0x22ee41f1737c,0x5a004cfd5d8c,0xe00d77f0cade,0x21b3307ceb1fa,0x4e71518098500,0xb0b15cc4360b9,0x18157d81cf9740,0x32e101da233995,0x682c2a9288d44b,0xced30bdc3d271b,0x18e664b3a12f5f4,0x2e8fbdb2bccf28a,0x5491e0ae96de789,0x95497a3925a944e,0x100472174f4da30e,0x1ac1bced76ca8de5,0x2b85a0fd7f5497e3,0x44f9ea23cc0668ca,0x6a95c5c4e7e9b38c,0xa0b13d0fdaa53f35,0xec8949d1f6af9a79,0x1542ea4a98e263de7,0x1de5ad27019a23d93,0x292299193f0c1c011,0x376b860b4dd25af93,0x492b1f32445babbde,0x5ebcf560b7c316e3d,0x7865b85f35719b7c4,0x964c7927b121e3e0b,0xb875cbf405a034cb8,0xdec1744b716fde739,0x108eafc046feb3905a,0x1368d3b8380b5eeaf9,0x167287bd6b57eeaf24,0x19a2a89c59406ecbcb,0x1cef7d84b473530783,0x204f4b93c2bc60626a,0x23b8dbdfe58d0427ca,0x2723e7c18505de641c,0x2a89630fa46bdf04ec,0x2de3a0a4d011bd9574,0x312e520b12b74db63b,0x3466670c22e93841d7,0x3789d4b4d484f345d9,0x3a974cf7ee0c70b090,0x3d8df08b2228fd3dc9,0x406d03fd3404b367c3]
scoredMarks money32 [0,0,0,0,0,0,0,0,0,0,0,0,0x2,0x1b,0xbb,0x488,0x19de,0x897f,0x2acca,0xc8b71,0x379ec1,0xe9f767,0x3a89071,0xdf8f64d,0x33075d0d,0xb28c1829,0x257854d6c,0x78e909778,0x17767dc9e9,0x462ae7446c,0xca4ea57dc6,0x232ce399c41,0x5e7cad448d1,0xf53b510d02b,0x26755fcad6ae,0x5d58e8d115de,0xdb49c1ca8828,0x1f2d4b2e14453,0x44b56eac4562d,0x92c59a664ea1c,0x1300b63efb96bc,0x26317183a78bff,0x4a83a2a1df24ec,0x8d2f9b7fc7bb18,0x103ee63d3314817,0x1d1385289845eef,0x329de0001cf6286,0x55bfe0bfebc20ae,0x8d71acfdc1ea2d8,0xe34bcada7568011,0x1640a947aca202bf,0x21ff56fbfe8403f6,0x32b0fef5482e3833,0x49cfa20d603242b4,0x69069463c88ac2c9,0x9222bb8609787bce,0xc6fb936298716bd3,0x109562a021b0ee128,0x15ac462660d6861fe,0x1bc83bc0fc3a04040,0x22f5f61f925c5914f,0x2b3993c875c2870ae,0x348dd230d17b2faf0,0x3ee4024f027188370,0x4a24c64fcf2702df8,0x56318690e2c656bc2,0x62e675045af9ec607,0x701ce55c48ac242e5,0x7dadb8496ef77757c,0x8b7399830e17ee37b,0x994cda46a989a8c9f,0xa71cc22d6d56455af,0xb4cc43772a42b3e52,0xc24a131658dceceb3,0xcf8a35508c7018766,0xdc851c192db429c74,0xe9367bd408692e6a1,0xf59bfe0e87da8cf79,0x101b3f87d35da051a1]
scoredMarks money64 [0,0,0,0,0,0,0,0,0,0,0,0,0,0x2,0x17,0x95,0x362,0x123e,0x5c24,0x1b60e,0x7b0e5,0x20cc92,0x85200a,0x2039d40,0x7760a8c,0x1a7c7df5,0x5a41243e,0x127a54758,0x3a41d7518,0xb0f963baf,0x2067cd0a8a,0x5ba302e936,0xfa4c3774fe,0x294c8388692,0x697096e3c83,0x104795559304,0x26eea305365e,0x5a2c3ba1f014,0xca5d202894b1,0x1b83630e9ad21,0x3a09efea3b266,0x76c5ec19062e4,0xebe49b2cb39f5,0x1c6de360dcc499,0x353f0dc0698153,0x60e811b9dabb98,0xab746334b59b2f,0x1270a2d56d86b21,0x1ee099ee995bf4d,0x32566fb00b45470,0x4ff0572cae8c5a7,0x7bbbcf84db86c67,0xbac9ef1601b4b05,0x1133047aabc18d39,0x18befb9655d5287f,0x22cbcb1cebb40412,0x2fda7ea97e645696,0x406ab55d07e98d4e,0x54f23c6b92e53a9d,0x6dd44220a813c87b,0x8b5918d5e0ed356d,0xada78858cc10c80c,0xd4c08b0e70b3bbff,0x1007e0e23d76f2258,0x13094ec00d79ea136,0x16499edf01cc0941a,0x19c093f7c894d5237,0x1d64f73b2cb9c89c0,0x212d315a23d3e0636,0x250fdbe536e5293ca,0x29043cf74375ab5e9,0x2d02a3152e6da0251,0x31049bf08c04f964e,0x350505778a81f3e98,0x38fffca8ad78d25b4,0x3cf2b09d53ba907bf,0x40db2210b69ae9b43,0x44b7d867a448f6f42,0x48879510dfb400eeb]
end Q6K1

namespace Q6K2
scoredMarks money16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0x1,0xb,0x38,0x100,0x426,0x1005,0x3a0d,0xc671,0x28262,0x7b7db,0x169e80,0x3f4fb2,0xa998b3,0x1b38dae,0x431fffd,0x9f2043d,0x16b0d9d4,0x31df74dd,0x69b001b7,0xd818693e,0x1aa97a7c4,0x32d8d090c,0x5dbaef75f,0xa718699ce,0x1203ab8856,0x1e14d2591f,0x30a6cea0e0,0x4c3fe03bc8,0x73dcadf8d1,0xaac7ea21c3,0xf4535aedcd,0x15373021b00,0x1ca41d7dda1,0x2597eb930e7,0x30015fdf04f,0x3bacec94d1b,0x484312eed2a,0x554b35afcd1,0x62330f61ea0,0x6e5a3161a9d,0x79202f8e2ca,0x81f394768c7,0x885f8a8016b,0x8c165a591af,0x8cf7695b351,0x8b102368375,0x86980968b6e,0x7fe8cef6437,0x7773e881d0a,0x6db7193a48d,0x633177cfd5b,0x585a13156ca,0x4d98f30119d,0x4342c018a48,0x3996f71344e,0x30c0452c340,0x28d6801c854,0x21e1a100f77,0x1bdd351e5e8,0x16bbd210a5f,0x126a3c2191a,0xed20e88736,0xbdbd1a028e,0x970806b7ff,0x77a8c9bc11,0x5e6778f0f9]
scoredMarks money32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x8,0x28,0xaa,0x295,0x95f,0x2009,0x67ca,0x13f97,0x3aa3e,0xa482d,0x1b9eee,0x472c3a,0xb02db7,0x1a37b02,0x3c1c53a,0x84d7325,0x11b33dd1,0x246e0230,0x486ef0be,0x8b377d84,0x102cc3db8,0x1d18fdce4,0x32ae49ba7,0x558262da4,0x8bd29f363,0xddb089eba,0x154f9f258c,0x1fd01bc750,0x2e1d35ae33,0x40f07431f3,0x58e32bde31,0x76516a3625,0x993c9d4b6c,0xc132eeaa2d,0xed409f0715,0x11befe8c37f,0x14b5a02990b,0x1794910fc25,0x1a367ba1943,0x1c7785912e3,0x1e38c2112e5,0x1f6324b59e9,0x1fe98bc52a0,0x1fc9a12b10a,0x1f0b839d38d,0x1dc05ac305d,0x1c001f6f528,0x19e6f623a15,0x17927c7edc0,0x151f5c8f213,0x12a760acc50,0x104025ffd93,0xdfa70ecb50,0xbe2117ea69,0x9fe3886899,0x852189b215,0x6ddaf2b0a7,0x59e97505eb,0x490cfe7e08,0x3af66b1e3e,0x2f501a5211,0x25c455d796,0x1e01b78194,0x17bdddf317]
scoredMarks money64 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x5,0x15,0x57,0x144,0x469,0xe81,0x2d51,0x86ea,0x17fe2,0x41629,0xaaf61,0x1ad886,0x40e59f,0x971dd0,0x153489c,0x2df1a3a,0x602200a,0xc26282f,0x17c109a6,0x2cef03ef,0x5245fb21,0x91e1b0b8,0xfa9a27eb,0x1a13f51d8,0x2a199f94a,0x41ed709db,0x642f06b9d,0x93ca88818,0xd3bcd0881,0x126bb7583c,0x18ec61a6ee,0x20cad5b911,0x29fa1da639,0x344e16cd39,0x3f797a493a,0x4b100fee3c,0x568d5a8b99,0x615f3d46ff,0x6af350ea91,0x72c50dfcd5,0x786aba4765,0x7b9f3bba2e,0x7c478210d5,0x7a7300c42d,0x76578500bc,0x70496330f8,0x68b166107f,0x60020a2f31,0x56ad6af417,0x4d1cedbd08,0x43ab46e222,0x3aa1043f45,0x32336c54e4,0x2a85427b66,0x23a8e23401,0x1da3213852,0x186e79c2aa,0x13fe1bcc80,0x1040a4bbab,0xd225b3dad,0xa8ee562f8,0x8728017e1,0x6bac92ef1]
end Q6K2

namespace Q7K1
scoredMarks money16 [0,0,0,0,0,0,0,0,0,0,0x4,0x2b,0x165,0x9f7,0x410b,0x18678,0x87b84,0x2bf45b,0xd544ab,0x3cd1acf,0x105f344b,0x42c7fe76,0x102b965c4,0x3ba6c544f,0xd1fe17d33,0x2c2d09f518,0x8e6957c1fb,0x1b85dadacf6,0x51be2c94c67,0xe97551dd68a,0x281da55085c8,0x6a463cc77938,0x10f86d9acfdd7,0x29d9c9fff3182,0x63b1d7ddde000,0xe591b4c30dfcd,0x1ff5c86bf52e50,0x44e91aa7adc8a4,0x8feaa1f069d4b6,0x12350869d1288be,0x23be59e1d4a9aba,0x441919d0f104cea,0x7dfd118163f8683,0xe27fdf3af1d7ef0,0x18befea853e820a7,0x2a16eebefa1b5a10,0x45b3978dc79c6ff9,0x7076204c982ca0d7,0xb0e96b1c11d416f0,0x10f858d1a6bc51b23,0x196de509c9f23ebde,0x253af747f3b532c1f,0x354ba11256416060d,0x4aa69a5ecfc4c280d,0x6663cd9bcfd8d95c9,0x899f5725d5048bea6,0xb569b6fef1339d469,0xeab6733ab009e915d,0x12a4aca4998476769a,0x174ae4176eece241ad,0x1ca1ec8dc136d86a8b,0x22a89d96be7d07be6d,0x2958b66475718130df,0x30a72cd46cbb0f0f8e,0x3884d3ea1ee3101f9f,0x40df474b02b080b17b,0x49a202213cd721e8e9,0x52b7844ba350c9224e,0x5c0a692b90c194f375,0x6586574a1213f22b39,0x6f18b68f531df14098,0x78b122b7cc55f3aefa,0x824197e60d7599f9e7,0x8bbe5ea7a3c64102e9,0x951dc2c9a3b4490615,0x9e57a4832ddd5e2115,0xa764f59d4eb4e22f56,0xb03f34586981c31dec,0xb8dff40399c8ff0c56]
scoredMarks money32 [0,0,0,0,0,0,0,0,0,0,0,0x5,0x35,0x187,0x9f8,0x3bb5,0x14b74,0x6b3f0,0x20853b,0x947d75,0x2807434,0xa39c473,0x27b8805e,0x92fedc44,0x20765ac16,0x6dba481eb,0x16368c374c,0x450c2b21ef,0xce3ff7b492,0x250bd47a5d3,0x668afdc5a5e,0x111a48c83ada,0x2c0a3d408f7d,0x6d8538072441,0x1073bf452ca42,0x263ef446981f9,0x560d6cf371a2e,0xbb84c2b8e5bfd,0x18c0291a22fefd,0x32aff0a36e83e8,0x64b8f71ac41938,0xc2534554847739,0x16c3854f8a5c42e,0x297914c0b2dfa5c,0x497d6586a12f092,0x7ebb3d257928675,0xd4cf49aab8cd10e,0x15c2e9e1989c34de,0x22b613ab982aec51,0x3602fe2097068bd8,0x520981298f457439,0x79b502529b39d74a,0xb07a390c6c02aec1,0xfa476f5f507d01c7,0x15b6561a4d23fa339,0x1d848a82ffbe4e338,0x27555c7140e6b99dd,0x3369c414757e3b509,0x41f8ef203e31254cd,0x532c113a943f462cc,0x671af7640718634fc,0x7dc9c60cbb60bc888,0x972828ea929d46905,0xb3120fdf22a772966,0xd151e46183ccd7dfc,0xf1a3f697d7ae71e8e,0x113babf4f505defd97,0x1374380df1843d57c6,0x15beace6f437682b22,0x181608de528afdcd32,0x1a75b214eda0ff4a8f,0x1cd99842f47f807344,0x1f3e44a7728550d149,0x21a0d8e0621813e9bc,0x23feff15d21748f97a,0x2656cf1264b64de102,0x28a6ac9c2e1e48216c,0x2aed23a05751799804,0x2d28c68ab9a8b0fe1d]
scoredMarks money64 [0,0,0,0,0,0,0,0,0,0,0,0,0x5,0x31,0x147,0x7ce,0x2bfd,0xe6fa,0x4704c,0x148cb4,0x59de4a,0x1747772,0x5bb378b,0x158318d9,0x4d1b6739,0x10871bbd6,0x365424856,0xab6d4df69,0x207efcf3a0,0x5eda1f1990,0x10abbb724b1,0x2d358908e05,0x765622e6880,0x12b37c299449,0x2db679d215fb,0x6c18b784535e,0xf7710d27b567,0x224a3f75d8b37,0x49afe9e1d6660,0x998e89872dafa,0x1367b4eea0ecd0,0x2616dfd7a2ccbc,0x489dfc6794ac39,0x8689f89b76adb1,0xf25b798344c188,0x1a8b570884c8830,0x2d4691c7eb3222c,0x4b34cd9c0c9b898,0x79b9d4f9cd7688e,0xc0170626570f231,0x127b87336c3a7fe2,0x1bc69d01aacd9068,0x28c63ad720483640,0x3a822951a05ad7b2,0x521fdaccad6f95c9,0x70d797cb9e18a20c,0x97e5c99c4f346657,0xc8795d5535cd9548,0x103a0c6cd02be38e7,0x14a378b16ca878072,0x19cd6563d34838f31,0x1fbc76e7045d51761,0x26700dc8ad3320c42,0x2de24f1c9b6ccac28,0x3608909f12f80bc3c,0x3ed41a9178a581cdf,0x483327b49f89af004,0x5212060043fd9dfe3,0x5c5c395509be1aeee,0x66fd8426243298be9,0x71e2c009231343203,0x7cfa77e673edd9bda,0x88353dca2a8ddd1a9,0x9385bdf403f2cea99,0x9ee0970d3db709f86,0xaa3c0410406da3b03,0xb58f67676d471b42f,0xc0d2c81e713371970,0xcbfe51b5bc00a7564]
end Q7K1

namespace Q7K2
scoredMarks money16 [0,0,0,0,0,0,0,0,0,0,0,0,0x5,0x20,0xaf,0x333,0xdd6,0x377e,0xd024,0x2dd23,0x982fb,0x1de41f,0x592587,0xfcfa9e,0x2acaa6c,0x6eac4dc,0x112053b8,0x28a84844,0x5cac1b5e,0xcb0fe9ea,0x1ac352821,0x365e072ec,0x6a7da6811,0xc949f0186,0x16f72ea068,0x288470f63a,0x4522631aa2,0x7229c0e05e,0xb690e79e5b,0x11ae9f71a68,0x1a91cd69599,0x26bc9dbf8d9,0x36d4caf00d6,0x4b66852564e,0x64cba92f63b,0x8312a0ad388,0xa5e90d0732d,0xcc8e99c18ae,0xf5d3a66e905,0x12025e789b81,0x149aae6f239b,0x17065e0fc6a9,0x192646067b01,0x1adebaaba085,0x1c1a0d2a4994,0x1cca62969888,0x1ceaa939f936,0x1c7e991bd135,0x1b91d1e73de6,0x1a3646c25b96,0x18823bb10ec7,0x168e1de52932,0x147279fd4851,0x124643e53055,0x101d90148915,0xe08c9866c15,0xc145e4e12e4,0xa48d029f4a7,0x8ab0f8f5b3f,0x73d05e6c5d2,0x5fe35e77435,0x4ec5db53aaf,0x4040c2ca0f7,0x34120841fa1,0x29f30558fff,0x219d3e07f05,0x1acdad30bda,0x1546d45d147,0x10d1d15d52c]
scoredMarks money32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0x4,0x1a,0x7c,0x21a,0x870,0x1fa8,0x6f99,0x1732b,0x490c9,0xda6d4,0x26dcd0,0x6990ab,0x1122b80,0x2aa03bd,0x65b7cbc,0xe92b684,0x20214fa6,0x4435778c,0x8b905a8a,0x1137da529,0x20d0f7abf,0x3c6fc693e,0x6ba1a5a9f,0xb97c23e85,0x13586bee5e,0x1f47a3833d,0x31095676e1,0x4a93bd86bb,0x6e1946ee56,0x9ddf3b6b18,0xdc0091e396,0x12a205143f7,0x18913615345,0x1f88dc65620,0x276e1d07523,0x300dfc24414,0x391e14e41fd,0x42406394d0d,0x4b09f6b5ca9,0x530bd5bc181,0x59dcfeb7817,0x5f241ff76f0,0x629fb6d7eb3,0x642b805010d,0x63c29b3c0d2,0x617e45eeaf6,0x5d91a36f4e2,0x58435835494,0x51e6032a1f1,0x4ad09b1222a,0x435791b44ad,0x3bc75bbf705,0x3460af77341,0x2d5683e0045,0x26cda12eff4,0x20dd6eec66d,0x1b919cb1067,0x16ec444196a,0x12e831b14ea,0xf7b127aa37,0xc97623fed3,0xa2dffa3415,0x82f635d6aa,0x68c7ebfe74,0x5374d60268,0x423289a343]
scoredMarks money64 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0x2,0xf,0x45,0x11f,0x44d,0xf66,0x33f6,0xa5ee,0x1f71f,0x5ac87,0xfa214,0x2930b7,0x67f88a,0xfbd075,0x24a0416,0x5200534,0xb0d2add,0x16f9aa75,0x2e17706b,0x594d65c2,0xa73b1d20,0x12ee4c79a,0x212f89f60,0x3856ca033,0x5caef301b,0x93d589332,0xe4c07f762,0x1578f77cb3,0x1f51733ccf,0x2c61d5de4d,0x3d247e5e09,0x51ed48cced,0x6ad3fc0768,0x87a10fb963,0xa7c099be4d,0xca3edbd11a,0xedd0bfd0b1,0x110e8b6591b,0x131d63b0bcb,0x14eec36b09f,0x166a90cbd43,0x177dab042c9,0x181b9bfb0c7,0x183f83752b9,0x17ec2690db1,0x172b31b2ade,0x160bd851ada,0x14a1107ca32,0x12ffad82a5f,0x113c96f2f6f,0xf6b4a7498f,0xd9cc412c21,0xbded5af456,0xa3be680c26,0x8bb089f169,0x7604d1144f,0x62d3df45bb,0x52168ecef0,0x43ae8b4be9,0x376e1ecc41,0x2d1ec6bab5,0x248666dcd0,0x1d6b21511f,0x1795f8fb9a,0x12d473204f]
end Q7K2

namespace Q8K1
scoredMarks money16 [0,0,0,0,0,0,0,0,0,0x5,0x41,0x236,0x10d5,0x7404,0x2db6b,0x10997f,0x596b58,0x1c0f870,0x83ee033,0x2473000f,0x980764c0,0x258367dae,0x8c93d7a3b,0x1f54474bfd,0x6a880dc164,0x15a1f204062,0x4345d78950d,0xc88dc6117fb,0x23dfaac965f7,0x62b093d56d97,0x10547c683db2e,0x29a6b40dbe728,0x6672d9e1fad6f,0xf33c43bb6cc9b,0x22dea7deea6564,0x4d55963902549f,0xa5f7887d711ab4,0x158ed93f0971e5a,0x2b6baa1eb274fe3,0x54d0e3074c989cb,0xa0cacffa7ef78bb,0x1280cbf083479fe6,0x211c35e1fa8a4df6,0x399fa661368956d7,0x619a8e37735463b4,0xa103c3f6853c04c2,0x102e27e42a26e7125,0x195f9cfe29b0d6213,0x26d6297f15b6365d8,0x3a0fab6a41fb84d45,0x54d8dcdce9b6788ee,0x7949d39af09a65ccc,0xa9bb31aeb6e6b1e23,0xe8b3743461bbb1234,0x138ccb9d2234ade747,0x19c9464250eb72e537,0x21666f4168ff738579,0x2a84b4338417158e33,0x353d09d1dc4eb3b487,0x419f323c82ed65b9d8,0x4fb095732ec24ce8b6,0x5f6bc9db2010d3ae67,0x70c0d6f2eb02dd4ea9,0x83962791b7e0084475,0x97ca0e5bef52b18378,0xad34b103ed2f7438c4,0xc3aa27155eea13d284,0xdafc97e480a87d11b9,0xf2fe282ecb98897b28,0x10b8291a99c19ffbe6f,0x124604b62571803164e,0x13d7137ab134fec0f86,0x15692d9cae3b402003a,0x16fa62192bb7683b1d6,0x1888ee4670d0358bf30,0x1a1332195d0886856a1,0x1b97a32761bf25dabc1,0x1d14c059768bf4b6080,0x1e8907f592b4e5ca484]
scoredMarks money32 [0,0,0,0,0,0,0,0,0,0,0x9,0x51,0x275,0x10e6,0x6a50,0x268b5,0xcf833,0x41246a,0x132a245,0x54e11d6,0x162f3cca,0x57de1c3c,0x14a876c09,0x49fb8bdba,0xfccbc6508,0x339c18b49d,0xa1704aa70f,0x1e4586a2d76,0x573af8bab8b,0xf1bc84907c3,0x2850304eb98e,0x67adf58ced62,0x1014588bd81c6,0x26885a74c2069,0x5940c49d67209,0xc7fdff4f41fc2,0x1b1d9c82d3e4f6,0x38fddd27b1e2da,0x7423bc49dc1b8c,0xe5a1b934ae5298,0x1b8d23f062580a8,0x3362bd31942c46e,0x5d2c9e9ffa4a92b,0xa45b22a84bc3a10,0x11a38a329218ef4d,0x1d80c620b4e0a5fb,0x301949693265acd2,0x4c7b0b2299818ad7,0x76afb204d05082f8,0xb3df8e1610c4551a,0x10a673217e6ae1245,0x181d89974c976b8fe,0x222e1958509101950,0x2f71358a62315c307,0x4088a47d5e1f4e543,0x5617962d02d5bf493,0x70ba0eca904200b53,0x90fbbc5222f3e3932,0xb74f155b19804424e,0xe405a87fd2b55045e,0x1174a6b888834e9b12,0x1511ea2e794a828364,0x19159adb0aac52ad5a,0x1d7abac75fd4d6973d,0x223a2a7e4193778894,0x274b19a7377d8b2363,0x2ca38973aa9c42c101,0x3238d3a26a395a1d05,0x380029a30440dbf5e0,0x3def0176d00c13d89c,0x43fb68deaa6526a7fb,0x4a1c3abb23164673ca,0x504935db6ca0c1e886,0x567af78308b5c2988e,0x5caade7cae23adbc1c,0x62d2dd7dd3ffc432d3,0x68ed44c8babe20cfd5,0x6ef48b431c85aa6f71,0x74e31e88f4b09df2f4]
scoredMarks money64 [0,0,0,0,0,0,0,0,0,0,0,0x9,0x4e,0x22c,0xde6,0x51da,0x1bf0b,0x8e537,0x2a7625,0xbeb32e,0x328ac2b,0xcb010b5,0x30673964,0xafd2700d,0x2617282b3,0x7e3d463f0,0x190bade143,0x4c45142bbf,0xdf21110625,0x273eb010fbc,0x6a5c7441087,0x115e8e310924,0x2bcc4d84ba11,0x6aad82a4cbb8,0xfb31ea3fffb8,0x23c48deba9504,0x4ee6b2226bdea,0xa8a520e7259e0,0x15d820c837f260,0x2bec68847a4bdb,0x55be87916e139d,0xa29a4d9ef30cf9,0x12bba049b6716fa,0x219589f3bd625dc,0x3a97f14c2b396f2,0x638acdf87b3a62a,0xa4c3d0d12cda17d,0x109e0ecd82bdaa55,0x1a2888ad4fe8637f,0x2831982e59fe13dd,0x3c52ec19e2d4b4b3,0x587d733524cf260f,0x7ef63e00869b0205,0xb24b525de8d0c1f8,0xf53fcc17fecd7a0e,0x14aafb8f7b51c5e0a,0x1b56d520781b54db7,0x2381a5052dd96be9f,0x2d500ea80941324c9,0x38df05dd839e2a33e,0x46420aa4a48555e02,0x5582063475c92ccd9,0x669ce468cddc47808,0x7985ee1dfcb87ea70,0x8e26d2c53948df623,0xa4613ce29214ca368,0xbc10c0b996b360280,0xd50cef5c669265597,0xef2b5a5f63a75b716,0x10a415c42ab0ebe4c5,0x126258528e7ff2d9c3,0x142b09891f7214aa42,0x15fbe15cbafb3ef99e,0x17d2c5087765f28165,0x19adc28f16366cc8e6,0x1b8b07a7cc6fe7f812,0x1d68d5e061b0c8ebfa,0x1f4575e68fc166d4d5,0x211f2bda895aa4f3f0]
end Q8K1

namespace Q8K2
scoredMarks money16 [0,0,0,0,0,0,0,0,0,0,0x1,0xb,0x4a,0x195,0x7cc,0x232e,0x92e4,0x23ad0,0x81a75,0x1ba884,0x58fd63,0x10ec916,0x30d8165,0x860b629,0x15e97470,0x36bad3d3,0x82c7a897,0x12b74ec0c,0x292036c78,0x56d5c4598,0xb063ff220,0x1591748b7c,0x28ae4b2665,0x4a0b727809,0x822b7db736,0xdd35794473,0x16bad76aca5,0x242e032e747,0x37cc0dbce79,0x536f6ae9b96,0x790e75aa5dd,0xaa8adac1c9e,0xe97200882ee,0x136b47be7370,0x1925e3c75333,0x1fb5b786214f,0x26f56a420555,0x2eab96ffb1d3,0x368d60251c4a,0x3e4373a87c0f,0x4571000b33d6,0x4bbbbf8190c8,0x50d4098c0119,0x547bd76d2bf3,0x568bd55ca3e5,0x56f5ee1b809b,0x55c526003395,0x531b006c5004,0x4f2afc47e812,0x4a34e56ba9fa,0x447ec5e0cfc7,0x3e4f2e453497,0x37e861a3bbb6,0x3184ba581db2,0x2b546662c96a,0x257c6aa1ca4a,0x2016bae066a6,0x1b332227e6b7,0x16d8b1da98ea,0x130773be5429,0xfba275570b6,0xce7e209d6d3,0xa8578ca27d2,0x886a6d70a5c,0x6deef9f805e,0x58240779528,0x4655afb9478,0x37e12a90ba9,0x2c368483371]
scoredMarks money32 [0,0,0,0,0,0,0,0,0,0,0,0x1,0x9,0x39,0x120,0x516,0x153e,0x529b,0x12c8e,0x403c8,0xcf34f,0x27882d,0x72856c,0x13ba3a0,0x33d89cf,0x823024a,0x138e7ada,0x2d101b52,0x63b144be,0xd4073949,0x1b20ba907,0x3582e9877,0x65d06e5ad,0xbb07dc979,0x14c0151342,0x239fd39633,0x3b3286404f,0x5f48bd7c30,0x94aafb3c36,0xe101f3c5c6,0x14a90b9be0e,0x1d7b9156381,0x28e4a5e36ed,0x372a634105d,0x486d28a91fc,0x5c99ae200ae,0x735e83d841d,0x8c275f27bc8,0xa61ffbe373f,0xc03f4894a1e,0xd95a3c118ff,0xf03c58676ab,0x103c2ccdb950,0x112f69d07302,0x11d224dcd257,0x121e0540417c,0x12120b1f18f6,0x11b2595da6b6,0x110781c425da,0x101d756b563f,0xf0243f45850,0xdc4d49e00ab,0xc73be24ab81,0xb1c57c85803,0x9ca1182afb8,0x88615cc6cda,0x7572e074ce8,0x641dc939892,0x5489cd76a07,0x46c39872eb5,0x3ac2b800fbf,0x306f69b4e73,0x27a7d47bfd0,0x20446dc8087,0x1a1b7291b08,0x15037a31faa,0x10d53bd2039,0xd6ca8b48ba,0xaa9803e9cc]
scoredMarks money64 [0,0,0,0,0,0,0,0,0,0,0,0,0,0x6,0x24,0xab,0x2d8,0xb40,0x2988,0x9006,0x1d714,0x5b22d,0x10bbbf,0x2ec634,0x7cb04c,0x13da1df,0x3069e39,0x7136f88,0xfe3e045,0x22501fdd,0x47559d7e,0x8eee8127,0x1144d8e0c,0x203cb33f6,0x3a2a11439,0x65832ac1d,0xab80ed214,0x118b177778,0x1bd571df18,0x2ad63e550b,0x3ffde180d8,0x5cd829dc27,0x82e901dfd2,0xb37ca9bc5c,0xef6f5b83f7,0x136f334f891,0x1895d8c1c72,0x1e505ad3ee5,0x2473de00c99,0x2ac6c57fbcc,0x31044cfe456,0x36e1dec2668,0x3c15850375d,0x405c9cb6ad3,0x4381df30a95,0x4561f2d33e3,0x45edf326136,0x452bb76bc44,0x4333f91ca1d,0x402ec7acf0f,0x3c4ee7d6164,0x37ccccf55ab,0x32e1cd3a2d7,0x2dc40d3fa22,0x28a36ffe478,0x23a7a7537dc,0x1eef57e5e72,0x1a9025c68de,0x16976f37944,0x130b77280c7,0xfecc63fb11,0xd379435517,0xae5184fceb,0x8ecacca338,0x744bbbd64f,0x5e3746b0eb,0x4bf4d39a0a,0x3cf59badd3,0x30b7d43f3a]
end Q8K2

namespace Q9K1
scoredMarks money16 [0,0,0,0,0,0,0,0,0x5,0x4b,0x2c2,0x1673,0xa423,0x442ec,0x19f3af,0x91c8a1,0x2f7c4e6,0xe6c230c,0x41a457f5,0x118e96752,0x46e3d2024,0x10ee4bf8bb,0x3d66147582,0xd3d1f905b1,0x2b8b5e42db6,0x88d1dc027d0,0x19b674c1634d,0x4a1bd1703ddc,0xcd0905eeb1a8,0x221446ccb484d,0x5738f0c9a9896,0xd71729751247d,0x1ff99c24190bc0,0x496dfcf1b350cc,0xa2f6c0a2b794ee,0x15dd5043874a84b,0x2d705e11ba9f8db,0x5b7e94b1607175a,0xb2a4a7581a1fab4,0x1527c869382f8518,0x26edc479d33e335c,0x459f08fadb1346bb,0x791a8e476a855edb,0xcd0a68c52a551f99,0x152268d6548250c51,0x21f9cd0ffd5aaa189,0x354832bae8afb814b,0x5192c946ce3edc4e4,0x7a02e33d993efc55f,0xb26dd0fed4d73e506,0xff50e4b29fa4bd5a8,0x165bef4af671db0ede,0x1eb3dfa86df7da3811,0x295952dc33d0af08c3,0x36a8df6fbf318c407f,0x46fac02c17304b6818,0x5a9e23f07f78c788f8,0x71d4b60b4f910ca37a,0x8ccec85a4f7fa09962,0xaba879c3031c75ad3a,0xce6818e10b68aec46a,0xf4fde044dbb314099a,0x11f4504994cebde3555,0x14d05eae60395ab46a2,0x17df942586b79e2e7a1,0x1b1cbac50fff8194059,0x1e82197cb54cccbdaab,0x2209af9c4f67107e67a,0x25ad6990cc8d9c1c216,0x29674b65ea6185b1490,0x2d318ef609b85b7d838,0x3106b51d49352704473,0x34e18aa420967b28ea5,0x38bd22cce887ed39e96,0x3c94ca63e4b16909a5b,0x4063f6c7b8f947b6569,0x44263482f02fcf58d90,0x47d718b5542ffde2645,0x4b7237c034c7d07d9b6]
scoredMarks money32 [0,0,0,0,0,0,0,0,0,0x9,0x62,0x324,0x16eb,0x97f3,0x39bdd,0x14431f,0x69a6aa,0x2022244,0x929305a,0x2751a6a2,0x9f54eda7,0x2636f2b5f,0x8b3fd81b7,0x1e2f802067,0x63de348e30,0x13bcac72e42,0x3bc11b5317c,0xad7c8769560,0x1e3bb2222ac1,0x5111384dfa06,0xd14c58387385,0x208e1d7c7d5a8,0x4e2eaf8c5e0dc,0xb55c8fdd3eca9,0x196c1e715c6e81,0x372cde774ccec7,0x73fa92c63f1fcf,0xec4d81ea51427b,0x1d309d6af992460,0x38019b034b42de1,0x6865098bc94c422,0xbd2d40f7267017f,0x14d82a85960b933d,0x23c678b241b029b7,0x3bd132887eadff50,0x61808379ec9804e4,0x9b0a00365e442dad,0xf0a9154f07353632,0x16cec94dd4d86b458,0x21cec6a8fc35f6062,0x3105994a1079d4cdc,0x4595babce4cacd3f1,0x60c32dccda19904d3,0x83e9b1f5b546daa91,0xb06f50e8c6355864d,0xe7b40eee82c6bdcc0,0x12afffc3b879e16add,0x17b713738a5f6edd66,0x1d9eb8d61d88938923,0x2470b4a46dd515519d,0x2c31c6e339904640a9,0x34e170651b088a8758,0x3e7a0cbf6c9153bc2b,0x48f139fc6e4546b0f8,0x54387fc19422c04c04,0x603e226f0fc177301d,0x6cee0c4ec00776f653,0x7a32b72104ebc2b850,0x87f602be8b76e1c8b5,0x9621e97b7bdd289b84,0xa4a107d6b48f36c67a,0xb35ef23f62c6c1dc3e,0xc24858f79cf405aa79,0xd14aff0468b55bd17a,0xe0558d62806877b4c2,0xef574ef9764a6a3c9c,0xfe3fe394687fe7a137,0x10cfef81d51cbf2fc9c,0x11b84104b78d98ea068]
scoredMarks money64 [0,0,0,0,0,0,0,0,0,0,0xb,0x64,0x2f2,0x13de,0x7a9a,0x2ba66,0xe6dc0,0x47360e,0x14967db,0x599b452,0x17037bb1,0x598f4875,0x14af7ff42,0x48c4e237b,0xf43893582,0x30f7c91fbf,0x966f1f8828,0x1bb452578bd,0x4e6a22698e0,0xd57a9ce5206,0x22fb4526d90c,0x586d22ddef48,0xd7bc2a6adbde,0x1fc7d28148d50,0x486f116d59da1,0x9fc6f4171d823,0x15560602c5cb89,0x2c305cc0ec342c,0x58c79d6a506e92,0xad2667ef8e44fd,0x1480c10dbec88d4,0x25c26042ac047da,0x43a3ff35fbaee32,0x75ef990438661dc,0xc8451786e2ddc16,0x14b6e14a9fdb0255,0x216dfc74e9e05772,0x34a50d14f381f15b,0x50f3a391c8d54c0c,0x79a0e187799aec24,0xb2ae6c5a2bb25bbd,0x100d71b7d03347203,0x1697e46f583c877d2,0x1f28dfb547948dd34,0x2a2444a6bb535e52b,0x37ef22e88c42b0119,0x48eb0a0dd2f061b7f,0x5d71233a926bc698e,0x75cd85f027b96cc82,0x923b38aba7623e2e4,0xb2e13b9e0fb73953c,0xd7d0dc7368daab79e,0x101056b5373426ad37,0x12e654187db7f2770d,0x15fc3e79ec1d7220e5,0x194e50ff9a65be6b0d,0x1cd800dba9301bc320,0x209436ec72184b2f6b,0x247d8681c7ef3e5755,0x288e5d2e598f9f7d31,0x2cc128b90e96dd744b,0x311071815d14ca6dca,0x3576e8e3966525ef7f,0x39ef6c53654317bc6e,0x3e74fef240b7526ce2,0x4302bc4d7d7e681661,0x4793c790e33f230e85,0x4c233ab63f189ca981,0x50ac18f6977b3ca664]
end Q9K1

namespace Q9K2
scoredMarks money16 [0,0,0,0,0,0,0,0,0,0x1,0x13,0x80,0x2e9,0xf16,0x476f,0x13762,0x4e97a,0x12792d,0x40ff47,0xd6cee8,0x29d34a1,0x7b37ba2,0x1583bfe6,0x39245acd,0x909bed78,0x15d68ad9b,0x3278a1817,0x6fc2562c7,0xed74f1e91,0x1e4c7d34be,0x3b82a6fa32,0x70953ea206,0xcd5e98c11d,0x1699837412a,0x267192570ac,0x3f3cd7de231,0x64ad4f17fb1,0x9b416804209,0xe819627ce38,0x150a04fd4128,0x1da064154c9b,0x28892095805e,0x35edb513c6db,0x45d075f7d732,0x580291a40076,0x6c1e54e5f3bf,0x81875d5814e1,0x977194e081f3,0xaceebdeb60e1,0xc10136971940,0xd2b1a8084bf4,0xe124cb6c0013,0xebae658a5567,0xf1df138ba195,0xf38b6216db30,0xf0cbb9b713e7,0xe9f5b88ca5dc,0xdf9068f210ff,0xd245475c4e74,0xc2d02d4c2268,0xb1f0058a3ece,0xa059bf241547,0x8eae66f995d9,0x7d74c04037d9,0x6d1639ba4cc8,0x5ddec4e03745,0x4ffee2021e35,0x438f253f9d24,0x38948435c5fe,0x2f04d9b5cf38,0x26cb32614922,0x1fcb9b2a7eb6,0x19e64c617b50,0x14fa267f7278,0x10e68894e8a7,0xd8c93b82b4c,0xacff4668ccf,0x8974c0d0467,0x6cc535850e4]
scoredMarks money32 [0,0,0,0,0,0,0,0,0,0,0x1,0x11,0x67,0x216,0x9e7,0x2b29,0xae62,0x290b8,0x90b91,0x1dfab1,0x5dba6f,0x1154729,0x30a5251,0x81e291c,0x14a9d6dc,0x323e56b0,0x74e96b1b,0x104c420cd,0x22e5a4579,0x47d47383b,0x8e4eb7887,0x10faeb0fb1,0x1f45a23a0d,0x379d57857f,0x5f9952bfec,0x9efa5ce245,0xfffb92c2a9,0x18f6ae43d68,0x25c66daee77,0x377a24ea702,0x4f21abddd05,0x6db438572dc,0x93ec4ff40e7,0xc220da2fb75,0xf820d84d41d,0x135182550921,0x1778354b686f,0x1bd372d3dc1d,0x2037d7f07e2c,0x24745a93d516,0x28563b92917c,0x2bad65e07e16,0x2e50a90d79a9,0x3021412f22bf,0x310d3b7dd28a,0x3110765cbdea,0x30343322c824,0x2e8d64a293a9,0x2c3a0db98152,0x295e1953dbb7,0x26201806df99,0x22a64155130b,0x1f13fd5539e0,0x1b881d40d032,0x181bcc56d710,0x14e22adb236b,0x11e87512e8cf,0xf36904ca0c9,0xccfd7270c37,0xab4027c4fa7,0x8e013710fcf,0x74f2b466cd2,0x5fb4546f270,0x4ddcd9d502e,0x3f014b94795,0x32ba21af8fa,0x28a6b27676e,0x206f35d68e2,0x19c5b35d8f5]
scoredMarks money64 [0,0,0,0,0,0,0,0,0,0,0,0x1,0xb,0x44,0x14e,0x5ca,0x17c1,0x5ac7,0x14498,0x442f4,0xd829e,0x288746,0x735dbb,0x138664a,0x3268e5b,0x7c571de,0x1258c160,0x29867e74,0x5a3e37fa,0xbc90298a,0x17b4e9109,0x2df64d489,0x55fa8c3cc,0x9b566935c,0x10f4e902b8,0x1ca7b9cfd7,0x2ee4679fe8,0x4a5d9874ac,0x72609e0bc6,0xaabb567a66,0xf7828e429d,0x15cb5c946a1,0x1ddc33c86ae,0x27cf61ea7b3,0x33ae0e07f36,0x415da80a28c,0x509a82de41c,0x60f69841d1f,0x71dd5a0778b,0x829cb26a10f,0x9272754f089,0xa09cb60a452,0xac6ae64cf21,0xb54d74260d1,0xbae1d8fda75,0xbcf9a4139be,0xbb9bddb7ac3,0xb700ffef8ee,0xaf8a818914a,0xa5b77134ab8,0x9a17d05f825,0x8d404490b2f,0x7fbf63cd0d0,0x72156e5897f,0x64aecffe7dd,0x57e159c6b8a,0x4bebd7a2417,0x40f778acdaa,0x371a71e298d,0x2e5b4be3618,0x26b464273a4,0x201748be256,0x1a6fb4e49f4,0x15a61010016,0x11a1666f135,0xe48e0b4cd8,0xb84c9fc2cb,0x93f36db4f6,0x76461a6aa0]
end Q9K2

namespace Q10K1
scoredMarks money16 [0,0,0,0,0,0,0,0x4,0x45,0x2c3,0x1830,0xbcf5,0x533db,0x2161d7,0xc476f5,0x42b64ee,0x150783a3,0x62f1dca4,0x1b42b8703,0x7104a9fc1,0x1ba28f1f3e,0x665564fee3,0x167a5a3a97b,0x4b281410ec1,0xef985664700,0x2d9b4a3d717b,0x84ef151aaa1a,0x17371977c3b5d,0x3e470485f7448,0xa09d96fa0bae8,0x18ebf861bf99f1,0x3ba1121e3cb77d,0x89a78365c0e6da,0x132eb73c20d3e0c,0x2959824f0d71ed6,0x5640f89e253b7e2,0xae443b4b343e27a,0x1555073fa820b0a7,0x28894481db19e384,0x4acb91b9d2909d4b,0x861d15e3a0b24755,0xe9dfb1f9b3d84379,0x18cf378280928241b,0x29041b103c3730d02,0x4219c0e1c2d457ac1,0x67ebeacfa93a056d8,0x9f82a5f010ff8b72e,0xef376f003c13d9726,0x15ecb0521e884b98c5,0x1f7652c5e37820c300,0x2c378cb4b1cd24217b,0x3ce8917db26c3803df,0x524cfbcb3d0933ee33,0x6d2c79852958a00392,0x8e4a3603563343b3a3,0xb65ba6f12cc6910501,0xe5ff7ce565e012ba71,0x11db57cbe2c62aac095,0x15dd7f1614fa7358e1d,0x1a6973a14d00a91fbea,0x1f7f7bf5ee36e9dcbeb,0x251d2586218cf99bfa0,0x2b3d6ee358881e36287,0x31d90f95c5060fa59e1,0x38e6d53fc7ee11972f6,0x405c0cb6564e5761337,0x482cedbbd52a03e4b61,0x504d00e7e9c5c0f8dae,0x58af78c5e302472b21b,0x6147792293ed3ecc810,0x6a0849b868eace19fcc,0x72e573c01c3fc206301,0x7bd2cc3b5d1f0fb927c,0x84c46eddebcd952d5d0,0x8daeaf06616816ccd63,0x968604ffed76f287ce8,0x9f3efd9caffef3aede6,0xa7ce3119bba21703104,0xb028445c5cc5f8a5357]
scoredMarks money32 [0,0,0,0,0,0,0,0,0x8,0x5e,0x343,0x1972,0xb2d5,0x47963,0x1a50b1,0x8f0936,0x2d273c1,0xd4f10a7,0x3ad9ce7e,0xf4ebfea3,0x3c2845d4f,0xdfe794e0c,0x3176180178,0xa6686ff8f1,0x2161452ab5a,0x6665cab5549,0x12cc5d74274e,0x34f4ccd8a443,0x8f49f4d2174f,0x174e819e87007,0x3a69c88734f57,0x8d27cd1e950a1,0x1493e926cf5cd5,0x2e608127204e64,0x651757ad186b1c,0xd55216ba3bde0f,0x1b4288c9e3bde34,0x360cbf50a3f68a7,0x6802946ac531ec6,0xc267f95c10c86f4,0x161351dd3e09789e,0x270405f79464ca84,0x43208507ad02020c,0x7082fa7f8b443dd7,0xb7d82ee14d53952e,0x12511047e33b299d2,0x1c817bdadeee5cbd6,0x2b575c3dade27b9fb,0x406d1d46475a095b9,0x5db2c1c236fcc1cd0,0x856bf1aa74981dcec,0xba271dea91d6ddba0,0xfead2402f9c55d1ea,0x155e9b2ab310ba7747,0x1c2cd9f09c9c0f9410,0x2482d38e26a986e636,0x2e89d52f8273312f32,0x3a65203ab54b93f8df,0x48302083cb6a71b4fc,0x57fd1369f129882233,0x69d439cbd2e19f39fb,0x7db39f43749dd89dc5,0x938f7172d9bc70826a,0xab52d49c93c08a3330,0xc4e118dd48f7fd0ee0,0xe0172dca1a7cf3a30d,0xfccd30d5881bdd5744,0x11ad7f4f3444dce4631,0x13a0a6695f46e84e8ab,0x15a36b577e588b43f3f,0x17b2f350ea88a9418ca,0x19cc6ecae7161f97bc6,0x1bed1d8e6d753084ecd,0x1e124e8063b9431bd97,0x20395c3238788529f81,0x225fa7a78e45e1386dd,0x248292e1fa70c36e9c9,0x269f7ca9c11df71fbfb,0x28b3beb1be27306f4f6]
scoredMarks money64 [0,0,0,0,0,0,0,0,0,0xb,0x68,0x344,0x175d,0x97ee,0x38aab,0x13873d,0x640a76,0x1de775f,0x86188bc,0x235e9366,0x8cf35b2c,0x21400a1a4,0x772ee6d3c,0x196affd156,0x52bf836101,0x1018426606e,0x2ff77a3d2b1,0x891fda1ddda,0x1789508ca6e6,0x3e2e237ac262,0x9e3a630b6b63,0x184475e45d879,0x397d42fc6a1a9,0x839cc1b7df73b,0x12373d1efbc3cb,0x270df75ffcc9ec,0x5123153fc4cf89,0xa378c3314448dc,0x13fa74680397445,0x25f173a28cc8a9d,0x460ac6e257505e9,0x7dc276b5887f82d,0xdbc6776e22f2003,0x17614e50ed0f5a6b,0x26c93cd419d484f9,0x3ec0ecad2efb9ff3,0x6316df328e4fad79,0x98cde115473d8bf6,0xe648894570501e52,0x153667f1804f278f4,0x1e98c1b4bc21af130,0x2b38deced7e0f4fa7,0x3bd7be959f4613068,0x5144b6d2b7f75b16a,0x6c563434fb409bc1e,0x8de1101504b6a8547,0xb6af26fedfb4516a7,0xe775fc6a49219a5c2,0x120ce3ce5e87364dc1,0x1632cd79f7132d8d48,0x1aede373e59361c3a8,0x20403e18f6a2a0782d,0x2629480cf26bdb07b2,0x2ca5e1b50a80eff741,0x33b0a0ef35c5f31242,0x3b4224976a036f7fe2,0x435172d4120d9f972e,0x4bd45987a444a224d6,0x54bfc95a67174d485b,0x5e08254c4762bee4b4,0x67a1827065a24c6ff1,0x717fd543e4ac1e339c,0x7b970bfb2c04bdf7b1,0x85db171e11bcc5fbfa,0x903fe3bf9228fce36a,0x9ab94c4bdc37ee2521,0xa53b05fb11937f3e6f,0xafb8911f69bdf755e4,0xba253198ef40367032]
end Q10K1

namespace Q10K2
scoredMarks money16 [0,0,0,0,0,0,0,0,0x2,0x19,0xb4,0x457,0x17df,0x7738,0x22118,0x8f97b,0x231218,0x7fb3c4,0x1b33384,0x57185e3,0x106f0c29,0x2eec418e,0x7f10273c,0x14721cd1e,0x3228babf2,0x757ec670c,0x1074708ea8,0x23545f15c5,0x48cb774e0d,0x90246a57d8,0x112a5e150ac,0x1f82c5e953d,0x37cab6e8927,0x5f60c13e12f,0x9d96a47f083,0xfbe3d6b4b83,0x185da29043f0,0x248bf6331e2d,0x352b53e820d3,0x4b16814a600f,0x6705301bf606,0x896c2b754f22,0xb25d92b204e9,0xe16e4f0b4678,0x115a617084e4e,0x14d7e60a9a48a,0x186f2a57cb0f7,0x1bfa1a604afcc,0x1f4fc75a80b98,0x2247da38a19b4,0x24be15893e57b,0x269570fe9e1a2,0x27ba6a965ad36,0x28244b76932ee,0x27d549817bc20,0x26d99986a9403,0x2545a9041fbdd,0x2333cc610aa58,0x20c1b598658bd,0x1e0e00c09b0e4,0x1b36135e5c115,0x185475ae55523,0x157fb6a03bd1b,0x12c9d7b913b8e,0x10402fac60806,0xdeba9f630968,0xbd146b28bdfc,0x9f2bf32795d2,0x84f37ebb3ebb,0x6e3ede792db4,0x5acd39c33aa7,0x4a516522301b,0x3c7896f04d92,0x30ef80de22e6,0x2765f47a0fda,0x1f9149f633e9,0x192dc67e23cf,0x13ff3dfb3bae,0xfd1261e5254]
scoredMarks money32 [0,0,0,0,0,0,0,0,0,0x2,0x17,0x94,0x330,0xfed,0x48ce,0x13302,0x4b15a,0x112030,0x3a8a62,0xbc2784,0x23a8fa9,0x6655abc,0x116ad4bd,0x2d1e90d9,0x6f6eb3cd,0x106e76e4e,0x2519fed10,0x504ed030e,0xa6e47ea23,0x14d746dc85,0x28163020f3,0x4a511ea864,0x84f16800b6,0xe5b712171b,0x17fc922c54f,0x26c89f577b1,0x3cbe37c1d71,0x5c3b543871a,0x87e14aabce6,0xc262c9faf31,0x10e3bea7f9a1,0x16d58dd990ae,0x1e0b49901a36,0x267fcfbb8ab9,0x3014c2caf857,0x3a90666c35e2,0x459e7a69bec9,0x50d461a3c281,0x5bb85e32427f,0x65cb25512cea,0x6e92a21919cf,0x75a484804612,0x7aaf3efac203,0x7d80569e4036,0x7e07590eea71,0x7c5550d80805,0x7899119650b6,0x73191a84f636,0x6c2c08eada6c,0x6430a0567c2e,0x5b8651fec00e,0x5286f33bf4d4,0x49820c076e15,0x40b9e020dd0d,0x38621ab895c4,0x309fdb67774f,0x298acd447225,0x232eebe69b0b,0x1d8ea1d29e24,0x18a4fb3c89d2,0x1467ba9ecd7b,0x10c92eef509c,0xdb9bafb6f64,0xb29099e4901,0x906f2f15361,0x7441badaebf,0x5d25a639ff4,0x4a4eeb2a3bc,0x3b095f35c1a]
scoredMarks money64 [0,0,0,0,0,0,0,0,0,0,0x1,0x11,0x68,0x219,0x9c6,0x29d3,0xa608,0x26683,0x8521f,0x1b1e45,0x536256,0xf2a447,0x29e0c54,0x6e048ee,0x11394a7d,0x293837bf,0x5e6bb4f4,0xcf5ef4cb,0x1b554fa8f,0x376e3218e,0x6c3bcf4a8,0xcbbaa482d,0x172164674a,0x2897aa24d2,0x44e320f2ff,0x7126d6a511,0xb40c34343a,0x115c3406957,0x19fc6e34452,0x25c541b88b4,0x3558bd97917,0x4944554f05c,0x61ea87f6f68,0x7f6ba4fa150,0xa1912ae5c53,0xc7bf959eb71,0xf0f20fd2594,0x11bc25444bf7,0x1467d43b8cd8,0x16f429db0b1c,0x1942c5292083,0x1b3787a7ec17,0x1cbb06e9b1c4,0x1dbc7f19eb3a,0x1e330a5deb41,0x1e1dff68c1ec,0x1d847af9f939,0x1c7435ad395f,0x1affdc6d4dc8,0x193d2b69bda8,0x174309ad6aae,0x1527d8aef070,0x13001afc8f97,0x10dd83541956,0xece6d4a4475,0xcddb4403d7a,0xb12d5b28d4a,0x97248c2c369,0x7fdf55ff471,0x6b5b86eb8b9,0x597e693e891,0x4a1c3cf0c04,0x3cfea31e6e7,0x31e9d58c37c,0x28a0ab39940,0x20e78404706,0x1a8642fbe2a,0x15498418269,0x11033966862]
end Q10K2

namespace Q11K1
scoredMarks money16 [0,0,0,0,0,0,0x2,0x31,0x23a,0x1557,0xb3d7,0x54ac4,0x2404a4,0xdf6781,0x4f81730,0x1a23b730,0x7fba6457,0x24689dbf9,0x9ba41f195,0x271f66ec8d,0x94869d1bc7,0x215d8f4231e,0x71d856a2d2b,0x171a3d5bd9fd,0x4788ec1ce851,0xd3a7df47efe7,0x2577cc2e9bd9c,0x65c1daadb190f,0x109640fefbc3aa,0x299a0c1ea26f07,0x6478fd8f50ae54,0xe9f0469866ad1a,0x20dbc8f8dd344d9,0x4759884d3fef11a,0x95d97ab75e93e63,0x130b0783c7e3adde,0x258581769fefac4d,0x47b494baba4ef0d9,0x8505ebed836ac779,0xefc1d796cdf96345,0x1a42ff371550d6aa9,0x2cca0607402d5e439,0x4a655b6a852df4d58,0x7872805ac78bb526c,0xbe38c43c883081665,0x12547ade65ce29d089,0x1b9c84224846c7d8b9,0x28ab44155f64508aae,0x3a9e630b88a611835a,0x52bf6bd96712019e61,0x727dfdfa5d78c26e50,0x9b663c8c68d6a9adc0,0xcf13c74f2beff3afb9,0x10f21f8987019e6a492,0x15d1a80727ce3164970,0x1ba63b1f02d5529b230,0x2282fe9d4064c668b97,0x2a76f5a52d8505a3b73,0x338c54472e1ac6a6d2c,0x3dc81484b7fb11f96b9,0x4929d09d313b65b7187,0x55abdffba8a7d1428e9,0x6343ae9e11c69d1edb9,0x71e242d1c82168cb3a7,0x8174e2d03ff7597301f,0x91e5cb066403c432124,0xa31ce65f310699c3d4e,0xb5007b7f3c43aeb3fec,0xc775c444a03d61ed725,0xda6167f39e587fef08c,0xeda7d41f88b237ea471,0x1012d7467a671a6b459c,0x114d6cd2c4cd704af2db,0x1288880e72da04ede264,0x13c274a329cc14bce65b,0x14f97f53da87c9dcf49f,0x162bf623129ed8d925c5,0x175829717417e2fb2698,0x187c6e3d0e74fdaa10e9]
scoredMarks money32 [0,0,0,0,0,0,0,0x5,0x49,0x2cc,0x1777,0xb033,0x4aca1,0x1cf794,0xa4fd3f,0x365130a,0x10a05f57,0x4c117c03,0x1467536e7,0x5270ee805,0x13aa3f47cf,0x4719a11de9,0xf42bc651f7,0x31e5b77ae35,0x9baa8dac7ca,0x1d046550b08a,0x52e283c37e53,0xe31d5983fcba,0x255e33c536178,0x5ea448c522eec,0xe6e7f10eba9f4,0x21f59aebb688e3,0x4d28ad9401fd06,0xa974695117c18e,0x168143e072cd6f0,0x2e505ce4b981e60,0x5c6409861eb03e6,0xb2d0f3728796210,0x1500e1936e1abfd1,0x265c013a423ed200,0x4422b20fe05aa3f4,0x75cbd6d0aa5ed39c,0xc65e8c99b6c49e12,0x145a1f2d1e3cbc0e5,0x2097383db4029abe1,0x32f2da8113ee2b349,0x4dcfced888cdb5e2a,0x742f89b352683c94b,0xa9bcd9afa801cc5e0,0xf2ccb3ef21922ee79,0x154529be8714bf5d87,0x1d3c72a9b165d6d706,0x27700a8be9e2475019,0x343ff57dff430d41e1,0x440b0a41387aa07c68,0x572adc2dea50de9046,0x6defaff8bec9b616b0,0x889ccfe5ffa222a41e,0xa7658965dc8024c8e4,0xca6b0a5bea00fe3e29,0xf1bb3b250705166318,0x11d5098152f8dbd2027,0x14d12f590783d23c1ba,0x180d907d15443f03bf5,0x1b86a7c167cfd76bd25,0x1f3826c16a16c5899d0,0x231d1f5082d046918b9,0x27302bfd338f2516ccd,0x2b6b94efd9029d14c1b,0x2fc96effdc635942f66,0x3443b38cf18deb1e1c2,0x38d4507d7326c3353f0,0x3d7530af16341cc0de9,0x42203e1649f71dbba4a,0x46cf5f970f095579225,0x4b7c7525c6f917403dd,0x502154d3dfc60c31e5f,0x54b7cb047cca248ce2d,0x59399f3000be8a3a663]
scoredMarks money64 [0,0,0,0,0,0,0,0,0x8,0x59,0x302,0x16fd,0x9e93,0x3e531,0x16821c,0x78427e,0x25557e5,0xad3754c,0x2f1d120d,0xc107a6df,0x2eb0798cf,0xab2db74a7,0x254259bf60,0x7b8d67b579,0x186f44b2b33,0x49ecf9fcc3f,0xd63afeb94bf,0x253a225c0a0a,0x637473da19d5,0xffa9cc08c089,0x27935223d6caf,0x5e8cb5dcf7610,0xda23d088b97b3,0x1e686a14aebff7,0x41a065d052bf12,0x892ec40fa02dd6,0x115fd2fe5a74672,0x2228ca1e9a9045f,0x41368599d32003a,0x78fb353d2afc6b8,0xda44577d6d85709,0x17f3b4601aa3175d,0x28f5058893d9fd3f,0x44417aa894261f73,0x6eefd842a2d171ba,0xaff8c3aa37e6292e,0x1109ca67f880d1908,0x19cc066ffd25aa6e9,0x26333df19ee9c4da5,0x375d4068e681dbcd2,0x4e97bd788d46a94c0,0x6d5ba5cc4d170f5cf,0x95449ecdf155825e4,0xc804baf6ee5a12bd3,0x107552107897ffa83b,0x154e4b7056afff26cd,0x1b2462eea0d74b554e,0x220deec99388ccfa5d,0x2a1d8229bb2a3a5dea,0x336133b133459eebba,0x3de223af039f01acfc,0x49a4459eec9c36f9e3,0x56a669d86b3d2e68fb,0x64e27eeaa9a2075f03,0x744dfe9b499ba20341,0x84da78d94df3b29e9a,0x96762edebd9d351421,0xa90cb1b47a25d82925,0xbc8778e126877e738a,0xd0ce67fbfcda487296,0xe5c83c1feda0d83837,0xfb5adcf0c21ef090ab,0x1116b9023e088818de8,0x127df122cf939c2651f,0x13e999a60bbd5a210af,0x1557ed3e27599c6f86e,0x16c71d63d170e81790b,0x183552808990d532693,0x19a0ad35822a1f2ff26]
end Q11K1

namespace Q11K2
scoredMarks money16 [0,0,0,0,0,0,0,0x2,0x1a,0xcd,0x557,0x1f6d,0xa6b0,0x32432,0xde4b1,0x38b0d1,0xd69d88,0x2f57d72,0x9c76a2f,0x1e60989e,0x58ffdbc2,0xf6ad9164,0x2889655ea,0x655b602b7,0xf18b26892,0x225bca036a,0x4ad1bfbd1e,0x9c26c9620e,0x138d3fffe20,0x25a70c0a2d2,0x45cba0ce2f9,0x7cafcbede0a,0xd6eb4c4954f,0x165d199adfbf,0x24002796a8db,0x3816d079e4e9,0x54a7c41d8282,0x7be316438bc4,0xaff121b20e87,0xf2b0556aacfc,0x145679f65a35d,0x1a87715cb4458,0x21b134f8672e2,0x29b189cd7a26f,0x325016c9ac1b4,0x3b406a94e5caa,0x4426a6c692e75,0x4c9e64eaf0b7a,0x54430586462cb,0x5ab85808781e3,0x5fb27a4489ac7,0x62fbf1047dde9,0x647948b97a29c,0x6429f36eea3bf,0x622682b536e57,0x5e9cb578983a4,0x59ca0cd85927e,0x53f5b24c0ae3c,0x4d6a6ed8b07d1,0x46714edbdadb1,0x3f4d5b233548b,0x383899de5eddd,0x31625993b360a,0x2aeea36bb7dbd,0x24f69b32263e6,0x1f8989bef5c00,0x1aae4f900ca40,0x166505ce20621,0x12a8a0591c9b2,0xf7070edd0ad4,0xcb177f7e05a5,0xa5f7a0322d69,0x86dd88a00ae0,0x6d032212e9e2,0x57ad11742c5a,0x462f10331601,0x37ee3ec8733d,0x2c61f208b0d8,0x23136bf4ce43]
scoredMarks money32 [0,0,0,0,0,0,0,0,0x2,0x19,0xb0,0x412,0x1591,0x67f9,0x1cbf6,0x75729,0x1bd997,0x629923,0x1471c95,0x3fcca82,0xbbe65b4,0x20bd9c00,0x56a37c0c,0xda23e297,0x20bbdf3fd,0x4b182382b,0xa4e814860,0x15b3adeb7f,0x2be1f3ca4d,0x55556c17bd,0x9fca745c3c,0x1207b4e1ec4,0x1f6b55d95ca,0x34e78a5593f,0x562a01c89cb,0x87de1199960,0xcf9d3635bab,0x133b3c7eb713,0x1bab15fdbbb6,0x26ac3caeb15c,0x348e5b64298c,0x457f5ccb28b6,0x597d5423db0e,0x704b2fb88cdb,0x896a840953bd,0xa41c41d5305d,0xbf693d3b693b,0xda323796a87f,0xf345dc24852b,0x1097a13e219e1,0x11bc5786fba63,0x12955a1421f7c,0x1319f8aac4b0f,0x134684cb901ef,0x131c58b28039b,0x12a163a758cbf,0x11df550300870,0x10e28918c6173,0xfb8de450e8ec,0xe70954e03484,0xd1758a6424a4,0xbb97c20db392,0xa617c5d0dd39,0x917bc4a2103c,0x7e278a2be88c,0x6c5e578eb475,0x5c468a90c818,0x4dee4bc1a5a1,0x41509b4f720c,0x365a3d0c3999,0x2cee2de96dd6,0x24e972627045,0x1e262affcb63,0x187df184a4e8,0x13cb8f18b346,0xfec2338477d,0xcbfd5f889da,0xa2a2fbdaf4a,0x8122e18b9cd]
scoredMarks money64 [0,0,0,0,0,0,0,0,0,0x1,0x14,0x86,0x2d8,0xdf3,0x3ea0,0x1038e,0x3e6bb,0xe01a5,0x2f1e68,0x9517b9,0x1bd3a6d,0x4ea99c9,0xd312f93,0x21aedae1,0x52044f2c,0xbed6f8db,0x1a91e1517,0x38c255362,0x7474a0d0d,0xe5d115103,0x1b4c9dc0a4,0x3207eff6e7,0x5883f82270,0x9756fc7365,0xfa4eb6cb98,0x190db80a469,0x26e23edbd26,0x3a890462a21,0x558a36881c6,0x79709802efc,0xa79e4c52980,0xe1189971229,0x126506595c0f,0x176ef677cf35,0x1d1b307ed72e,0x2345d55ed3de,0x29bc2039350e,0x303f16d27f0e,0x3687edee9d78,0x3c4da9ccd32b,0x414b49ad543c,0x4545b24e21d1,0x4810946f5471,0x4991b758e4cd,0x49c2525b956c,0x48ae6d09011a,0x4672852d4174,0x4337eef2bc84,0x3f307fc6b833,0x3a92166d3f81,0x35927e65dfcc,0x306409f3ab4e,0x2b33158c745c,0x262480f7dfaa,0x21550b86d77e,0x1cd96c462502,0x18bef5186192,0x150c8e9cd7b2,0x11c3e01d8e9d,0xee27fac2eb6,0xc6310b86dab,0xa3e410789b5,0x86b9c049b69,0x6e2327a7c52,0x59918ee7b4a,0x487c14cfab8,0x3a635c6efc6,0x2ed3b022e38,0x2565f69fad9]
end Q11K2

namespace Q12K1
scoredMarks money16 [0,0,0,0,0,0,0x1d,0x175,0xf85,0x8eb9,0x48873,0x20ff48,0xd93ea8,0x518a464,0x1c1e67bd,0x8f6de1c1,0x2a80205ed,0xbc2bba6b3,0x30d4339c3f,0xbed0390852,0x2c0220c7cc5,0x99ce5b53a3d,0x1fe74095dc59,0x64c954910880,0x12fbc4480a43f,0x36aef21a7f525,0x96d6430fc8ab4,0x18f1322ed0db6f,0x3f648fc53866c4,0x9aff08b153782d,0x16d0c5c8db9a953,0x33d34f5bddfcff4,0x71ab390235da86c,0xf0fd965542f5f02,0x1ee6384536e1d0c5,0x3d65f1f79fbde8ab,0x7647c8effcf7f70a,0xdd1d22623ad53a8d,0x191775307c515a99a,0x2c49344a1cd58fdfa,0x4c0ba598b05de61c5,0x7f26103faf4634b51,0xcf2cd313f332a68eb,0x1493bd6863109843b9,0x1feb2e169491d5f05b,0x305e037efe6a246ab9,0x47a81e9bb3c085f2fc,0x67e04ce451bb458a1a,0x9376a52d8088997bc8,0xcd2c44ac5fcfa183fe,0x11803f8a76c7edbe7b0,0x1772c21148e182be075,0x1ede2e2143e98588009,0x27f566d565c4f0ece51,0x32e83ab1c8d1ecd6e6b,0x3fe15c02638f517660f,0x4f048d36e66d28ad72f,0x606d214041f9811d85b,0x742ce684388cc7e072b,0x8a4b87efc78bfb81358,0xa2c664bc0f62c526adb,0xbd90d5f8f2b17bf82d2,0xda94d1b78140b8282ad,0xf9b3d6f98a848f4e115,0x11ac80b24b8c7ff0584b,0x13da57130eaf4a1f078b,0x1621b23bf2ec2c060bfd,0x187f47d88ba740565659,0x1aefa1f2b3d7380ee383,0x1d6f2c65c163713ef5cc,0x1ffa3f0ecff769c4452a,0x228d24d5305d3fd68527,0x252420197c76c9d56aad,0x27bb6d775ec6bb63d8d4,0x2a4f45f8a71cc200d796,0x2cdbe1d1afe355a170a9,0x2f5d7c7e686d9e4014a5,0x31d05aab1f209e411eee,0x3430d1d7ab6941b3c02f]
scoredMarks money32 [0,0,0,0,0,0,0x2,0x2e,0x1fa,0x121e,0x92c3,0x42987,0x1b5e72,0xa45ce9,0x38be970,0x12211ca0,0x5637a87b,0x17f395678,0x63e8e4d1a,0x18887d9be8,0x5b13faa96b,0x1406ce08f9f,0x42f1778f97f,0xd51e0618a2f,0x2878d0d6a129,0x7599314359ee,0x1475aa99044e9,0x36a69d8421543,0x8c4b0de06d7c9,0x15a992b1533075,0x3392686ba9ac70,0x7675596e2b56c6,0x106d2450b0d0ee0,0x233da182b319c41,0x492e77f86878cac,0x933dd28f6178ec7,0x11f4c65d08e458a9,0x2201f3265f64e00a,0x3e921982edace4db,0x6feedd2dc2769c11,0xc2d85aa626aa6d7b,0x14a4cc4cde594ed2f,0x221b2ee5cd033d83a,0x36f578a2b0287dd63,0x56719eb4e91e0f3d6,0x84d104c943440d08f,0xc77d89c4f6a4a753e,0x12523dbd6af2daad0b,0x1a5bd667007fd276f5,0x25284d7aec66b1b29a,0x335d1ce1ade0c9e728,0x45ada9eb25e23e6a99,0x5cd5e021c19d1a2c7c,0x799396639465004c11,0x9c9f3206ddaac18381,0xc6a415baed0eb40661,0xf839712c8336cd0de9,0x131dbfa423bde7f4c7c,0x173e8fbe00d4cf58083,0x1be9afe5a63c1991140,0x21208225c33d414de73,0x26e221ee115164d7449,0x2d2b7b2fbd76e6fcd20,0x33f7746aeada359416c,0x3b3f26ab67decef8d9d,0x42fa1e3b5e7dce0deb0,0x4b1e9ef1626e0bf6797,0x53a1e756f0ee62ef0a1,0x5c786e6eab5969c7dc3,0x659618ab4742f45e7ee,0x6eee61c3bbadd47efc5,0x78747a82d061d2ef1c4,0x821b5b5da9da0ff77b2,0x8bd5ce48b85c31891a0,0x959673968a2e13e4b9c,0x9f4fc65251d662bdecd,0xa8f42448b3ad7725a67,0xb275dccc1a8fddc2e40,0xbbc747761c1120ebd70]
scoredMarks money64 [0,0,0,0,0,0,0,0x5,0x3d,0x251,0x1320,0x8d00,0x3acf7,0x166550,0x7d7d76,0x28a9efc,0xc41d975,0x373f1dc9,0xe9ace37e,0x3a2e53edf,0xdb02a81cc,0x30d4aef46d,0xa58542fc72,0x21662566ff0,0x66ec9c57fb0,0x12f58e6682ea,0x3589bfe5847e,0x9117915f6fd1,0x179f0c0691b86,0x3b39294108383,0x8f1b147adfaae,0x14dacef35b6648,0x2ef99691b1906c,0x6653653ee31f04,0xd7c5a8553d5b01,0x1b8de441909eaf0,0x3699bb046209f75,0x690526582f4129a,0xc43bf61c8026a87,0x1647de12359ca937,0x276220ea18614fd9,0x43c8d873764e2e06,0x71af9249e393c7ac,0xb9eed47fa6887783,0x128c0dc1e02d954b1,0x1ce8750c028b57206,0x2c087f9f9144e7250,0x419898a81d1c80fd3,0x5fa36d104c552d727,0x8892f3992b18176b2,0xbf2b03e2ed23c39de,0x1067cc2c5413d47c03,0x161d2e996d1441ed4b,0x1d497c47c2f374a62c,0x262368dbf3303ec44e,0x30dfa6554c92147926,0x3daed7018da519f1cf,0x4cbba9d10b533111b5,0x5e2942da6002e8f8b3,0x721207e3bd38c8a992,0x8886dcf13ff4528b16,0xa18ed145788e312cfe,0xbd2733acd37272afc5,0xdb43fe4b089220c2e2,0xfbd0868d35ee8b69d9,0x11eb05cc792d4c28326,0x143c0477ce6600e3ee4,0x16ad74789e95201b1bd,0x193c79408f596163472,0x1be5f7ed6705d5ac20b,0x1ea6a35a4f92281ee49,0x217b05808c491fefc91,0x245f860ea87114dcbb1,0x27506e8dffebbb47dd9,0x2a49ecdbbb179314b0d,0x2d4815096f897037041,0x3046e3d226445263384,0x334242a5df7f9a11269,0x36360de59daa7502e06]
end Q12K1

namespace Q12K2
scoredMarks money16 [0,0,0,0,0,0,0,0x16,0xc0,0x578,0x22cb,0xc59d,0x3f549,0x127c30,0x4f34a0,0x1395a76,0x47ee7c2,0xf674b5f,0x31712774,0x953bc8e4,0x1a9005924,0x479738dbb,0xb719161d7,0x1bd7791b05,0x40947ceb8b,0x8f1a826e32,0x12f7f606fa0,0x26917502068,0x4b4c9e9e19b,0x8d5de59d99b,0xff8d99aed94,0x1bd629c90a25,0x2ed3d3a7c059,0x4c1e8d5592da,0x77b0568d1362,0xb639a389bd64,0x10ce3870570fb,0x180e5953ecf9e,0x216f1790eff28,0x2d27f7d184320,0x3b510d550d2e5,0x4bd83e79fdf42,0x5e799d95258c6,0x72bc9a87102dd,0x87f73ca8098c9,0x9d57afa86d97c,0xb1f363f90e977,0xc4da0b90c3624,0xd52a0be814a26,0xe223bb652df5c,0xeb38f77264180,0xf01741c3ed556,0xf0ab794990b90,0xed1f3ccf8da9a,0xe5d0e2683964e,0xdb478b4917849,0xce2525ec06adf,0xbf18291b15ec4,0xaece8a60612d1,0x9deb021803a28,0x8cfd31b339b7a,0x7c7ccc2e5ba3e,0x6cc7848c44b6c,0x5e214961455ae,0x50b636fce47a9,0x449da68750701,0x39ddcfdfe5983,0x306f8e45e1d4b,0x2841f5f77bccf,0x213d85f4de3b2,0x1b46d9e189a08,0x1640d33918009,0x120e3e959a866,0xe9302427d1ce,0xbb4e7c65dfb7,0x95c1380b59c7,0x7733ce387867,0x5e7b7fee5e4d,0x4a95e9d576af]
scoredMarks money32 [0,0,0,0,0,0,0,0x1,0x16,0xaf,0x461,0x18da,0x7f49,0x25264,0x9f57e,0x277b09,0x9170c0,0x1f43a6e,0x64d091d,0x131ea324,0x36c6c603,0x949acaea,0x17ec94f3e,0x3aa75abd4,0x892a2f9c4,0x13294cd493,0x2902489848,0x542e1a67c3,0xa5fe3b8489,0x13ae0890b6f,0x23f5beeb339,0x3f5f6126d52,0x6bd6818628d,0xb1611533160,0x11a520edc2a8,0x1b339ecd354c,0x28a779cc8e8b,0x3af5329634f6,0x5309afb64db0,0x71ad31734f1e,0x976204472931,0xc4431fc073f1,0xf7e7ed923ea6,0x13152a52c5b0c,0x16eedc6b02e79,0x1ae9b54e1870f,0x1edd5c412e2a1,0x229dfacc6bc14,0x25ffcc44bd9a2,0x28dacf61cafd2,0x2b0e20f0b89b8,0x2c829510d0d7a,0x2d2c44436efdb,0x2d0aebf4c695d,0x2c292e59964eb,0x2a9ae361702e4,0x287ac61d549c2,0x25e7d4a060a2f,0x2302b4a35d8ce,0x1feb6044ac687,0x1cbf48bcd8506,0x1998059fced94,0x168a92479fa4e,0x13a70af01bf22,0x10f8d0f4749f2,0xe86f9547ae93,0xc54e9101d123,0xa63068596b20,0x8af6c4f32a0d,0x7368fdf4e1ed,0x5f3d36c1b77c,0x4e1ff2228086,0x3fba0df6aa6c,0x33b53f2ba736,0x29bf3ae14b5b,0x218bc39b21d7,0x1ad5d3645a19,0x156018a16674,0x10f4f51afbbb]
scoredMarks money64 [0,0,0,0,0,0,0,0,0x1,0x15,0x8f,0x346,0x110d,0x50d6,0x15fc0,0x58657,0x14a3bb,0x47fb90,0xeb5a5a,0x2d418e4,0x837540f,0x16999cba,0x3b0708ea,0x92be7a19,0x15c0205d2,0x314e3463c,0x6b0882066,0xdee17835f,0x1bde4d1bec,0x35a42240fe,0x6378249366,0xb1eb1af5b1,0x133526d436d,0x20130126454,0x33d4be6f482,0x5121b928242,0x7b2094a8aaf,0xb55322f921b,0x103559d54a13,0x1688136b90e7,0x1e777b90c8f5,0x281a40f568f6,0x336c0fc3680b,0x4047a44a4e79,0x4e63c14de258,0x5d53fce797ea,0x6c8dd2a1a16d,0x7b71c00d4421,0x895783744bf0,0x959c06a697a0,0x9faf30c20017,0xa71fda095cd2,0xaba46b844736,0xad1f3f2dd9ef,0xab9e7ef0aff6,0xa757e686c6e4,0xa0a150ad0e9e,0x97e74783e943,0x8da2e44af462,0x82502a42f684,0x7665c2a1f4e8,0x6a4ea74e9490,0x5e65f1c5e148,0x52f4b8ffe5f3,0x4831b43c6b03,0x3e423b5906f2,0x353c351f8097,0x2d288ba5624f,0x2605d045d545,0x1fcace64966e,0x1a68e1c28351,0x15cdf806f8ea,0x11e633f44715,0xe9d33504540,0xbdeff4d225f,0x998b2f19b4b,0x7b8e471d72a,0x62fde54acce,0x4efb438c15a]
end Q12K2

namespace Q13K1
scoredMarks money16 [0,0,0,0,0,0xc,0xc5,0x949,0x5eb0,0x3491f,0x19d6bf,0xb61ce1,0x489ed70,0x1a6fa7fb,0x8d926fbe,0x2bd5b5fa8,0xc9f6cf119,0x3657398e39,0xdb7b171097,0x342bd5171c0,0xbb72cf6385e,0x27e1cd4314c5,0x80f9302dfe5a,0x18d28cca599b0,0x48f1c2c64eb1f,0xccf6fe0df801f,0x227b026a16c0a2,0x590d04b253067a,0xdd03b98855c14b,0x20fe350ec406cd5,0x4bf0158b9d0411f,0xa8a2d5c6083165f,0x169bfa0dca28e9ea,0x2ee6cc1d0d155669,0x5e2faf5b02d5ee85,0xb7488cc6c632487e,0x159f2cdf8a75bc963,0x279f34ad3c014f364,0x468dfb66614606d19,0x7a3128e645d49c73a,0xcdff3c71f7bab8b7f,0x15255d25eac514a937,0x21dd54250997a6bdaa,0x34ecad42f862caa508,0x50c88593949565b4d5,0x7887f7a6bb18ec3b0e,0xafef2ba0f4c9ee31ef,0xfb70fdc6323cae21bc,0x1602502d4ae7158aff8,0x1e3b0a9d3f6ad6cb371,0x28c2383c68103d5faa3,0x35fc823bf9025ae4bc1,0x464ec5b7032700c02c2,0x5a1a49973a5b899f6d8,0x71b8eb630f0c58077e1,0x8d798786c6d3464013f,0xad9cd94b4284dbecd96,0xd253002ab579d43248a,0xfbb9c667dbb00f8b4b8,0x129dbb2ae79106bfde5c,0x15cafde7aee37ce6a630,0x1941a7e7ae546f86052d,0x1cfee015fb005d1314ed,0x20feca436de44617967a,0x253ca5878df12c0cb8b2,0x29b2ed6ec075fb412fdd,0x2e5b7bb148bfcdfb043c,0x332fa859b2eecf1130fa,0x3828669934aad51269d4,0x3d3e5d152abb8b68e064,0x4269f9358b367bc42d8c,0x47a37dd2a3f16088443d,0x4ce30e6a606306aa933a,0x5220b8951810c5b1ad59,0x57547da134529879bb65,0x5c765dfb06ac52cefe46,0x617e6760884b39ba2f02,0x6664c6027b62cab26f9a,0x6b21d7daa7ed759ac0b8]
scoredMarks money32 [0,0,0,0,0,0,0x17,0x127,0xbbc,0x67c9,0x32da0,0x165cb5,0x8ea014,0x33f6d63,0x116d1fc8,0x569552bc,0x1907268e6,0x6c3e8f7c6,0x1b78d0c407,0x691e054602,0x17c37598462,0x517ca1c3094,0x10996dfb2c16,0x338b5317c787,0x98d06a74df2f,0x1b1662514f831,0x499f5448ff70e,0xc014aba96b956,0x1e1c803fa67f94,0x48b607878ac447,0xa941a96ffff71a,0x17c4665e26980d8,0x339941465a9ca46,0x6c5cd0f59fe9f89,0xdc5e211cc658b5c,0x1b2616155e13618f,0x33eb7bd0c69a4adf,0x606ba3e52f0916de,0xae08db68bfc8b2e2,0x1318fe9adf4af428f,0x20a4c89245ab62462,0x365da111890f81360,0x5849d247e422da939,0x8beb2b4a526f8ccaf,0xd88fb7b05da710304,0x1479c6ceb8229ef082,0x1e4c83bb9b03c8a24f,0x2be3d34ad4fd95b75c,0x3e49616b0ca06a1aa1,0x56ab0dff01ab715d4f,0x76552bab32c3db9e3e,0x9ea9e7241b357484f3,0xd1163cac83ef151af5,0x10f052c84c54c20aa9c,0x159d215464450668dd2,0x1b2bb333fb1908ef245,0x21ad53a7fd10e64a5b1,0x29300d99fe3f079b088,0x31be2b67c67fb676088,0x3b5de2ffec6ba64e4e3,0x46112ecfa8919968510,0x51d5d090dbb85732922,0x5ea5789d2a30bfb6a38,0x6c760b0055ddc9263b1,0x7b39fada11bec3e34d2,0x8ae0b46797f580a6740,0x9b570e0f8c3db628248,0xac87b8ff063d3c5b981,0xbe5baa74da9c22dbbf0,0xd0ba77ffaa4fad73e86,0xe38aa2e2928e2752123,0xf6b1d18261a461cf521,0x10a14f8d3fe7edc58e0e,0x11d987aaa9027bfe2bff,0x131203fc368556b34c80,0x1448fd4f05ddc9e794d4,0x157ca918937e5c94200e,0x16ab3ca961cd841937f9,0x17d2f12a029d55bcf0cf]
scoredMarks money64 [0,0,0,0,0,0,0x1,0x23,0x17f,0xd80,0x6b79,0x2ff84,0x1366fa,0x72bd46,0x270723f,0xc4a85bf,0x39a530ce,0xfccc6358,0x410d9bcde,0xfc61393c5,0x39d94a5089,0xc9225a9cbe,0x298ba95ea4f,0x82d23bfc4c5,0x189558fd06bf,0x46b6e69ac820,0xc2f500566cd3,0x20400b1de36ec,0x52122d6ba9475,0xc918c93b2e7a4,0x1db0f2b4d96e88,0x43b4c92840ffdc,0x9534867f75a23b,0x13e191f67ec2cb8,0x290c031defbc68b,0x5226052108af2d2,0x9f834f4c031ce69,0x12cc7bb7942a4e4b,0x227386d3bd1eba53,0x3d699e743d9b1167,0x6a91842480dddb2a,0xb4288ce29c6aa119,0x128effafd9f7b601c,0x1dd8370b55022ca4a,0x2edca77829a0078ec,0x47e68556a9344a384,0x6be039076da42ec1a,0x9e637c9a269f52289,0xe3c033721d0765545,0x140f8694bbd4b8bd24,0x1bbafb54b1fca7b5bf,0x25a0d7269d7beaaf85,0x32292af7c9ce235165,0x41be62b05306693880,0x54c99e1748b189cbdc,0x6baee7057fd5d50662,0x86c98b660307899015,0xa668da6b6078a0b4ff,0xcacd75bf45a73f9146,0xf427548b94d250cc91,0x1229482cf55929b1721,0x1562096b8f80a4ff169,0x18ec4c9b047a748f99f,0x1cc689bb9337a66c36c,0x20ee2e4eecdbc34ee21,0x255fb385398c2d9294c,0x2a16b7b7d61997d2d7a,0x2f0e196dee830608457,0x3440122dd07bb9ac028,0x39a64f79ec542136be4,0x3f3a08a1596f946af61,0x44f41090749fc091624,0x4acce38a259e25d75d2,0x50bcb1884612b237b2e,0x56bb66c0bbf12275118,0x5cc0b43f05501116794,0x62c41a7ee84b157539f,0x68bcf7730da31046d08,0x6ea2987e2c88437e657]
end Q13K1

namespace Q13K2
scoredMarks money16 [0,0,0,0,0,0,0xd,0x95,0x4ac,0x208a,0xc7f4,0x44b0d,0x155409,0x6096a2,0x191a2fb,0x6071302,0x15834a2c,0x47aa4ed1,0xdfc4d4a3,0x291564c64,0x71eb6ff29,0x12b110de02,0x2e952a9b9b,0x6e79bd6c27,0xf9e1ab9bb7,0x21c23733aac,0x45dd863a88f,0x8aab7153558,0x10860c5fd3e1,0x1e4de3c51b82,0x3589204068a9,0x5b37576afd0c,0x9612dfffe00a,0xeeaf9c217ec6,0x16f5da0d633f1,0x223b833fb97c7,0x317d16ecc4f85,0x456f9978895ad,0x5ea357ebd4d64,0x7d68d4e5ce06a,0xa1b7027ad352c,0xcb17330f030f0,0xf89b008d3452e,0x128df5650c54be,0x15a1deda7650f0,0x18a4c3c2caaa88,0x1b74487277c5a4,0x1def4056ceb806,0x1ff881467cd9c2,0x21794b23a3cd3e,0x2262f9d1b2b750,0x22afd5e439e23c,0x2262fba4911ba1,0x2187711728d14d,0x202e9cd176b7ce,0x1e6e5d6771ceff,0x1c5f0367f258c6,0x1a1968115ed337,0x17b54c643c2642,0x15481ac7639058,0x12e41478da3322,0x1097e5fb3038dd,0xe6e93de1e53c6,0xc6fabe500dabf,0xa9fa518d9d84b,0x9005ac78602d7,0x79191b19ec736,0x6517ab2f299f1,0x53d2a420e275f,0x450ffbbaaab46,0x388fa50017f75,0x2e0fb832b170d,0x254f896b9707b,0x1e11d011c914a,0x181e072f6dadf,0x13412f4fcfa1e,0xf4e17e9bc899,0xc1d51c90a9fe,0x98ce6768f794]
scoredMarks money32 [0,0,0,0,0,0,0x1,0x10,0x92,0x3ff,0x1883,0x868d,0x29c25,0xbd40b,0x314658,0xbdd8d2,0x2a81974,0x8e3ed8d,0x1be82d3a,0x5278bb2a,0xe634c51f,0x260bb66a8,0x5f8ea98df,0xe4838bba9,0x2096f8502a,0x4719c4f601,0x9494cd08f5,0x129e82f04b1,0x23dfaaec53c,0x42839bd62ba,0x76d65846b8e,0xccd96a89c05,0x15516832c3e3,0x22531dd9bc4b,0x357fc6cf6aef,0x50cc1b778165,0x765981bf66f3,0xa84975d6b248,0xe8807f3cd778,0x1385d7ac4e8e9,0x1986da6a565aa,0x20828a29a7e58,0x285c09f8800d2,0x30e11b43e3cff,0x39cb7a2a70e65,0x42c4bc9d2d6bf,0x4b6c691600d12,0x535f995efbb00,0x5a4138861ab9a,0x5fc1cf35a2263,0x63a5e48c739a9,0x65ca363434c31,0x662563297c3a4,0x64c706ed7ff70,0x61d49bf019024,0x5d84bd3497596,0x5819807c3a08a,0x51daa2f8d25c4,0x4b10284a5c869,0x43fddfd132201,0x3ce011d1c1989,0x35e965f306985,0x2f41edef6bb71,0x29072537a541f,0x234ca9189e612,0x1e1d6acdf1aa6,0x197d22b91f0df,0x1569d66a03291,0x11dd4f581cb8c,0xece6bfaacf42,0xc323f0b94002,0x9fcf89c7a1b0,0x8229a34e4411,0x6977ab8032a1,0x550a0bb1e30d,0x443faae70602,0x3687c22a0238,0x2b626da589d9,0x2260574ccba7]
scoredMarks money64 [0,0,0,0,0,0,0,0x1,0x11,0x83,0x33a,0x11ff,0x5ab9,0x1a124,0x6e29e,0x1ae72d,0x61ba9a,0x14b9be2,0x41f6365,0xc5a27ca,0x22f4ee70,0x5db7c961,0xeea8bd4d,0x242b192fa,0x53b078fc1,0xb929b9028,0x18871e46db,0x31e22b5de5,0x617ff18b79,0xb769157fc9,0x14c813aa040,0x245a7707077,0x3d6f1fb3851,0x646713f8ad2,0x9edaa6909c1,0xf38d41964e3,0x16a2e3169269,0x20adb475388d,0x2dd625ac02e7,0x3e84a83c15fb,0x52fbb99c3077,0x6b4673a8abc3,0x8729f13348fa,0xa61c568ba38c,0xc743d48d1486,0xe97efab36c47,0x10b7648f5b308,0x12bb56f49f2e8,0x148c955c5b17f,0x1615f2d27a81e,0x1746092a108ba,0x181094c5a262b,0x186f4315c6999,0x1861e34552a43,0x17edffc0e67f4,0x171dfb17be735,0x15ffd7fdbe86a,0x14a3d9941b2b3,0x131b26eaf7776,0x117694a71ae91,0xfc5ac565773c,0xe15fcd165c14,0xc72b42b93e27,0xae47b760cacf,0x971878b6973c,0x81dd007b3467,0x6eb5de5c32fc,0x5daa52882abc,0x4eadfb44bde5,0x41a6267f4802,0x366e82f85eb6,0x2cdd0f8f5de6,0x24c5412b1fe7,0x1dfa694b48c1,0x185171d67adb,0x13a207e79c4a,0xfc750c03e0f,0xca042eca797,0xa0fbb0d9ef3]
end Q13K2

namespace Q14K1
scoredMarks money16 [0,0,0,0,0x3,0x53,0x48b,0x3457,0x203bf,0x115412,0x841498,0x38706ec,0x15d967c2,0x7ba32291,0x283afdaf0,0xc1e13aa79,0x36577906d5,0xe3d3215205,0x380919e80ca,0xcfbece73e7b,0x2d7ec81a88e4,0x9719cd8cdaf7,0x1dcecae258479,0x599fbeb02835d,0x10141e27530ee8,0x2c25824380e5fc,0x74278c90b9935a,0x1255a52d9692ec3,0x2c83e7e2a38d1af,0x680d83a60153db8,0xea78024d01edaf2,0x1fdf8e0ecaa27cc1,0x42fe3a8c1dfe92e6,0x8839d238aba43466,0x10c45aebb7c100732,0x2002cb63121a4aae9,0x3b4e02e9564bcbac7,0x6ab7caef2dcce4d16,0xbab28e8875e7f4a15,0x13dd18288f254572df,0x20ee98903345e35538,0x35382a8e2640e1e71e,0x53e77ce1f9030ac9dd,0x8128f2fa62fa79c7fe,0xc24c48fed5f4f5e990,0x11ddf38aca4412051fc,0x19bb8ef741b5a94e3ff,0x244f1d7c910def25714,0x323c4b215a091487d35,0x44358188e800ba00a41,0x5af720156e7751b96e0,0x7741940489aac7fe0b7,0x99d2b067c4d1e8b37c4,0xc35eb96ed0cb9420715,0xf4899b2394accf365d2,0x12de0b9c8c30a882795f,0x16fd5b48ff8399ecb7c3,0x1baba572b182d581e291,0x20ebdd91ade74e445fcb,0x26beb6eeb6b862948cca,0x2d22a1c640e7b788c1fb,0x3413da7924564dfc2452,0x3b8c882721d27c1933d7,0x4384e79f9f6fb21283af,0x4bf37f40553725ec7876,0x54cd581adbfb91cc6324,0x5e0638a23097d25c8b48,0x6790dd50b836b0e53f69,0x715f2c4e150144c0d5cb,0x7b6262264220ec168baa,0x858b370a5c8e33a73e8c,0x8fc9fd9a94674dfb4e19,0x9a0ebd894c94aadde733,0xa4494d299742a809adad,0xae696cf4206bc7ef0a11,0xb85ee7375285befeff2c,0xc219b4b93a1850a23513,0xcb8a2572cab4aeb2632e,0xd4a10b35b28b66deceaa]
scoredMarks money32 [0,0,0,0,0,0x9,0x8b,0x658,0x3e44,0x21598,0xfda1d,0x6c4aa5,0x29f155a,0xedba300,0x4d8fdf44,0x177264080,0x699f7a6f6,0x1bd2ae0d1e,0x6e275e3a8b,0x19b1f65d4c3,0x5ab1beaa9f8,0x12f9a4763793,0x3c660f1484ec,0xb73b4afee0d7,0x212eb72561862,0x5c02b1f4b2d0e,0xf497796074525,0x2705c689c1dd6e,0x5fcc8217391dac,0xe280190be65834,0x2046eb434cedee0,0x470eb3fb77e2fe1,0x9737867ebb49272,0x1376a8fbd628cc23,0x26d46307dabc4e12,0x4b1ddbd369996f0c,0x8d0afb2e0da27192,0x10147752a5b64f4c0,0x1c854817e136a98dc,0x313accf04149ad9c0,0x52c4192b964940e93,0x87a412e05910a065b,0xd8de265672662b5ea,0x1528aeccabea8ef608,0x2046846b739faa11fd,0x30254dbed0a45f4b14,0x464a4de27eda784822,0x6483e14c420aac0fdf,0x8ce6c1e33065cff0d0,0xc1c6377a5426976882,0x105a71acf7b1bf8e668,0x15b2e1fb4e19290335d,0x1c50a64328969afbd6f,0x245ddaee178b0038f5a,0x2e024041a43b4b5ed93,0x3961c3eb10bc1113c5b,0x469b328416fa405b842,0x55c723369a8e74a4618,0x66f728b8735665478da,0x7a354beb6b7a0b43193,0x8f83ce910001058ba71,0xa6dd304703333cbd9ff,0xc0346d6bb84819fcd6a,0xdb756e270f7b945f36b,0xf8859b100df928401bd,0x117448c3e502eca671c2,0x1378cc6efe2f6c3d4cf7,0x159347d8e72d4b9bd40a,0x17c0e46609d665815108,0x19fe9bf2a9c92f67d1c1,0x1c49417aed2216050150,0x1e9d882142dc4b838f07,0x20f808dcbd6fa5c7db8d,0x23554764f6f51d169c66,0x25b1b71aabf88af7fe3f,0x2809c0a588ba361e8e73,0x2a59c8c7c6a0e8f52d79,0x2c9e388cfffcf97ac4a9,0x2ed3869459d4e6e8eeb0]
scoredMarks money64 [0,0,0,0,0,0,0x10,0xce,0x813,0x4653,0x21ef0,0xeb3b2,0x5c6e80,0x21369c1,0xafd81e1,0x35e7f564,0xf63bab60,0x41c3f0379,0x107fc77dc5,0x3e6ed29a59,0xdf6bd6e7eb,0x2f64dcd153f,0x98f5bdadbdb,0x1d6886493a2e,0x56694b632446,0xf3008520f73d,0x28f30c0758648,0x6a0871e2c16d9,0x108140f284605b,0x2797c6fd8ed52d,0x5b9a1d6538b3d3,0xcca62ade29610e,0x1ba0259da815bf7,0x39bee67da2416c2,0x74f060cf3de75fe,0xe5a46ba2f032ee4,0x1b5b9162f40ce3a9,0x32a904bb1d358dba,0x5b370820c75400dc,0x9fd252be1632e44c,0x110b98ae1f430a478,0x1c59a548aedc19dc8,0x2dfe95a06952522f0,0x48d7c74796737fe89,0x70b3b31296252eb80,0xaa7a74cd47e5bfdd9,0xfc4f0155f878e5bec,0x16da3cee1668a235e4,0x2073dfc3d5dcbba878,0x2d3231b92c5081eaf3,0x3dc6f9e6a439041763,0x52f16430970cc124ee,0x6d78b71aaa63df0b13,0x8e261c35aa44136895,0xb5bde8c3f536379492,0xe4f8df033461c4e408,0x11c7ddae5e4d0a21bdd,0x15cdc491d9b68a06244,0x1a687aa2b4ef573d8ab,0x1f9d44323316265ad32,0x256f500f13987949fc9,0x2bdfa7d4784eeba1444,0x32ed307466cdac77487,0x3a94b8c0047f911cc86,0x42d1139237fb81b77b5,0x4b9b3b303bb92b3682a,0x54ea7b4d3a87b12aa95,0x5eb49ee25f170a3028e,0x68ee1edddd0ae35e9ed,0x738a4ebeb806c4a144d,0x7e7b84b878a560d7316,0x89b33c02c2c96017c38,0x95223166b9f2d885c9a,0xa0b87ba27248bfa1c8e,0xac65a27162263d730d0,0xb818b78e506cdd1a1cf,0xc3c074a0754fa83cb85,0xcf4b5fc6a9f183c0138,0xdaa7f6ab5caa472423f]
end Q14K1

namespace Q14K2
scoredMarks money16 [0,0,0,0,0,0x6,0x5c,0x351,0x19b4,0xacfd,0x405cb,0x15717e,0x6766ce,0x1c6de02,0x72e96db,0x1ad6d9c5,0x5d3abbb5,0x12e6fdbf0,0x398112d42,0xa4a919d29,0x1bd437b53b,0x4746e32631,0xad5fdd92f2,0x191797bdf2a,0x377005e4c50,0x75184d85c5b,0xece2fddfe0d,0x1cbc789d7e80,0x359862b8f029,0x60316652d122,0xa65e2fbd06a8,0x1159fa22d2d50,0x1bf878f6bfe3c,0x2b9ad8938e2d9,0x41cfb08d7f093,0x604245506e832,0x8893f31662b1c,0xbc291bbae23a3,0xfbee48846872f,0x1481d0b2fc1c7d,0x1a00a106a0edb1,0x202061e7800b28,0x26b5a08c98f916,0x2d8620e11910c3,0x344c838b77b689,0x3abd8271defa5f,0x408e2339e35750,0x457a13f300d002,0x49495f4dd64d2e,0x4bd4c3fc5b6887,0x4d08366b3beef4,0x4ce35f75fc72f1,0x4b783671bac55f,0x48e813162d9eef,0x455fbb3590e7b0,0x4112fd987bb1cd,0x3c386109b9df9d,0x370552ffeff2d1,0x31ab1c894ce3bc,0x2c54be10a87788,0x2725b1683ef4a0,0x223978e7befebd,0x1da3d38d8b0610,0x1971683798bad0,0x15a8bb3e34150f,0x124b479b19178c,0xf569d0758bb2f,0xcc56d44dbd2dc,0xa907ade7d0036,0x8af625d31d03e,0x7193c055d5dfe,0x5c517b5739fdc,0x4aa56b075e7d7,0x3c0e844ac8321,0x3016ea112a02c,0x2655108375bc7,0x1e6c017a45bf1,0x180b035375ea6,0x12ecd7c5cf9ed]
scoredMarks money32 [0,0,0,0,0,0,0x9,0x65,0x317,0x14bb,0x7b35,0x29035,0xc5d7a,0x367a55,0xdcc55c,0x33bf415,0xb48ba25,0x24cc1178,0x709c9972,0x1449a65f8,0x374296823,0x8ea612978,0x15de69ec65,0x3317c4c6a7,0x71f207e871,0xf30d1e766d,0x1f0c4a6935c,0x3ce863a7ce3,0x72dc10209e1,0xd0846446b8f,0x16ce7125570f,0x2685588146ce,0x3edef13318b6,0x6343ec27aedb,0x97c6029c1ab6,0xe0f2175a0730,0x1437cacb518ac,0x1c3c8c7be3a95,0x26550dc2ec610,0x32a017a94397b,0x4119c5c78e62a,0x5193e1de821b6,0x63b1ff57a0310,0x76ea87a202551,0x8a8d3ab4aaf38,0x9dcecdad41e10,0xafd8775567fca,0xbfd98cb141654,0xcd18f31700813,0xd704342f8652f,0xdd3a66f4d69d3,0xdf91cf3fbc4e0,0xde17e640f4124,0xd90c483383549,0xd0d7a3785d8d2,0xc60024d5be268,0xb91cf5497ec31,0xaaca37c1a3e8f,0x9b9ea245fc9bf,0x8c236527ed7e9,0x7ccea90cfd2f4,0x6e0092776ab9f,0x600278456c0d3,0x5307d528d9276,0x47306fb11459e,0x3c8b3b4c110a4,0x331987a3302af,0x2ad22c692b9bb,0x23a478faa1181,0x1d7ac5caca34d,0x183c97cd1e5e5,0x13d05377c255a,0x101c85fa9ebbd,0xd08d0a115644,0xa7e84e7f08f9,0x869006c50d6c,0x6b5d7253efd5,0x554d8dbd36d8,0x437fcefa3756]
scoredMarks money64 [0,0,0,0,0,0,0,0xb,0x64,0x2b8,0x1071,0x58ec,0x1b340,0x7992a,0x1f3ab3,0x76c434,0x1a429df,0x56d2d0c,0x10d62f34,0x3133af7b,0x87de08b0,0x163934403,0x374446f71,0x82eab924d,0x1280b9ec85,0x2805a6f771,0x52f51a6891,0xa50ee50858,0x13bbbad8bd5,0x245792e7eda,0x40865e50e3d,0x6e959e42069,0xb7278f96600,0x1257a39f651c,0x1c76c49f3de2,0x2ad1ddd044b2,0x3e8111bcd6e7,0x589bd3545f8a,0x7a19d932dabb,0xa3ae3f2bc8ba,0xd5a10f4d745f,0x10faccc520663,0x150e61e3d2ad4,0x197b324ea7d54,0x1e1d626b6f05e,0x22c8c8f92181f,0x274bffc829c0e,0x2b744052860da,0x2f1193aa62dcc,0x31face1c1bf42,0x3410d749ec2a3,0x3540dd4069c3f,0x35853d639f7dc,0x34e51fd5e4e81,0x3372ef8db0c81,0x3149fb0fbe482,0x2e8b9b61f0b36,0x2b5c3fc5b6c28,0x27e0afdca250b,0x243bbfd7d5383,0x208c98b1b0f28,0x1ced9e0e00e9e,0x1973e7a952b68,0x162f36f5ec8a8,0x132a4acb94992,0x106b71ec9aca1,0xdf54002815ff,0xbc74de5c8055,0x9def40f0e68b,0x837f3e2db7cc,0x6cd09825d365,0x59863a65641c,0x49401c4e3573,0x3b9fa83de33b,0x304ad74eb668,0x26ee3828bae0,0x1f3e17c4ed5c,0x18f6ff73724b,0x13ddb5912345]
end Q14K2

namespace Q15K1
scoredMarks money16 [0,0,0,0,0x19,0x1c9,0x17e0,0x10a14,0x9ed86,0x52da27,0x2653875,0xfea248c,0x5fdc182c,0x20fd74d28,0xa73cdb738,0x311390573a,0xd68aebec82,0x36d41d82e51,0xd28bebdff0f,0x2fa0995b6306,0xa2fdc6d34666,0x210eff1118365,0x65ff1e69f14a9,0x12be5de975ef3e,0x34a2297497d930,0x8d6e56535237fb,0x16c52aafa65e29c,0x3852dbe0e6fc2bc,0x85fd14f385855a6,0x132fcb9d876196ce,0x2a6501547fd5daab,0x5a73f686d83e8ce3,0xba932addf6ff8919,0x1747794212f439db2,0x2d06d9e370e1cadf5,0x5477717a3ca0b0b83,0x99d41800c82069f3e,0x1103b4a45d89f65757,0x1d49665422eb2461a2,0x311352333c1181b797,0x5020c1db3346be7533,0x7f966ac8669a309b7f,0xc64ba0adc9fcc29e94,0x12d1269951ac8ee7d86,0x1bef1b2c1784bc4a18e,0x2894848da0f1f8f9282,0x39bcfe11df962602d02,0x50879953540f1b05eb0,0x6e32089b6211352b236,0x94113a259bbc47b37e6,0xc387b8170ee78c2c9cb,0xfdfa5e21831aa1f3217,0x144c4204886d0f53052c,0x19929afd89f4061de192,0x1fc4dc3509052f7a9411,0x26f26a7f04587c0df63b,0x2f27597d015b1546b01a,0x386c01f300cdd0454ed8,0x42c4baf57386e8c8a802,0x4e31b5a01d53251fdbec,0x5aaef973f593d4c23423,0x68347e69e6a79bb7b4e3,0x76b660fbce8701b47012,0x86252ba3cebc4d877415,0x966e3085e908e0cc9463,0xa77bed3bf095ed1fdc54,0xb9367254b542c116d6cd,0xcb83c858c4bd398796fc,0xde484d4db4888a4f7cd9,0xf16707be0dafd7d7e079,0x104c1eef3684d859518c9,0x1183a2ac133f36dabc4bd,0x12bb04f493b83fbd18056,0x13f0499f00de09a5685cd,0x1521733ff9e9c58bb4300,0x164c87d62d14440c44d3f,0x176f95f0b6c5de1867118,0x1888ba1ce5a4950774fbb,0x1996244a85046d7b91370]
scoredMarks money32 [0,0,0,0,0x2,0x34,0x2d6,0x1f85,0x12bbd,0x9be59,0x4804d9,0x1de7e78,0xb45c504,0x3e37dac5,0x13c78e874,0x5d450dd91,0x199d6a29bd,0x695be4cc5b,0x19745f8b659,0x5ccd0111cbf,0x14018b625632,0x4179452b171d,0xcbd3e93754b9,0x25d01de80d1c7,0x6b3d99eba5e6e,0x1232ab250d515c,0x2f62954a76f363,0x7686918d1e7a82,0x11d3ab876110096,0x2954dd2b43c101a,0x5c720d68390fd4a,0xc7b8bbb3f7f516f,0x1a141dae379eff15,0x34beac17e280f820,0x6761db72989920b5,0xc491ad7145d74fb4,0x16ae995c417bf6c19,0x28b2fd86fac340644,0x4709d72e1eb36d257,0x78b87d51a18563c1a,0xc7e712a2da4c010b3,0x142d2fb1ba1121915a,0x1fcd718b8802703ead,0x30f76c6d751fc8054f,0x49b51b0750d64a551a,0x6c8e1bb90da95d8833,0x9c8e2ce92a86b9e477,0xdd4473f1aec1568a48,0x132ba39dbc02e6ac304,0x1a1608b5109da928425,0x22df51621663081c250,0x2dd5f91c9ddb143494a,0x3b489d0d7dc524491c6,0x4b83523624d2108fbca,0x5eccfe18d2017068d68,0x7564dc5a348031223c7,0x8f8054092c0c9c115fd,0xad493488a61f63b26f1,0xcedc66c989539bbe01c,0xf4491595cde39d28a76,0x11d904857d649c5a65e3,0x14aa4e73d7f55efc98fb,0x17b6c1d25e917b5f7939,0x1afbe0a4bbb7e11fe8e7,0x1e766b90249a321f77b5,0x2222743a791b9549b7e5,0x25fb7187b2e7f66c38ba,0x29fc546715aaf0a119a2,0x2e1f9beb90c185f07ceb,0x325f67a8d49d99e2edd8,0x36b587c295be48b1add1,0x3b1b8ab3e2dc41e2296f,0x3f8ac96f1e9e0284eaf0,0x43fc72ea8fa858adf7bc,0x48699856439a2fd6a5d6,0x4ccb3b0606335f7d9ae5,0x511a5c97da9f00ff709c,0x555011308f9a79efe738,0x596592ffe90d2908ec77]
scoredMarks money64 [0,0,0,0,0,0x5,0x5b,0x411,0x2766,0x14ce5,0x9c114,0x41c10f,0x19247b5,0x8cc0922,0x2d60cc8f,0xd8fa897c,0x3c6b69b87,0xfbf6dd477,0x3db75ed2a5,0xe41c41d634,0x31db17f31fe,0xa56c1bf8ae8,0x20a21dc11aff,0x6236bc73301a,0x11a72614fec77,0x309ada5ff99db,0x805b6f8dfd46f,0x145a6d1ca23d5e,0x31af3f9c44f1fd,0x74dd100d8e7f51,0x10933db3c0f33ab,0x2455e96c943b567,0x4d08c7999e62143,0x9e1ea178760a36e,0x13a8bd6d93fb32cc,0x25f05d212989f844,0x47180fad6fae04ee,0x817a7bce0ec1fce2,0xe56119cb88d55f63,0x18b9c1b9fdc814f84,0x298ccb18d44365f32,0x4415d33e50683930a,0x6ce08a2594a9d2080,0xaa0b2ff1e1a116fd4,0x10393257aeef58384c,0x18398ab399859d7d21,0x23690c84d526b74458,0x32b5c3ff3e2f689593,0x4733bc23346a7286aa,0x6219c2ba0b7e99af7e,0x84bb96d02bd74d0c89,0xb081b0cf8706e00923,0xe6df16cf8c8fd6ed54,0x12945e53186f611e192,0x1791b51dea9da61a577,0x1d7abf2ff8518ead979,0x24620fa519ec6d8dac7,0x2c576eb5da391833b4e,0x356761f38209cd3cefb,0x3f9ad371740ee455832,0x4af6d7846a7cf6f2c82,0x577c8f3a9e11e3b5fab,0x652924fc24f1e7ead4e,0x73f5e08e3ed7a4ea40b,0x83d84f959339e9003ba,0x94c27f585684549118a,0xa6a343d1dd669cf2612,0xb9668753cd1feb9fb71,0xccf59d5a697c5bcb8ff,0xe1379353ecf2aefc5ea,0xf6117b341b50d26188c,0x10b66adc436c9d6e84f0,0x121190553a9ac9c7ff5b,0x137091411ef31f5704da,0x14d165b27ae0cdbf2c06,0x1631f87fe6bef96f5d61,0x17902bbd498d87721673,0x18e9ddf0b837c2a146a7,0x1a3cefe4ffec8290b712]
end Q15K1

namespace Q15K2
scoredMarks money16 [0,0,0,0,0x2,0x2d,0x1f1,0x110d,0x7fa5,0x34132,0x12cf0b,0x6169fd,0x1c8b8bc,0x7a2cd76,0x1e0cad32,0x6d655d34,0x17265f79f,0x493d729ff,0xd967b7efa,0x25fb866ceb,0x644fd7c46d,0xfb08dd68b3,0x254df45b997,0x5479488fad5,0xb693eb973e6,0x179686968b0d,0x2eb7f8e9683d,0x58cf6459feb5,0xa24a006bb0ac,0x11d7f918f2a02,0x1e42ae5a65621,0x31889159fa3a0,0x4e5b2b73205b3,0x77eb6e8e4f22b,0xb1c0e507edd3f,0xff72ab1838ebc,0x16443667bc8ac9,0x1e2a7be07adacb,0x27bc54bb0ca9b0,0x32efd122db0076,0x3f996936a54e5b,0x4d69eac705b692,0x5bf07271156669,0x6aa0a615f7c738,0x78dcb4bb30896a,0x8601f9e3dafd26,0x9176ac0cd5ad4f,0x9ab6d033b9af43,0xa15ecf6bc3bce3,0xa532756735128c,0xa61fb6a554eaf5,0xa43d4217e31d26,0x9fc574b8647467,0x990eadbae0f48c,0x908233ed61f252,0x8692d91d76c1f0,0x7bb459dd7b4a7b,0x70542f3c886122,0x64d4367cc725ca,0x598747536b824d,0x4eaf959de1dd28,0x447e9422f86c7f,0x3b15faafe7c6ba,0x32898f42b3fe99,0x2ae15b14143fa9,0x241c042683aa88,0x1e311640c32c85,0x191317d69c6482,0x14b1568811f638,0x10f962c44bbb9e,0xdd83ab4de6e7b,0xb3b2a3f645bbb,0x9106935c05a42,0x747824ddca80a,0x5d18db5510929,0x4a1497925a187,0x3ab18dafcb364,0x2e4f24bc47319,0x246425038e40c]
scoredMarks money32 [0,0,0,0,0,0x3,0x39,0x203,0xf00,0x61aa,0x233a3,0xb66fd,0x358562,0xe5985d,0x38a7ed6,0xcf20e8c,0x2c0dd85e,0x8c310584,0x1a2e14df6,0x49b63e2d8,0xc434067e3,0x1ef25db6eb,0x4a3d950a46,0xa9b4ad5adc,0x17271453b13,0x305b3534a75,0x60cf707d694,0xba1832caf8c,0x158007f51974,0x264639c61558,0x41b4578268ae,0x6ce7a5504ac4,0xae7e05a6e48e,0x10e8f77c5d870,0x1966a129ebd75,0x2500193beed0e,0x3450d79e7c8bf,0x47ddf3cd7a6fb,0x6000b508a093e,0x7cd0fb4617cce,0x9e12dac7164b8,0xc32ae3d34c698,0xeb1c0093c1e6b,0x114909a9f9ca17,0x13def09520c749,0x1657773a6ba599,0x18967b48710c4e,0x1a820c5a06d3d8,0x1c048f1c9f04ac,0x1d0e69e9ffa783,0x1d970b9972a3e9,0x1d9d3791525893,0x1d269d83481013,0x1c3edab3a04a7b,0x1af61297aa1a23,0x195f53577fa9b8,0x178ef8b813fdeb,0x15993717706992,0x1390eb4569b808,0x1186be07a40f28,0xf889d6a6d990a,0xda18434397309,0xbd981914d843c,0xa35f03be6a170,0x8b9cc60870a4c,0x76619662fc0b8,0x63a4bb520d54d,0x534add8d967bf,0x452bb6848c161,0x3916eaf4aca7c,0x2ed800b00f3db,0x263974b65111a,0x1f0704ceaea98,0x190f478bc01e5,0x1424b0bf4b092,0x101e2053007ff,0xcd7175af1bfb,0xa2fabe2bd84d,0x80c50112bffe]
scoredMarks money64 [0,0,0,0,0,0,0x6,0x40,0x1f5,0xd01,0x4c35,0x19075,0x772d6,0x20689d,0x81c358,0x1e10aa4,0x67bc325,0x14eadd26,0x3f5c7565,0xb4da7087,0x1e8025e66,0x4e0854e0b,0xbdc820d35,0x1b7d3ea511,0x3cd6eef0b9,0x80d879113e,0x10594aabfb3,0x1fdf2551d64,0x3bc182a81ee,0x6be78456fcf,0xbbea2ba8ba3,0x13c0060676b0,0x201ba2da63d4,0x3284b928d960,0x4d01f1015206,0x71d6da51bb66,0xa35b19dc7aaf,0xe3bf44f98210,0x134c304529c89,0x19763fbe647d1,0x20b904f9da522,0x28fe97af095eb,0x321a3daf52e40,0x3bc8c6e1ecba0,0x45b393126f549,0x4f761fde05b1e,0x58a59283a33cf,0x60d95a57d8969,0x67b3d758be158,0x6ce9eee1807f4,0x7048a63f20b31,0x71b82d49c7b42,0x713c287cc194f,0x6ef16e35ff0e9,0x6b09bc0413c38,0x65c61b68e7ec3,0x5f70bd1c2a353,0x585701dbdb782,0x50c440c768871,0x48fda82676d8e,0x413f611a74f22,0x39baf177dc344,0x3296b5e1fbb4d,0x2bee3ad2a0495,0x25d33449bd5e2,0x204ed69d956ba,0x1b635bd0c04e2,0x170d8caeb2a95,0x1346312d71f43,0x1003568bcb4f2,0xd396281b578c,0xadbf16855ec1,0x8de81b137192,0x734f1b9a8a4f,0x5d3d66be209d,0x4b0b194c3af9,0x3c20ea9a5a4f,0x2ff8c2928002,0x261d6f86126a]
end Q15K2

namespace Q16K1
scoredMarks money16 [0,0,0,0x4,0x8b,0x8d6,0x7235,0x4d317,0x2cc2ce,0x16b1767,0xa35f26e,0x4207734d,0x1835c02b7,0x81ead26af,0x282362a54e,0xb7df8c6229,0x310ad2e6ad9,0xc3dac774c62,0x2dee89e0902d,0xa2846d973940,0x21ff2d6fd2bea,0x6bf29b63b61c0,0x1460284148e3f3,0x3aaaa4991b8b54,0xa162a017757da3,0x1a8fe3902c5cda0,0x43150e3f508bced,0xa2be58a77534998,0x17bdb5ca2869b650,0x3563d4c4408e0c63,0x73d621b79757a584,0xf2c66293998fadc1,0x1ec190cb75a09c9b7,0x3c5c71514c386602c,0x72d28c9e95d9ca1cf,0xd3ed59054062a63f5,0x17be59c92ca1fda5da,0x2960890df58375fee0,0x4629f0fa0eadd7c39a,0x73e0c688f54b2607f8,0xba8e9d5654f1afb1dc,0x1250a8d5bea63196214,0x1c180a02d95c39862d0,0x2a1e82463ebc9dc53f2,0x3dc58a41ab3fd2cb52f,0x58b2d611d73a46c1c20,0x7cce9cb366cac379d3a,0xac3d65529d90e27d690,0xe9553cb053d34618b41,0x1368ead8214ccd6307fe,0x196724870a78b8a7a47b,0x20b83dff929931c680fc,0x2982ccc3219f0cfd62e6,0x33ea68d2d40ef2db9fbf,0x400e6fcd791b8d270feb,0x4e08eff26d47fae9b871,0x5dedc517659082190f33,0x6fc9ecfcbca7eef5371e,0x83a314b214889f967f89,0x99775e262d3a019a53ea,0xb13d5b53e3e0ba6e664a,0xcae43b482028151205d6,0xe65423f5aae4a4d3ece0,0x1036eb2278457aa75e45a,0x1220f96f24afd730c7b18,0x1420d483dbb7440c0015e,0x16339b910d948e57fb764,0x185630ededc16159f60f2,0x1a8544b7dfa4308a2fc9e,0x1cbd5e77df0740db9e56c,0x1efae5d770899c1245c64,0x213a2ab6e2ce78406e028,0x23776d24b1fcea8a0d13d,0x25aee5bb4e04239998683,0x27dccec450b8498bbeb51,0x29fd6e38bc37fa58f415f,0x2c0d206273f9f429a2e67,0x2e08629d98f2d74eb2245,0x2febdd96b7e4b4165f9e9]
scoredMarks money32 [0,0,0,0,0xf,0x108,0xd4e,0x8f29,0x52b88,0x29db48,0x12d2de8,0x79d2edf,0x2cc19909,0xf0e8cb7b,0x4abae2ca3,0x15806bc154,0x5c49170426,0x172f24ea198,0x579ed1d3572,0x13873a0005db,0x41e9aca5cb1d,0xd32b9c1e1d38,0x283d0afb849ca,0x7503c8dd93df6,0x145422f7f354b9,0x361daab82e0c72,0x8a35d9b6001bd1,0x15335a98a428318,0x3213f90fa67a3d5,0x7201c180e5cfc07,0xfa7ad09cbb8e2d2,0x213c092ca707dc0b,0x4440fcafcb262feb,0x87c06862cb3c39bb,0x105c1b09ccf4df781,0x1e9cd21c483d81d1c,0x37a48e4cca3b0da41,0x6255b26d5ce86f463,0xa91da8ca74aa31c79,0x11b48872bf0ad15845,0x1ce952711d6b0cc805,0x2e0fadb7f269322631,0x47a856ad0a37695804,0x6cf1f5dea22ed92507,0xa20186db60de8ed962,0xebd307033c80f882be,0x1504f0d0b2b07f5aed5,0x1d6428880fc09a0cb6e,0x28547059a9cab6953f6,0x3659b4c439aeddd94a9,0x47fedd1a7fc13b41650,0x5dd1bf4ee5be9c13450,0x785ea20c62bfe57abfb,0x982b97cdbd57c0ac5f8,0xbdb3fcb68f5813b446f,0xe9645713e4ff8d0a586,0x11b96ca7a74073ba7ee9,0x154903b4660228e65184,0x1947e2f7a915768fce79,0x1db756d321c856014d90,0x229714edba7636fd92dc,0x27e53c16967e5cd9446e,0x2d9e5de7527b72ca9534,0x33bd911d04bbe7950565,0x3a3c8b5a3ea52c60e9b9,0x4113c0a31dfeec5d103e,0x483a8681a1f94583a685,0x4fa73886ad0a68000a06,0x574f5bf59d9223b7e519,0x5f27c0ebf6810cbc3d9b,0x6724a039b6837dd80a84,0x6f39b6337033731ad809,0x775a5bc5c5a5f865b39e,0x7f799fb020c48e95da30,0x878a61d60ca9b0354109,0x8f7f72014976b5de9829,0x974bb26188358f67f2f7,0x9ee23ce03842d22c25b4,0xa636895d749c21047b95]
scoredMarks money64 [0,0,0,0,0,0x1f,0x1b5,0x12c1,0xb022,0x5a756,0x294786,0x10f0795,0x64ffe04,0x2275c887,0xad6fc014,0x32992884c,0xdc2ea0788,0x38143845c8,0xd6dca1e2d0,0x308bda9c3b9,0xa61d014a287,0x21b88ba3d13d,0x683b08c9622c,0x13351059b9b8b,0x362268ae6ecee,0x92218049df798,0x17a7bb9fadb47b,0x3ae1c892881a09,0x8d132b64a741bb,0x145cb2fb2d258cb,0x2d6295e7bc6e458,0x61c12542b976404,0xcbb3b88fce30f54,0x19b1d7b18b88db66,0x3246eebc906b7fbc,0x5f792ee1eab26bfc,0xb01ca372b7209f2b,0x13bd9bdcc5d0d6f9a,0x2273d53b12f78401b,0x3a8fc4b8965b40b03,0x61073ef1799e87131,0x9cd484cb4e0cb8479,0xf77ce7f7cb0e869d8,0x17d9b67ff90c744672,0x23f6301c0bd1ec848c,0x35109c39bb59d0255a,0x4cb0ca47268ac682a3,0x6ca3d2eafb147ab5af,0x96f8d884219139f919,0xcdf9502e1985f9d933,0x1141ce74c9d29c57421,0x16bf990550e31c202a6,0x1d830a94cfb7b3cca7a,0x25b5a7510534e02b316,0x2f7f13a70bc6032e5c5,0x3b03d47e5be9b34492a,0x48642e035054c668d30,0x57bb2c43d4a46948ec1,0x691ddbaf18d0b6e29f7,0x7c9ab3336665c8a063f,0x92392ed7005d146ce39,0xa9f9984d0579b2b8d5e,0xc3d4fab611d6c884002,0xdfbd3eb5c84f0fd1db7,0xfd9d6b932820189e724,0x11d5a08d77875b4721cc,0x13ed199ee12e3514a8c4,0x161dd2b428511d766da2,0x18650e7240c0c23e2980,0x1abfca91c768107413cf,0x1d2ac88ceebb7faa5a73,0x1fa2959924bd216b4ea1,0x2223920e1b3ba83036a3,0x24a9f8a0eaa386e2ff50,0x2731e5fffd54fac793d7,0x29b76155485be6122232,0x2c3665ff5dc526fded3a,0x2eaaee7d226ccb8422c1,0x3111002c79ac3310224a]
end Q16K1

namespace Q16K2
scoredMarks money16 [0,0,0,0,0x11,0xea,0x964,0x4fbd,0x2439c,0xe5ca9,0x50b729,0x196d317,0x7416eac,0x1e42a7d6,0x741b82ae,0x19c5de73c,0x552d9064e,0x1072d30c80,0x2fb50041b0,0x825ced9bfe,0x150b5ded205,0x33870fd656b,0x77eb8739604,0x109e8d3ea171,0x233022f1cd18,0x47485691f3e4,0x8a69af72bf94,0x1020da34ed22e,0x1cea94f712419,0x31edc42b4d175,0x532381871bedf,0x85ad1c2383556,0xcfca5580c660f,0x1389d9bfb1e8cf,0x1c7b3519d3e26e,0x28449c48dd5620,0x37463b10766fe4,0x49bbce71fdff62,0x5fac4edf892e0e,0x78dcad2f17053a,0x94c84f5f4c8a5e,0xb2a1658063c37c,0xd15a19bdf84c38,0xefb638e1f9351a,0x10c6382af1f9a1c,0x12615a8e9191f26,0x13ba260392da259,0x14c19e82ea5822a,0x156d91220ab8af0,0x15b92e9772dfe78,0x15a5173cd6043cc,0x1536e479aab8c24,0x14784ba69d1bc92,0x137600047ccce96,0x123e7bbca040917,0x10e0d3f75465438,0xf6bb3cfcfedb68,0xdec8f96cd2cba6,0xc6f178b0378d4d,0xafce881b89b959,0x99d72c5960d332,0x8560be8ef57864,0x72a1f1db1afadf,0x61b7043336e890,0x52a6796da554b4,0x4565e35e784557,0x39de5eeedcbfbb,0x2ff08f4f2f112e,0x2777fb71b71caf,0x204dc6449fffed,0x1a4ac8233e8ae9,0x154918b92e5aef,0x11251d4211583e,0xdbe30c6a5a1dd,0xaf6fb9e01a480,0x8b58dc9eb40d7,0x6e34d4e996ca5,0x56cc6d547ccda,0x4416c0e2ea6df]
scoredMarks money32 [0,0,0,0,0x1,0x1a,0x115,0x934,0x42b7,0x1a664,0x94484,0x2ebe9d,0xd5d37b,0x37e710b,0xd758129,0x300873e0,0x9fa5dbe7,0x1f071abee,0x5aa285bd4,0xf9986d4e1,0x28a14ea839,0x645fc8ed7d,0xebd074551c,0x2101a91346c,0x469cf2bb337,0x909935678e2,0x11befbc19e92,0x217873e71d97,0x3cbab41fbcca,0x6a272a5ece5b,0xb2ff34105d7d,0x123879264850e,0x1cb26b951f449,0x2bc14e95f04a6,0x40a79db11d0b1,0x5cae367a65354,0x8101afa8f0398,0xae8817c5579dc,0xe5b3c83b15006,0x12659b9de7b417,0x16f9291b6a2a7c,0x1bfad1184239cd,0x21436a0233808b,0x26a1b7b4b502e5,0x2bddc6690eb602,0x30bd412c521e64,0x35083c5174e02c,0x388dd86cde02d3,0x3b282995e74104,0x3cbeeeb530ac98,0x3d48d620ec17e7,0x3ccb453289dbf1,0x3b58ccf5b8135a,0x390e9dbeb093d5,0x361161470b9283,0x3289e60b41cf9b,0x2ea1f9da7ae803,0x2a81ba113836e8,0x264d83d23acc83,0x22249332dccd29,0x1e2049ae9001a4,0x1a54046ab41350,0x16cd623f859e25,0x1394d731ec74ec,0x10ae6d69b2f5fa,0xe1a98e4868b8c,0xbd7098e6ccfcc,0x9df6dcab7262d,0x82e1d11d6da37,0x6bca6be056336,0x58444640cc88c,0x47e3145f782e6,0x3a3e9bebd2bb0,0x2ef562ed7c1c9,0x25ae522866dd3,0x1e1984a668c7b,0x17f078bdfe7de,0x12f5cff1b880f,0xef4c34a302a7]
scoredMarks money64 [0,0,0,0,0,0x2,0x21,0x131,0x8da,0x38f2,0x144a6,0x67d41,0x1e1c0e,0x7fbc11,0x1f2f5ac,0x70d846d,0x17c41b80,0x4aebf87e,0xdddc029b,0x26b58c240,0x66339ab8d,0xfff2583c3,0x261938868d,0x567f84c282,0xbb9d53c417,0x1858971e04d,0x3079bff9c20,0x5cb777888f8,0xaa9c49f8c39,0x12e79e69e580,0x2055ce50d323,0x356cb1e25453,0x555d5eff0eb8,0x840f07046b44,0xc5ff79e72e3d,0x11fffb087cf78,0x196c9c54899ef,0x22e747702dcf6,0x2e9d043a0eaec,0x3c9c1bcf1a66d,0x4ccb20cdfa327,0x5ee2ff314a775,0x726d7d3738a43,0x86c90bfe325be,0x9b32005c88edd,0xaed06f78d7967,0xc0c9232bcab3f,0xd04f91ad43c5d,0xdcb696a9470f5,0xe57de19f4483d,0xea5a98e0ab3b8,0xeb3a72cc07482,0xe8415823ea251,0xe1c25b8fabada,0xd83555c357b25,0xcc2ab464b6381,0xbe3f03fe83a0d,0xaf0f806cac4e0,0x9f3097f1c4301,0x8f26e2222b4d0,0x7f62a8671c849,0x703dcf3f8b923,0x61fbbbb2be504,0x54cab77caaece,0x48c653d64d68a,0x3dfa57b40c191,0x3465dc049f9bc,0x2bfe5110a5048,0x24b23f75b8089,0x1e6baaf98df78,0x19120cb048638,0x148be4c254c9d,0x10bfeb2261156,0xd95ea8d98981,0xaf7530b4974e,0x8cf9177efcb9,0x70c38fe43c13,0x59d0a1947821,0x473e11cd7141]
end Q16K2

namespace Q17K1
scoredMarks money16 [0,0,0,0x1e,0x294,0x280d,0x1f6c8,0x14a68c,0xba6839,0x5c01f67,0x285448c2,0xfe36b065,0x5ae92a153,0x1dc18ae34c,0x8fa02b6b5f,0x282c9c1b427,0xa793d2a94ba,0x28e76ada410a,0x962acbc1bd08,0x20813786de670,0x6a8971ade7b7c,0x14b66ad791f322,0x3d4e89894cb6a6,0xad11ccd23c25cb,0x1d2faa28e3e417f,0x4b6ab3bc9d9f605,0xbaf65484ecbc040,0x1bd67ead92e1bb81,0x3fd46de5bfc2f5d5,0x8d10a6fa62edc0db,0x12ce3a379fde65e02,0x26c33909c420f5efa,0x4d4d8085c002bb9aa,0x9552680daa434aab3,0x117aee1a2d29808194,0x1fc7a24b866cb9c767,0x38232037340718d09a,0x6070f5191cbab9ef7e,0xa1490656cfd6c477c8,0x106cfddd6094ae7aed5,0x1a1a4e7f4e681cf601e,0x287d64f951961b5b1b0,0x3d5c3e997dec27e2801,0x5aed61d44083090c1d6,0x83dec37187d7ed2c8c9,0xbb568097b3e8cffebc2,0x104ec370b78e82d9e1ee,0x1649a6a73458b4cb9081,0x1dea82e4c9e10a36c15b,0x2778c182f227c4f6f682,0x333ca2a54f7d237c1815,0x417ced6a3151799e8ea5,0x527c95f3a786502733b1,0x66787b45dae7392a0888,0x7da55913937d1099f1a3,0x982e01d0a10949bb6ebe,0xb631ed94288ba4e87f74,0xd7c423e57387311fac8b,0xfcea822589de2caf9d05,0x1259d5db5f8c91b54309a,0x151c77f69d5aec498f623,0x181467423571c10acc90e,0x1b3eb2be5ef3ef9745d39,0x1e97adce3adc245e534df,0x221b01bb776c1f2972d3f,0x25c3c164c12de6cdbaf9c,0x298c7dd55720f8b4d1854,0x2d6f5a9dda393075c94d9,0x3166211839c0ae93ac4d7,0x356a523d4b4c1272ec225,0x3975373ced068225b632f,0x3d7ff17be5d73a08c27cd,0x41838ad2d8847d8b50785,0x457906d4a59a43aad94c1,0x49597584a23d562df1852,0x4d1e075993d9bb1ed0ed5,0x50c021dc87c61147c36a8,0x543973cf95c43eeea908e,0x578407b0c938f36ff103b]
scoredMarks money32 [0,0,0,0x2,0x4a,0x498,0x3966,0x2590b,0x152330,0xa6bec7,0x491be5e,0x1cd8bda7,0xa57f4433,0x365e9dd17,0x107a658be8,0x4a2741aeef,0x1374389aeca,0x4c82d7142d1,0x11b0e230ba40,0x3dc7c384d640,0xcc4bea53b539,0x2818365ddc2ac,0x77dbbad176d8b,0x155e4bf2f42fb1,0x3a48a65e98f930,0x984e37c2e9ad97,0x17dfbaf15eb6bc0,0x398f754141d0ad5,0x859d3a918c75e6b,0x12b093a8d5e78024,0x2861d3f45ba65c0b,0x5456b924a8fdca67,0xaa75e2eb53c8abdc,0x14dc7525dc1991358,0x279da10bdd581b2d6,0x4908d1284ed519480,0x82d6cdd58171e795a,0xe3fb8e94337bb84c6,0x182bc2b821cd537bd0,0x27f3a7191e8284e4af,0x40665e5e6f82a12d4e,0x6552db57933c255ff6,0x9bbb91407b1179cdba,0xea0578cbc9a6b0fb4b,0x1581cd18bf81cfd55b3,0x1ef89a9e3abff327765,0x2bb6edaa3721156f321,0x3c86fa6acfbb52965f1,0x5247a6ef3f0d1f6ebdf,0x6de79989e2b65c38411,0x905ee702aebd22f1168,0xbaa7c0d04b187e594a9,0xedb699d2cc895d2d53a,0x12a723ddea57afe361f0,0x171ac4e2f95d38c23833,0x1c41a7e66f7153ab09b4,0x22250d118aa539322ffc,0x28cbcf6b2b60cb511908,0x303a2daf9b61ec6feeef,0x3871a5eec65693afa7a8,0x4170e35fb0be5846dd56,0x4b33bdae3c0437b29c65,0x55b348de1122313cc8b7,0x60e5f479bad5f6b8a1b8,0x6cbfb8137bc52b689a51,0x79324a3acafa5aa25369,0x862d5e3b976e9fe6b93c,0x939ee49a71cb81cbe665,0xa1734a904322bb9152b0,0xaf95b5de2f89bc0fa004,0xbdf03c01e1fe0c4eb11e,0xcc6c15b341664bb198c3,0xdaf1d11f2ccc0bdce764,0xe969860cadafd436026e,0xf7bb0ec02e0c561bc29d,0x105ce4712bb725abe4792,0x1138b5135982e92dcc6ff,0x120dadd96d577ee11e72d,0x12da671f3e6c496717744]
scoredMarks money64 [0,0,0,0,0x9,0x95,0x77f,0x4fbc,0x2d8b4,0x16c993,0xa230f2,0x40eb226,0x179c1501,0x7dda400b,0x26ad35105,0xb077b2ea8,0x2eef9173f0,0xbb22fdc87b,0x2bdd3f00bf6,0x9b48e94d777,0x2088c700cc74,0x6790dd731c22,0x139ddfa29d923,0x38bb028355c9f,0x9ce330539d0d6,0x19fb3926a5a2db,0x4213ad2dd14c58,0xa1905e84544eda,0x17c5ebe3b1d4015,0x35f78bf1dd4f35a,0x7648605c26a227d,0xfa9c92b83d1ab87,0x201e4128f879d572,0x3fcf3d6dff1968ae,0x7af3b33720b8ad95,0xe6003fb0a78e1e9b,0x1a219503d4a9856bb,0x2e33a72f4de4381f6,0x4f85c98fdaf51fb10,0x855c3c15fdb2f9aa8,0xda163cc27f02cc105,0x15c0fcc76e522ae071,0x21e92f1a92ebc80ec8,0x33ac63ebcbf95e157e,0x4d080f999869be9022,0x706e9f3cf82230e8c6,0xa0cc611b04bfa911ac,0xe185f605bbba1d02a0,0x1366f56fdeeb4280814,0x1a3bb299cb46c9b7dc0,0x22de2e54854779529c2,0x2d98909d887d18c470e,0x3ab573cbe262e788a57,0x4a7da72b45ea8b87906,0x5d35f4ebede5fa9949f,0x731d09a7bcf10083a88,0x8c69945c9d1fac75c48,0xa948ad3a40bd5ef53c1,0xc9dc89f0e57963dcfa3,0xee3b80b47f09c16ed64,0x1166f585d04a462e26d8,0x14274e36fff037488dfe,0x1723be438d5176b366b4,0x1a5a737f7857723be156,0x1dc8d4589236c86eeae3,0x216b8a882c450fcb6ae7,0x253e90d3d369840dfaf1,0x293d42e3d69e891b7081,0x2d626e16ed496c08ab29,0x31a8625120ac2e1233fb,0x36090215bc0c18c287d9,0x3a7dd1b906d3313bf913,0x3f0005fe3a7273f0d5c6,0x438892e0044a188e54c0,0x48103b6ae38fa81a172e,0x4c8fa367c7d2221edb14,0x50ff6322c2d96b5f4f73,0x55581cfe071c81bbd02d,0x599293ec59c54a7c45a3]
end Q17K1

namespace Q17K2
scoredMarks money16 [0,0,0,0x4,0x57,0x438,0x29a9,0x157b8,0x97e18,0x3a9cad,0x140d86f,0x6281858,0x1b699461,0x6f8ef3c4,0x1a1ea015d,0x5a9ec2e69,0x124b79f79d,0x37464181da,0x9cd7a288f7,0x1a37ca33c16,0x424f3ee9014,0x9f0d784cd9e,0x16ac5de0dcc3,0x314ab665ab8b,0x665d251965e8,0xcb77a044ca11,0x183ce43f7084a,0x2c5f7f938c61e,0x4e2669ad4c24a,0x849aa43fc3840,0xd91104c901edf,0x1573c1e33de782,0x20ce5f6f7195aa,0x309360d6f431e0,0x45b75a35c72ea1,0x6115a2943ea471,0x834f8ec3f1b4c3,0xacaa26969bac9c,0xdcef8075b174af,0x113595f15cb150c,0x14e8a0447d73e20,0x18c9667366d94f0,0x1cb225fea1603fd,0x2078c65f04fc766,0x23f23d23505e67a,0x26f62bf6f75a462,0x296240b0333eda2,0x2b1ceb2f67c9b8e,0x2c171a93be2beb2,0x2c4cdc24d7fc316,0x2bc4e1a32251f6b,0x2a8f1a3ddbdb974,0x28c2a340725276b,0x267b60e981b4399,0x23d78d5e95673d9,0x20f57e6b979fe85,0x1df1cf277229cc4,0x1ae6054401a8180,0x17e7b67d14be959,0x150823aeb3843ee,0x1254358e60fa330,0xfd4c29e6e2b03c,0xd8f05b9d76c67f,0xb852f38c3ff5f0,0x9b6fedbf43a817,0x8225957239fa86,0x6c3d0bab1b22bf,0x5971ab93a603d2,0x49772ad85fd75b,0x3bfe75bff6d409,0x30b95cc5b38756,0x275d368d8ebd58,0x1fa49f492ffb62,0x1950800b9c7e6d,0x142886a4f585ed,0xffb32a6b8426b,0xc9d97124f9218,0x9eaeaa598fac1,0x7c3fb425d701d]
scoredMarks money32 [0,0,0,0,0x7,0x79,0x4bb,0x26ed,0x11292,0x69d6c,0x2437e3,0xb22cd9,0x31b625e,0xcb0aa56,0x2fc1a85b,0xa696ef24,0x21d78374d,0x66f5e4948,0x126640d6eb,0x319e6ac65e,0x7e9bdf5784,0x1328d5ced5e,0x2c2250cb844,0x60f26ef505a,0xcb84118be08,0x19916ee158a3,0x314d218f9e6d,0x5b581c106663,0xa2de2e40efe1,0x117dcbfe04e3e,0x1d01346ca0023,0x2e78d950baae3,0x48076b5352334,0x6c1e40256eaa3,0x9d55d4d5156df,0xde3127fa9aebb,0x130cedca0d81fc,0x1968f904926012,0x20fbce24a9f450,0x29b3f439030af2,0x33670d81cb267a,0x3dd19098c6ce76,0x489971444221ae,0x5353ab71f91eac,0x5d8c2a0031c605,0x66cf1c5330cdde,0x6eb28ebd83eb8f,0x74df0f2efb9f2d,0x79165261366089,0x7b37233cd16269,0x7b3e5393d9d5ef,0x7944d467a04615,0x757b78b1de52de,0x70252243b44f9a,0x69902f41ff94c4,0x620ff2ae315e15,0x59f6dbe6a0369d,0x5191bbc2d01bb7,0x49245d9467dcfb,0x40e7784743a79c,0x3907d5f905577c,0x31a678de8e44a8,0x2ad97a5c526d0d,0x24ad6214b25721,0x1f26bacae4c261,0x1a43b6d6333b85,0x15fdc2afd6d436,0x124aeffc520824,0xf1f2d46cb802f,0xc6d462227ddf5,0xa27aca54e5483,0x84110970b736d,0x6acca85990e3c,0x55f21da9503d3,0x44d7511815783,0x36e4acd638cfd,0x2b951d285393b,0x22755087b5a4b,0x1b227ba3d6528]
scoredMarks money64 [0,0,0,0,0,0xd,0x9b,0x525,0x24e7,0xe70e,0x50395,0x190592,0x714a19,0x1d53e2a,0x6fe92a8,0x18bcb9f2,0x51833ddc,0xfb662435,0x2d8a74e80,0x7c7da93e0,0x141fe6677a,0x316498ff44,0x7355e90cba,0x100d538ab25,0x22297d68064,0x459f0478000,0x881db458b86,0xffb9b4521f4,0x1ce633fbf438,0x325cde152c13,0x54b43de4f7f7,0x89a96b27fa01,0xd871d1f26cc4,0x149992979bed5,0x1e69cb4dc33dd,0x2b939c9cd41f3,0x3ca713d15a761,0x52150836ec1c0,0x6c1a15b539a2b,0x8aaae0c4e639a,0xad64ef0abca80,0xd3873460a0d70,0xfbf4a386a256d,0x12541b39c0ead0,0x14dcc1bd81feec,0x173da59c7ea4cf,0x195bf43a003f60,0x1b1fd361ff3723,0x1c7647f1f74096,0x1d529732a145ae,0x1daeff62db713d,0x1d8cbdbd38714b,0x1cf3713128b9f4,0x1beffccdc6cfe1,0x1a9318b8f06346,0x18efc3b20ef47f,0x1719c285cced0b,0x152450b877ee6a,0x132118ccb93512,0x111f7d8e9e7876,0xf2c32b3fe1f8b,0xd511b1d611b5b,0xb955e60eeddb6,0x9fda5b650d5f2,0x88c711d57cca0,0x74277d54739f5,0x61f0a24c09201,0x5206d6db84c91,0x4442e3164905e,0x38765ccce2e1f,0x2e6f34d2760a3,0x25fa7d0697791,0x1ee6792db7e96,0x1904126c135aa,0x1427c774365a8,0x102a334acc851,0xce842bdc2c09,0xa432df491990,0x820484a3ce3e]
end Q17K2

namespace Q18K1
scoredMarks money16 [0,0,0x4,0x8f,0xb29,0xa82b,0x806a2,0x522f2d,0x2d2e1ac,0x15bdfd50,0x94c02314,0x393365911,0x13fa41de73,0x663af34b33,0x1e26a1ef590,0x83fd41b6d12,0x21aca6ad4927,0x80c31428105f,0x1cf088832cd8f,0x6237bf2211993,0x13b991bc63c5a8,0x3c2da36a1f63eb,0xaec495dc6c51de,0x1e446c0e09c8b58,0x503182d9d06bd11,0xcb8e65f31c5ae19,0x1efe51eb04e0ba6b,0x4896153c635893b3,0xa3ad326fab3404e8,0x163de1566719c1a79,0x2eb09c0265c1d287b,0x5ebfe8abd924eb303,0xba1a0d2272b38a4d8,0x1622ff0b281ebe7325,0x28ddfb4931eb597213,0x49426991497a95d282,0x7fa5fdd69485782170,0xd865856cee458f9855,0x165415006a1aa67440b,0x23ee97b5784c6f91206,0x386a3d58cf597c7e2c0,0x567e9c277bf0ee640ef,0x819d315d66bc2849c73,0xbe01d78fdade161f06d,0x110ba0ae49c29041363c,0x17fa07ec496d1a0c9cd7,0x2114b7543b3ed0d43499,0x2cced86659f700adb610,0x3ba29e396d4cdbf337ad,0x4e0de66f2b57ac0c4d31,0x648e6aef002234249b7d,0x7f9dc0033a8d89c86366,0x9fad59e307212731396d,0xc522cd2a023e86137fc8,0xf05471d45a283e3c1d63,0x12186834259c68cd72366,0x158e8cc6733a8b4409e63,0x19694e75868f670f0376d,0x1da8d1326a6f553c00e3f,0x224bba10615eaf94c8e87,0x274f2f849947efa5846a0,0x2caee2d9570a0e6934163,0x3265223d9c47acdcc9369,0x386af256cb860b92ff2fc,0x3eb82dac44c69c23d9c6b,0x4543a7d83d1c2d3e8f1da,0x4c035247f85a33ca00c87,0x52ec609a3f630c1b4c47b,0x59f36b5288a5fd24175fd,0x610c907e41d719bdd3bd7,0x682b92d3992a8b699f299,0x6f43f87a49be619d3f258,0x76492ae23b476ee45b4cf,0x7d2e98b5e3bcfd08f3032,0x83e7da2ea36e6a776a480,0x8a68d714b1830326872c1,0x90a5ecd2cdc28c9a72f7f,0x969412897c18ce48f5d9d,0x9c28f920ac25fd491a57d]
scoredMarks money32 [0,0,0,0xe,0x141,0x12f4,0xe66a,0x92f81,0x50a6bc,0x26ccc15,0x109b883a,0x66683d80,0x23e26befa,0xb86bb29a8,0x36acdcb30a,0xf0cbec5a9a,0x3dda87aab59,0xee4b37b09e9,0x35fef07e0db9,0xb8de737e9673,0x2579847e624db,0x73764ef4c086d,0x152cdedba56a0f,0x3b4ff42dc58f26,0x9eeb7634c2304c,0x198189589c69890,0x3ee2809b84e4cad,0x9519722bb8cea55,0x1547aabb0dbbd8f4,0x2ede57b31758e1dd,0x63b122953a28ed94,0xcd0ae0c695173f2d,0x1984331818ae5c64d,0x313d1dc2e5ebb18a8,0x5c2e6f5d45d36775c,0xa798cd77cf266a14e,0x128350f96aacce0208,0x1fd607e47e9b310041,0x355158937735313a3e,0x570a46546a5a17748e,0x8a9ff9d2f65be18b52,0xd794c1c4d7d75f373a,0x147a3fd42eca71af468,0x1e70bcbe64180f74325,0x2c4c070851b821ba04e,0x3f27facf6f4305129ac,0x584bc305c6b02dbc5c9,0x7925c6782d6a881f2ab,0xa344c33b163bb04c25d,0xd84e59ae3dc319a30b8,0x119f38a96fb35e4979a3,0x169e3dc28491f7b4a427,0x1c9bff080d804824c909,0x23b0c5328f448d47d214,0x2bf25267d862f237a8ae,0x357332eab9d10314bf4f,0x40422891933362586ffa,0x4c69b37089d0eb0c1c68,0x59efb874af594e67b2ef,0x68d545de93a498a11d8f,0x791675591ce1f06a8acf,0x8aaa6b5da222de779df7,0x9d837335d9aaf398fd31,0xb18f35ec5d7589d39f13,0xc6b708e4145d72fb4956,0xdce04efaf3b29eb0fa4d,0xf3ece5a4e31f480ab50c,0x10bbb96ec778114760b97,0x124288a247d2636cc3a77,0x13d0daf4ad798eec25bc0,0x1564324313daaaa70e9a7,0x16f9f959f006aece9ea9b,0x188f8a0d9fdf0866d168e,0x1a2233aa21f09ebbc4fdc,0x1baf41f67d2260b8d0ef9,0x1d3404db66d29a9130dfe,0x1eadd8845ac57f7346945,0x201a2da02728b1b6acac5,0x2176914a030fb3b07aff7]
scoredMarks money64 [0,0,0,0,0x27,0x275,0x1e75,0x13ba2,0xafca3,0x55cfc6,0x25434b7,0xe911574,0x52d3c1a3,0x1afa6c606,0x81c131f4e,0x2435d64ff0,0x96df09b750,0x24d3673b697,0x8756edcf073,0x1d5b54a2c660,0x60845b7fb44a,0x12d735f88b7c9,0x380b556b7961a,0x9f251ab29b8d9,0x1b04fac2adbc43,0x465971cc16f75e,0xafdf0360c3236f,0x1a6da7cbc0af782,0x3d3463ee7286441,0x88b826b9baf7597,0x126f842e59e111a5,0x267680f89d7262cd,0x4db0b9b6c22842d8,0x9817aec1760b084a,0x120e108b443980577,0x214defa37a5c4c6f8,0x3bb846f5380d1b87e,0x6831ac51f201e506f,0xb109050bb04d14f17,0x1252fb0349457a7a29,0x1d9a766db91a1a13f1,0x2eb16de9b8a4578d87,0x47f6ba7f5eb92e9575,0x6c7659f29512b893da,0x9ffe09b39202f08cf9,0xe72ade636c4e36a2ff,0x1476d20f4538ea6cea6,0x1c700574e2d111b59ea,0x26cd65cb654466fb8c4,0x34075acbe6fe5a6d47f,0x449cc4fc212ec780750,0x590f9f8d5ddc76b0ef5,0x71e14a820b0b45e62d5,0x8f8eb6b2e6070578f7b,0xb28ca9c056cd1c07b99,0xdb44461656cdad17ad4,0x10a0ff5d89772b92c4ed,0x13f38ca3a9543908cbfd,0x17af456598a8d1152d88,0x1bd6306b5fe692756793,0x2068ef4c2cd9e150eec2,0x2566b36faca94445d587,0x2acd3af085bc9c4fc00c,0x3098d5663b04f1bdf6f6,0x36c470518a7c1a3813f8,0x3d49aa6810de7fdaa65c,0x4420ec6a9cc182c65ed8,0x4b4185bd496d0b4d199b,0x52a1cad08d3f3d783a4d,0x5a3733ab13b19e2eaec2,0x61f679896e94874bf124,0x69d3b36b59f3a2c65af2,0x71c272462208c382e4f8,0x79b5de2ab5a81138d92c,0x81a0d5c7dedc77837507,0x8976113eb827d0d9f475,0x9128485e20f84ee134ac,0x98aa5b4ca222bb3cbc2f,0x9fef7bc325aeeb87e1a9]
end Q18K1

namespace Q18K2
scoredMarks money16 [0,0,0,0x18,0x180,0x11d8,0xab69,0x560f1,0x250c57,0xdeff08,0x4a6a5bc,0x164c21dd,0x60f208fd,0x18177fd7e,0x58399e580,0x12b5f57ec1,0x3b24429619,0xaeef426967,0x1e62f88fdc5,0x4fa344562aa,0xc5744c1b9c0,0x1d07f6746f86,0x40f7583f55a5,0x8aa0bf31a572,0x11aae1181799b,0x227ed99a5a3b6,0x409ba3053b873,0x7445c75e13700,0xc96119d912cfb,0x15025d0a031118,0x21d84da00bf8dd,0x34afc1098f5848,0x4f59cae782b94c,0x73c186a6cee037,0xa3bcd7a711d4f1,0xe0cfbeb2f62842,0x12be86b1763b322,0x1851d3e3c4d48d2,0x1eb77be153d9ccd,0x25cd73d4336b269,0x2d5f387395bc2a8,0x3528365f351f856,0x3cd852856b23b8e,0x441a1925cfcbd45,0x4a99d0b0e9ee458,0x500c86a05d8f8f6,0x54362f2554e103e,0x56ee1b53f2a4655,0x582151b6a86afae,0x57d2aae5bc79e46,0x5618e599d7cb83b,0x531b2554e37283c,0x4f0c73848d0e435,0x4a26e2fc61ddfdc,0x44a6e4ca51347d6,0x3ec73b90484fa84,0x38bdd0f5ad9fb1c,0x32b987d636d8ad0,0x2ce103b061fa04a,0x275245bf9c0a5bd,0x2222f2c0d26037b,0x1d6110452ffa7c1,0x19140b463a22e5f,0x153de0bbbb8ca09,0x11dc49df5583ee5,0xee9d6cd3275d30,0xc5eea3241973f9,0xa328f305a0d843,0x85b2775174bcd9,0x6cef2d71ef3b8b,0x58473e9cacb5a8,0x472b62134151e2,0x3917a994315a0b,0x2d9508ebb43814,0x2439e42b960dc1,0x1ca9e77c2824f1,0x1695614229540b,0x11b84caf909a40,0xdd930a068e9ec]
scoredMarks money32 [0,0,0,0x2,0x2a,0x1ff,0x1324,0x9950,0x41e2f,0x18c6fa,0x846b8c,0x27c34f6,0xad717fd,0x2b48ef83,0x9f53e15f,0x21fe20379,0x6c2c10907,0x1425aee89f,0x38733136c2,0x953db2469e,0x1757b5eb39c,0x37741f6a369,0x7d6173cb1e3,0x10e708b26ab6,0x22dab82de41e,0x44d8ad63ebd7,0x827f70273753,0xedc349d18f65,0x1a108a5130743,0x2c13088fe33d6,0x47f23ae48f224,0x71845daa97caa,0xad52d5e5b6dce,0x10060f6b58fd1b,0x16fc92460cb78e,0x2003211ecd0862,0x2b5265322f54aa,0x390612e03ba06a,0x4912a66e49ac90,0x5b3dda5d08c87c,0x6f1b7a0b97fb40,0x840fb25fa496af,0x995738b84d2a52,0xae14b33f285f62,0xc161ec7b7bd821,0xd262b5e79fdbdc,0xe057149b7c2804,0xeaaa7547e89d70,0xf0fe2771acf2ea,0xf32e24d19d5e6d,0xf1500742ead4ec,0xebacdb2d6495f1,0xe2b714166a822a,0xd6fe3a1f8fca41,0xc921ef77470c2f,0xb9c5b7fdb238b2,0xa986905e46521b,0x98f2f421477672,0x888588b11ca018,0x78a24cee4be54c,0x6995f15a9a0cd3,0x5b96dd21573476,0x4ec75c7860ee16,0x43387e8ccd689d,0x38ed3d5a13c163,0x2fdda239140261,0x27f9b21304afb8,0x212c0129bb7787,0x1b5bdf14eb8e2e,0x166f17c7ad3688,0x124b4eacab226b,0xed6fdefed1197,0xbfa26ae8a3353,0x99ebfae3dbe9e,0x7b0effb818ed3,0x61f21c5590f2c,0x4d9f8515134e1,0x3d4322c9caa32,0x3027efe9e6b0d]
scoredMarks money64 [0,0,0,0,0x3,0x40,0x284,0x1488,0x8f63,0x36b72,0x128a98,0x5a5b68,0x18fb6f5,0x6527319,0x17983ccd,0x51a7dea0,0x1076a78ae,0x31bb8ff9d,0x8d3ed263b,0x17a819b81c,0x3c01f79d21,0x907faefe02,0x14b2be6fe6e,0x2d41903bb6d,0x5e9aa7cac41,0xbd7230dd3b9,0x16c12a16d141,0x2a09369fcada,0x4ac3a743bbfe,0x8034bd6a1c98,0xd43f82d84d52,0x153a89feb2bf8,0x20e090c77b327,0x3154c6d450026,0x47c9f8845a358,0x656c5abffad39,0x8b3e6f0b5ede7,0xb9f08ca15b02a,0xf1b8002e48fdd,0x1322bf6a6f01ca,0x17a2ea89327bdb,0x1c7e83d5eb3131,0x218d6ab20a8d04,0x269f2c417b9a63,0x2b7e74215987a9,0x2ff539f0c7edb3,0x33d1287bba31cc,0x36e7b1a838d6ce,0x3919509e9f61bc,0x3a539e6a3f3013,0x3a920cd705fdb9,0x39dd4dec918c13,0x38499ac35103aa,0x35f42b94d689a1,0x3300416777db77,0x2f941fd73c3593,0x2bd6468af8966d,0x27eb22e27d6253,0x23f358bbd699cb,0x200aa9698fae91,0x1c476d354f3098,0x18ba877b6a36f4,0x156fb77d442307,0x126e276330712d,0xfb91df4591d6b,0xd50bca8aa8754,0xb32b985176a05,0x95b09b4a7773b,0x7c4767aa253d9,0x66919b5c8180d,0x542c1bfcecb6b,0x44b3e25820a1b,0x37c97b42567bf,0x2d136d72c7af3,0x243fb64de8fdd,0x1d048deb2cd4c,0x17209e8f9f762,0x125ad65024b6a,0xe81f35a520f6]
end Q18K2

namespace Q19K1
scoredMarks money16 [0,0,0x16,0x25d,0x2ceb,0x29342,0x1eab4e,0x1324791,0xa44a898,0x4d2f4871,0x203cb55a0,0xc1d63d62a,0x4231a7be8c,0x14b5f73779a,0x5fa80f0220f,0x19a0d2a5da79,0x667ddbce3e1b,0x1801d8dbc7c99,0x54a73454455f0,0x119d72d8d146da,0x378c60f2ab7099,0xa662c2497c3f9d,0x1da9a3d581aa15b,0x50c2d6d7130ff66,0xd2538cb8aca4a66,0x20cf690b72a6756c,0x4ea02d2d271163b4,0xb5334528ff7db15b,0x19237268b780311b6,0x35d29ef522f81895b,0x6f4d4362964aea3f5,0xde95c2b1ae3e41881,0x1aefcd2202753dcda7,0x328e94f3a948d84206,0x5c13e460dc4a0f9b37,0xa2e5f8a9e508bcc0fb,0x11838f48e08aa822f26,0x1d52d3001504e8b2125,0x2fd4b8444ab3f44610c,0x4c143d1627bb35012b5,0x761bebd1e823332da81,0xb3201931089458fd0b4,0x109a160a4431767260e7,0x18182346846ee6c9a228,0x2240ac67b8912d92417d,0x2fbd7c1fd55a3cf6ff8b,0x414b22546ad1bcbac480,0x57b50c8dd396a6c792d3,0x73d065feb998fc8f362d,0x96760a035223968defc3,0xc07be70936f570e7731e,0xf2ae354e47a253e60186,0x12dc8dd60955519d28ca9,0x17271593846d432adaba8,0x1c13145687260f5f8ec30,0x21a71c3b2437192adf516,0x27e77c14c0010af5d3c98,0x2ed612af7d309eef2e493,0x36723165f4f7470ddefa7,0x3eb88e7c5501f80fb9827,0x47a3478fc6c64a3d8b283,0x5129f3f8b53b414d52f54,0x5b41c63126b51e767be7e,0x65ddba431a4638ccc229f,0x70eece3866f91b249043c,0x7c6440d171853ca17e158,0x882bd2b14cb9eadd9095d,0x943206d38e487060408d3,0xa0626068a320eb953c879,0xaca79dcfe6af0bf42a28a,0xb8ebf1e03c5bde39b19eb,0xc5193d96713e82f880247,0xd1194c493fe695ad3f576,0xdcd613a52fa5ab35d9069,0xe839f7300f87dcaaa4f7c,0xf3300d65aafd17881cf63,0xfda46330ea0accedee381,0x107843a060bdbcd751b72a,0x110be3d635851118b2987f]
scoredMarks money32 [0,0,0x1,0x43,0x501,0x490f,0x362a1,0x21b902,0x12124e0,0x87e6168,0x38db2e22,0x156d7cbe5,0x75892ea8e,0x24f423ebe3,0xaba87336b4,0x2e4ac40a2ad,0xba7b63985ca,0x2c07a98dfc08,0x9c98bb136550,0x20e2d0f83c966,0x68b7fc0912ee5,0x13ce50cd470a99,0x391a64c8c9051a,0x9d36fd09494e6b,0x19e31b529965b92,0x4163843ff4b187e,0x9ea235dbab14e26,0x1723a03f539ae698,0x3407bbbe34a4622b,0x70e0c8f0e67053bd,0xec94dd6518373266,0x1dfa125770f3df489,0x3ada76276f76ce395,0x70053cf9de9820cc8,0xceeddf4ada79877d9,0x1735979c24063309a9,0x2880a94182ddede84b,0x44cc0a4fc7598b7526,0x71d8cd57a23507357d,0xb7b4f86d785429c846,0x1214f883f3655aaf22f,0x1bd0e56af963a5bab09,0x29d5810ce2d10ba3ab6,0x3d901f80d0568635b33,0x58b9092814b210d83fe,0x7d53c2e3f27f082103e,0xadaae4dd51da5831d24,0xec4735075e51e3d16a3,0x13be230d7bcf3d2325fc,0x19f54a73daaf083a2858,0x219826471472cd43f9ed,0x2ad442c80d1524d8f2dd,0x35d514f650e044710385,0x42c2a03f51a19d9c2922,0x51c0379e9414007a36d7,0x62eb647f551350f75449,0x765af94869bed83956aa,0x8c1e52418705ceeee4df,0xa43cc5d3955ea0d028cb,0xbeb544c97be130b55dfd,0xdb7e2b77a7ab3747771b,0xfa8544a8c16543f32278,0x11baffe2000844318489e,0x13edbcc25bc8a9c412008,0x163deb63d8f86432ad142,0x18a8803b55e683029ecfd,0x1b2a0fc54638cce92ac96,0x1dbedb10fde886275d656,0x2062dc2c6c080b9ca4fb0,0x2311d214e8af5a40f5f4e,0x25c74c27ebc947b96bdcd,0x287eb55d9b2deb26b4aaf,0x2b335fc68a299b4f036a7,0x2de090c5aacf84c4cc72b,0x30818e4dae2548747436f,0x3311ad14156e03e75a700,0x358c5f4e1f8c7e83d82ae,0x37ed434273ba2bbf7f416,0x3a3030de028bda750995a]
scoredMarks money64 [0,0,0,0x7,0xa4,0x99e,0x73eb,0x49412,0x27d5f4,0x12ff038,0x80fe208,0x314ea564,0x112471068,0x57707fab0,0x19bcf8cdbf,0x70962a2e7b,0x1cbc39d8735,0x6e09cf3cf8d,0x18cb38c26113,0x5471de253938,0x11090615c69f6,0x344159090184f,0x98b8a40cf8ad6,0x1aa3e2828f3bda,0x47273d0becc6c9,0xb63777e7434da4,0x1c03689e041f921,0x424b3363fb0a451,0x972a07ba588ca3d,0x14c960277d5f30bd,0x2c2fb2c507ebed2c,0x5adc49c46d8b5ee5,0xb4f22e5d5ba10b17,0x15d5eb21eb54bf9c0,0x28eb0feab7865ce74,0x4a7e255f0021ff2de,0x83e0b95546cacbe4c,0xe33e04fc77d32b8f3,0x17d76aa72589e5dd15,0x2705e398c39e077e46,0x3e54a3749bdd058af3,0x613d16fec862ebe422,0x944889d37119c7469b,0xdd379f37917b26017a,0x14320b79c92613a1ba9,0x1ce8075a8f264882098,0x2893839645043fb2e3d,0x37e77bbe1dc07120cca,0x4ba90d5087fe31d5597,0x64ab6998546c5d7c688,0x83cab0d2e4d0d5fe704,0xa9e604233d8a5f12210,0xd7d92a1a28f72b9b3c1,0x10e762289decb5973770,0x14e7efb2aae1b6ef67c0,0x198a0232effbf9c4fbc0,0x1ed6b65c5cb04d5223e4,0x24d53a02e2bfaa07f8c6,0x2b8a93b4667a264b733e,0x32f976b9f94cb8b2270d,0x3b2223c638339549014b,0x440256ce97a4ea3b8849,0x4d9542a22bfe0c94ca8a,0x57d39a88aa740d3f100b,0x62b3a97e64b2a06cf543,0x6e29759ca184783c8ecc,0x7a26ed306544bbc2377a,0x869c1a45991ad49dfb73,0x9377594ccc6a435e426b,0xa0a5901e932009b7b058,0xae1263dcf715770a5f58,0xbba86dbd140876c8ce02,0xc951702314a74aaef0e2,0xd6f68e3fa58d42279940,0xe480884073b30e3a9d28,0xf1d7fd23b04dfca043f5,0xfee5b1a1350112bdaf74,0x10b92d9e1122c22f900ea,0x117c9626c28e6c6c02637]
end Q19K1

namespace Q19K2
scoredMarks money16 [0,0,0x4,0x67,0x619,0x4674,0x2933b,0x142bc1,0x878c0f,0x31c6100,0x1038bc92,0x4bfdcf5d,0x143047dc6,0x4e85223ab,0x119685477f,0x3a6fa55fcf,0xb4f0c92dcc,0x20c8845b092,0x59560eb071a,0xe5ab24e81b2,0x22ed127c26d4,0x50a94dcff696,0xb147e6dfcece,0x173adb4d20da8,0x2e8f041b252f0,0x59624fd23ea88,0xa4abb2163bb3b,0x1239ba58999741,0x1f1260c7142257,0x33128ff3b57ba1,0x510bcaa1935b36,0x7c52e7657d0fe9,0xb893b8d7fe4c1f,0x109852dc099cd96,0x1727fba51801754,0x1f5fe7c9b9207ac,0x2951a2e39022c77,0x34f11e9a3a90470,0x420f77fdc8dea7a,0x5059292c0710089,0x5f586d4ea8eceec,0x6e7bfba25e3d937,0x7d2187b04702355,0x8aa2cf446cce835,0x96638d5c98d85d4,0x9fde83e7be43f04,0xa6affac0357f2be,0xaa9c84769819bed,0xab9376a7ecd868c,0xa9ad2a5651f8832,0xa525a9631ad3c2c,0x9e54d1df1bec00f,0x95a523ebfe02a6a,0x8b8a6589974ff56,0x807914d491ce04f,0x74df56163f25c88,0x691fb9323aa10b4,0x5d8de7ebd8adbab,0x526d15638d815f7,0x47efe2bbe1c01e6,0x3e395c2ba8648fd,0x355eb107b2cee97,0x2d6953646187d2f,0x26593bd2c173726,0x20271f5b32beb0b,0x1ac67668bdfc2d1,0x162741536092310,0x1237820f975fe3c,0xee46a5675538cf,0xc1b42ca51834c0,0x9ca12bbb9f5a31,0x7e011c5f9fa6b5,0x64decf202bc77e,0x505e8c1f4a6205,0x3fbe8bab9fcf47,0x32563e8967b61c,0x2794ca0491ed0f,0x1eff080035eee9,0x182d4893148aeb]
scoredMarks money32 [0,0,0,0xa,0xab,0x7c5,0x4879,0x2364f,0xed9da,0x5749ce,0x1c7eb3e,0x85dc453,0x23b30fa2,0x8b83af57,0x1f6d96eb4,0x69194a9fa,0x147c9269a4,0x3bdc6558f1,0xa4867f93f0,0x1aada9ad469,0x418b816b0c1,0x98edd2b1aac,0x153b9dfdc2ad,0x2d03ab0e2f68,0x5b44b523bbda,0xb152a0aa4909,0x14ab8887c4a4f,0x2511a5a07cb38,0x40052113858a2,0x6aa13a1a21121,0xab8149bea6406,0x10ab80e1393aa9,0x191887f2ed75ec,0x249d1dc5a9e13c,0x33d2af6bf04842,0x473b7a3c6ff4a3,0x5f2d4510838d74,0x7bbc345a3d1d6c,0x9ca910fddd3cc6,0xc15667124d834d,0xe8c740e0918c36,0x111a8ff72dd83e5,0x13a6821c454b38e,0x1614e01dcbdf7f2,0x184a40a399442fb,0x1a2d7f73081fcb8,0x1ba9c8f609a9c4e,0x1cb02df2be34d6f,0x1d389456bce4de4,0x1d41f3bb254d325,0x1cd1e66daa16039,0x1bf3ad9df6e59ab,0x1ab6d59010f4779,0x192dac1bd6e35b1,0x176bb8eef42a5b6,0x15845e031ad87b8,0x1389ba445734b5a,0x118bdb37d66890a,0xf983ec434d0c99,0xdb99d66e6f5a87,0xbf7efa7e35cc58,0xa589f4a90f983d,0x8ded4eb1d66bf9,0x78bd493e856520,0x65f5e9064978fa,0x5580cb307a6acc,0x473a6fa44c7e73,0x3af6cc101a3183,0x308515e483c39a,0x27b2c4d9cfbc65,0x204ddc21c6baa0,0x1a268fae76ccc8,0x15105e61442764,0x10e2baac6b0343,0xd795a148957e8,0xab441b823a0dd,0x877a30fd22ffe,0x6ab98dd67afd6,0x53bd106cab3e3]
scoredMarks money64 [0,0,0,0,0x13,0x103,0x9aa,0x4cc3,0x20b04,0xc2ef0,0x408d3e,0x1338ff5,0x532e288,0x1499c1fa,0x4b476957,0xff34542f,0x326d5449d,0x955a98bb9,0x1a012af929,0x44622545e8,0xaa49a3bf7b,0x192b5669504,0x38ac52f23f7,0x79c98c0df3d,0xfa4ed10dd17,0x1ecff9f735e7,0x3a42c84f1465,0x69eebb2cbb82,0xb980b41bc1ac,0x1394cb83011b6,0x1ff04c3631439,0x325f9f6a1f777,0x4cea0557c6a06,0x71d14ba4bdf5e,0xa367e8235abdb,0xe3d52d41b5464,0x134cb93278af80,0x19738de79fe0eb,0x20afb0eaf97d57,0x28ea68e9014122,0x31f69791627f54,0x3b914ad896745a,0x4564e42a35c6dd,0x4f0ea8dfa9a7d8,0x58262a7668a4d8,0x6045a5943907cf,0x67124d3968156a,0x6c437b9cd3f2a0,0x6fa7f218d481f6,0x7128a22cbfa7f5,0x70c8d9caba88d9,0x6ea40a3dcb5cd0,0x6ae9aae57642b2,0x65d7e5a52d4e24,0x5fb5c72e0a8ac8,0x58cd9cc65589e1,0x5168041329659a,0x49c801e2f29077,0x422844cc34147d,0x3ab98f21c14a2a,0x33a225a39aa240,0x2cfe0eb834ef35,0x26dfe7b3e319ed,0x21521820b46e82,0x1c5832f0b8c78e,0x17f0601847c14c,0x1414b3f789de8c,0x10bc63c2ee01ad,0xddcce084f5973,0xb6a545851ea37,0x959072f003ec4,0x79d27ca6d5d08,0x62b850f72d233,0x4f9b93db46bf3,0x3fe4e456a5cac,0x330ce42ee6f7f,0x289c518cd5eb4,0x202b773991860,0x19612c7698cf7]
end Q19K2

namespace Q20K1
scoredMarks money16 [0,0,0x5a,0x92f,0xa99b,0x97ca1,0x6e475c,0x4336cd5,0x2339144d,0x102c90014,0x69b1d6085,0x26dc6f1117,0xcfd739dc42,0x3faf2d5ba48,0x120307883461,0x4baf6344a148,0x128d3e546e972,0x4436b956059b2,0xec165f65db961,0x303d09a248e627,0x956dfe65e29050,0x1b7dae73590dd77,0x4d171993a26e610,0xce6b91029ee2743,0x210e4172a882246c,0x513388b1b8c50b90,0xbf954f059846546b,0x1b2db4f50d92795b2,0x3b707b96322fd1618,0x7d6e2b985964c474c,0xffbc8c9df09a2775d,0x1f86b7d29b7253dac0,0x3c3a634bcc4eabc6f7,0x6f91ce3afb462d172b,0xc89fc3e1b2fa85deaa,0x15e8f976f50d2c574be,0x253d50a8eee35b90cb6,0x3da0702070d3d083ba7,0x636470a16aefcc1ee54,0x9c5f8bec15c5d7d28ab,0xf036c2853efe234fc67,0x168a02dd41a8ee785863,0x211947c2708ad6689566,0x2f96723afa12b75286ba,0x430be2a867545f3337bf,0x5ca64e9bc7cd7f781aca,0x7daf8a11927bd78b6d26,0xa78717ecff501fae2d62,0xdb98e42d95c28c48d8b5,0x11b52b43714d916641ac8,0x16818ee4aab4f1a293223,0x1c33b573aedff77f3cfcd,0x22dea4ffc4b769475659d,0x2a92cfbb1a626568729a7,0x335d893c07ddfd47a9f27,0x3d48912cc49c2d49ad24b,0x4859b4e2b3c9af1be4b1f,0x549288fa1cab30abaaa06,0x61f03c2a528c76cda5a4a,0x706b84a10f541f5b967f7,0x7ff8a8e27693dc39152ec,0x9087a429f4de9f7b55a3c,0xa204649bfcbae41fa1ee0,0xb4571f9422be07c24825f,0xc764b687e92dd0a3d36f2,0xdb0f25e92e9e92b3250d1,0xef35f7970dc0c25401f20,0x103b6b3d87bf8083e86fe8,0x1186d4e42986bf5e8ba9fd,0x12d348ea874c51b7f9221b,0x141e6787676be05054676b,0x1565cb3f435688312cb6ab,0x16a70fc76a1580b40adb04,0x17dfd94ad373ed1a7370f3,0x190ddbf7b2175fdcc7dbd4,0x1a2ee3917d5b4907343971,0x1b40daa66aacd0cc1d3043,0x1c41d10314e391120100cc,0x1d3001159a84370bab4f02]
scoredMarks money32 [0,0,0x8,0x102,0x129c,0x1093c,0xc013b,0x74df21,0x3d3b4ed,0x1c25fdfb,0xb85fef80,0x4405fc3f5,0x16d6ecbf7b,0x70934836f3,0x2009d254cf9,0x8791d6031f7,0x217ce8fbed96,0x7c2b7bba8419,0x1b1a2a500c06f,0x5974472aae77d,0x117eaf8e9d2a9e,0x340ba9770105ad,0x93916ee8895588,0x18fb2054e03db3b,0x40c54b49063ff8b,0xa1116a371b0a13c,0x180d37aa658cbb41,0x374cea7744f98517,0x7a8b86e0298f93c7,0x10617b608e5cc9604,0x21db8bbade817d72b,0x43b6ad609260decf3,0x8330921362fa934cf,0xf67ecbe8729efea2f,0x1c1a29c85c72dda0cf,0x31d10bb73530e9ee8e,0x55e76359b87a627296,0x903bcb760eb6fd588f,0xec03136a7ebe1b681c,0x178b59e9a3b310c6b09,0x24b0a3a6efd9bc61cde,0x37dea96050cb9106f42,0x5334855c1e7d6ec2025,0x794b6f8b5c66803a519,0xad3af7f538b898688bf,0xf2967867be43e69e0c6,0x14d62e1f2538fd3c6f68,0x1c204c02fa52fe700fc4,0x2552711f8807c240f1cf,0x30b9c4b2e6bc384a6e71,0x3ea3b56ad71b79c951ba,0x4f5baad206f999423785,0x6328b8823d695fed252b,0x7a4b6eca3e6d0c123114,0x94fbdd51bfdb43703a1e,0xb367d4be44e092b96666,0xd5b16e3a383c68aede78,0xfbeddc1995725b52d405,0x1262485c4e6c592c001e0,0x1544e71b6f0ce6d9c550f,0x186560138ed6fc17f1853,0x1bc17011c02ca597a1146,0x1f55f0ff3c633346089fb,0x231ee55400bb0eb521e4a,0x271787e854949a5e386e5,0x2b3a5f1544dd84cc4fcbb,0x2f8151db183e4d8f14a20,0x33e5bdca4bcd8dcf91a24,0x38608cb5c5e185eefbb6f,0x3cea49b3af8dd8bce7f04,0x417b3583248bdde7a20d1,0x460b5ae44b7a7db8f474b,0x4a92a3a8491cd84b450ae,0x4f08ef230ade99cd59032,0x53662a40375bea0cbe0a1,0x57a268e6029c23263865e,0x5bb5ffbb70b022f60a705,0x5f999d040208382dd3905,0x63465f327742e49d695d0]
scoredMarks money64 [0,0,0,0x1f,0x26f,0x2357,0x19fc6,0x100ba6,0x887a3d,0x3fa6216,0x1a6e26c4,0x9e3b725a,0x35dfc8406,0x10d3d7b9d4,0x4daee2448a,0x14d3ab3a7e9,0x53703a6cf03,0x13998c19c5ae,0x4560f00df001,0xe81ab717387c,0x2e02ab36e85bb,0x8abd521a1e2d4,0x18ebe43685c744,0x446cb26b42243f,0xb3d91f266cbbb1,0x1c567c740b5cf64,0x44a4c0253c7fda6,0xa006c2ef2edc158,0x16794ced7aee2ac4,0x30be015f58841f5c,0x662b9fbebdec56a5,0xcf3d17380f77f3fc,0x1973c237ce2571395,0x3081c7cd9854644db,0x59c04f6c625a9aae0,0xa162de4f9835fc9e0,0x11a4a95590a0f72d2d,0x1e0c4584fa171a6405,0x31deeea63fa27737b4,0x50bbba99e5b96deed6,0x7f962d734d18bd824f,0xc5007258fdd7e42a3c,0x129727e64f402aa46f6,0x1b786b2e6edfc2ce725,0x27c23f4e7582a8a83ca,0x3868d9923bb904fdec1,0x4e85314d29d52584fdf,0x6b51c01facb14e31b50,0x902505b397b92430262,0xbe6a057cdf5acc96425,0xf79726ae0d2e5feaa16,0x13d2400dcf6f2eab7f0c,0x1907ead61358c0048513,0x1f3012d8b78be4881ab3,0x265e75ca98f987cdee1a,0x2ea45c255f671e02a0be,0x381017740b8a52749340,0x42ac934988a5dce9a850,0x4e80f990101d9d251adc,0x5b906ad3d9edf80a7a77,0x69d9cb98ca5fcda0d3be,0x7957a838c0d2b8a89b7a,0x8a0030bf240b14e1d8c7,0x9bc54d6c6d9b0794d6f3,0xae94cb043ecae4ab533e,0xc2589c15af78a880f146,0xd6f72a9d45ef7f1a612f,0xec53b44af5b21099d58a,0x1024eabca84e9006e78cd,0x118c61ac14e62931757d2,0x12f9602798aa2fa0aebdc,0x14698bbc34cc7bfd1558b,0x15da758a35aff8ccc629d,0x1749a0b496819e91e6a88,0x18b489523ad015f1ad175,0x1a18abee138bf0d17d130,0x1b738d766b41ef6acd940,0x1cc2c35029155722c85a2,0x1e03fb26ea7f8e0111b8b]
end Q20K1

namespace Q20K2
scoredMarks money16 [0,0,0x13,0x196,0x172f,0x10530,0x95106,0x474050,0x1d3b30a,0xa7d6da7,0x357bc126,0xf5189c65,0x3fbac1246,0xf2b635cd3,0x3542ddde13,0xad72574d30,0x20ea25aec97,0x5d9b5b9613d,0xfa5a775dc5f,0x277f2c86c439,0x5e65d709eb32,0xd63b4cf6dff5,0x1ceddbb4f5168,0x3ba567ef52a26,0x759bc5e542533,0xde35742797416,0x19307c8190de64,0x2bee77ad1a547a,0x49c9fb8543ee58,0x7788d4c0d111eb,0xbb031fb593066f,0x11aed6fe7776e55,0x19e694bf8df6244,0x24c597e3ece87de,0x32a8349155b55a4,0x43c929840f6ab93,0x58322e27d4a5850,0x6faf560af445cbd,0x89c7cef55643d2b,0xa5bdf38316ae35e,0xc297a83eba63ef7,0xdf2eaa6ff3a361a,0xfa47219d9a6178b,0x112a9afa84f2c699,0x1273da253c0f9851,0x1371fea61ff3ebfd,0x141b412f752733db,0x146ad7a546ed1d92,0x146104878c3dc9c7,0x1402ad0fcab9bcf3,0x13588fd6b3fefbf9,0x126e3eb4bd7f0e67,0x115100c5930f2dc1,0x100ebddb276c422a,0xeb50d091d1277eb,0xd5076661a78dbc2,0xbebeea5cdfc7f3d,0xa908b36e6d4291a,0x94567e5bccf38cf,0x80fb3d1530288bf,0x6f2da791c4dea0c,0x5f0be40e1935ad7,0x509fb5e49c0da02,0x43e2c2af3a387a5,0x38c29e4be854a68,0x2f246b9d7f201a2,0x26e7f786aa1fbdf,0x1fea4548fe6a3ec,0x1a078fb86ca68dc,0x151cca8d06721d4,0x1108b39321144e6,0xdac8575444c689,0xaec5e16a15552c,0x8af697f4d8a1f8,0x6dfe0a2fb673c6,0x56ae9251da85ff,0x44060edd571e78,0x3529e1ddbd3385,0x29629da1d8d4f0]
scoredMarks money32 [0,0,0,0x2b,0x287,0x1c65,0x1028b,0x7b616,0x329b43,0x122e3e6,0x5ce8796,0x1ab37210,0x6f92efe4,0x1ab31902a,0x5e530ab97,0x1354fe95f5,0x3b264a14d1,0xa9a03625c1,0x1c9c02bc424,0x48e89ab7a0a,0xb00443f1f76,0x193b5258d93f,0x371ecfd2a3a0,0x72f54bb626d5,0xe560d23d194d,0x1b6b9aa2993cf,0x325d1848cdec6,0x58fa574ad9e2c,0x976fcfdebd6ff,0xf8a591465c72c,0x18a6118d841e30,0x25d044f147ce5b,0x382c80dd075322,0x50e5ea1f2112a0,0x71102a8f0ce427,0x9981585e1fa176,0xcaa90adc6e3f53,0x1046a6a123387c2,0x145ffc025483b48,0x18ded97e189e909,0x1da09aee0708b94,0x227972f2c94cd31,0x2737646c65755a7,0x2ba61f835e42491,0x2f93492e8c8943b,0x32d2a24e8d9d6d9,0x354189e5d737f1a,0x36c9728e8123e4b,0x37610f638d7cc29,0x370c2ebd2747ca1,0x35da67aae5679a2,0x33e4e2381b1f4a4,0x314b95c88a8f8f3,0x2e325b90cdcfc7b,0x2abe27e52fae06d,0x2712a876291f39a,0x23506ce58db774c,0x1f93a733b14476c,0x1bf37dca981b922,0x1881db3386d77e4,0x154ba011191e5a3,0x125919f7e412261,0xfaea3bfd22f96a,0xd4d58516779553,0xb33c65c39cbd47,0x95e98c499ea4d6,0x7c92c4ab23c363,0x66e0eac1c12659,0x54766416917e3f,0x44f42f82ebb128,0x37fdab40efda78,0x2d3b3c331f95f0,0x245c05351039ca,0x1d16dd1ee57d75,0x172aaf308b02b8,0x125e6ce471590e,0xe80b28163d991,0xb6739c8d74744,0x8ee304ede95fd]
scoredMarks money64 [0,0,0,0x4,0x52,0x3c4,0x22ec,0x10ea4,0x70a30,0x290d0d,0xd4c8fa,0x3e04cc5,0x106ca0f0,0x3fc26f64,0xe45b561c,0x2f7197678,0x932431614,0x1abb1e8add,0x491ceeae88,0xbcd7aacbb5,0x1ce11e8eec0,0x432221742bc,0x94a519f11e3,0x13a395b1c058,0x27b8631a9ba4,0x4d02f2e013a2,0x8f64b33840cd,0x100d539adc125,0x1bb2f9869bfb8,0x2e1d336822533,0x4a2abb327820c,0x7361bd1c8dfc7,0xadd457aa80385,0xfde468247ba4e,0x167e43c23f1030,0x1ef97dddb3b401,0x297a1e48fe1a2a,0x360ed879df95e8,0x44a2c709c24cf9,0x54f7fe7a66db05,0x66a618f5cad0a3,0x791d81515f24e9,0x8baf929fef390e,0x9d9add792ea6c1,0xae1a3414a8626e,0xbc74a6931846a2,0xc80c717a0c8706,0xd06b0fe3e2b09c,0xd5491cf6f45cd9,0xd69159c671d16b,0xd45ee331cc4e48,0xcef744fafa5035,0xc6c18a9cc4430d,0xbc3ba66d8c02e7,0xafef84a1ff4839,0xa268ed022892bf,0x942d0549d21e1c,0x85b3ea793df299,0x77648172b3413a,0x69925a9c0cb856,0x5c7d56519a9232,0x5052a0eafcef97,0x452e993ef4946f,0x3b1f3e68281f2e,0x3226d330ebe75e,0x2a3e79ffa51baf,0x23589fcb7cb699,0x1d631d737858bb,0x184903f2d51a8c,0x13f411644cab2b,0x104dd31467e1b5,0xd407cb67aaffb,0xab77ecfc4f4bd,0x89fe722ccab95,0x6e895bb094bab,0x582507acb764c,0x45fbdf33b5642,0x3754f03637a76,0x2b91d6167b718]
end Q20K2

namespace Q21K1
scoredMarks money16 [0,0x7,0x156,0x2188,0x25c69,0x210678,0x17729ca,0xdf8aa13,0x72923a00,0x337a1dff6,0x1494c9b8c0,0x76938334fd,0x26d62537995,0xbaa42edff46,0x33c50d4f0835,0xd56f15082364,0x335a36fe8f62d,0xb96b67c959669,0x276705e4900da3,0x7e98f9a60e2905,0x18191a8b7dc0d3b,0x45c49168bcfc9ec,0xc07fd3445dbf3cc,0x1fb59522bd45b2cc,0x4fffae4c3bdfcb6d,0xc191e211b2299553,0x1c202c52db9b9eb5c,0x3eed2f319dc76f656,0x87b2b109a239baf99,0x11a734f34ecd1ec97e,0x23839b3825c7a10d3a,0x45241a648b5b3c1e89,0x826ba276d1080c3128,0xeea0fe5bb80faa9e7e,0x1a7f9518dc8b58f59aa,0x2dc3ac83b2f1515ac2c,0x4ce82fb849683da0d31,0x7de18d6ea3c60d40a37,0xc8e02f6f2be31bfcff4,0x138ce68f8476873bf621,0x1dbc80305af657a4309a,0x2c37e19efa9aeb762af9,0x405790ed323df0dfd59a,0x5bb2b4c7191fe4f91832,0x801cab496d6a46a3b608,0xaf9eb747a4fbf659223a,0xec6dd09e14f8bc8a3dae,0x138dd06f1839104060cbd,0x1974d39ae409402317711,0x20a1b1dcfd94bdb5af99c,0x2938c9a5af69352979a7a,0x335be70b25de212fcc30e,0x3f292f79fe4cacaaf5ef0,0x4cba2760be359c91f958d,0x5c22d74d935a431c0fe2a,0x6d7113a3fab74825ee47d,0x80abe910b5c54d452c291,0x95d32ffc13b2822696bc1,0xacdf49c899151fff071fb,0xc5c10addafb964fc7805b,0xe061d3a3bfad83874fefe,0xfca3d8666bc5a94d8c8a6,0x11a6294c86dfff8f69608a,0x1397363ce61e66c42bbf2b,0x159a6328548a8968362e68,0x17ac641e465e22b003baf7,0x19c9aed522ff232967f1ef,0x1bee86e1b3bd3f216f2775,0x1e1709876962beb317bbb5,0x203f3932d9942479001a67,0x226308e4d5c31b85fef7bd,0x247e67e61d539ba11b09e4,0x268d4e03c88bb83335d64d,0x288bc85a218dd723dfabbf,0x2a7606691eb8f833a83e78,0x2c4866eb509da969747630,0x2dff83c41f78e794de5a11,0x2f983c61adc9df2a63007c,0x310fbe20edd74b69b4a5cb]
scoredMarks money32 [0,0,0x23,0x3a4,0x416b,0x38f89,0x2859e4,0x1805590,0xc5133cf,0x58b3bbcb,0x23917db58,0xcdbe337b3,0x43b89e088a,0x1475e100053,0x5b6969b4dfa,0x17bad968db17,0x5c189a260362,0x14f767e817bfd,0x47f549f69085d,0xe9809deeb4781,0x2ce9f648a7d0c8,0x8375d64e26db3c,0x16edc7c43a0a386,0x3d2580a2f5e780a,0x9c26bcc96eef607,0x17e965990b3931cf,0x384ebc338f3d9ed2,0x7fa4976f173fb160,0x116f793d86c0c03f4,0x24ca18e68e303c68b,0x4b0b499d144ca1e05,0x942a75a799b257767,0x11b7b1ebb6da983a10,0x20e2ad93aebb0c4b62,0x3b46ed7843909db0e0,0x67ded1c9e3a66bd72e,0xb11c2dc77abf39a552,0x126238813badc61a694,0x1dc3bac332dcd76cb8e,0x2f06167348efd42c53d,0x488e4b9ac9d9a034520,0x6d6eaf8ea090b6d3496,0xa17aa575d6e9c8b18b5,0xe953118caa054203789,0x14a68ebf0738a18c66a4,0x1caf401e3f5d4b0ba981,0x271dcf895e64e20b47af,0x3469addc7d09d172b454,0x45105cdd69709b3c0a19,0x599213cc4b494e48e1d1,0x726e11423eafa992989f,0x901ed02d80638252858b,0xb3165124876f6069ab36,0xdbba9f5d6528e3d24409,0x10a62ac5f5ab47d845640,0x13f539241701a3b809cbb,0x17abe447c8e36f1b86df1,0x1bcbdb41065f8332e8727,0x205556c50a8eb1fda0b9e,0x25470b011724fe02a379b,0x2a9e2205c4868bf9bdb45,0x30563f3f827358e62d058,0x36698c0bc3821836d927e,0x3cd0ccd806fabe734a9c1,0x43837d7dcd7775520560e,0x4a77f2f1e47d83d49e24a,0x51a380125c3484b3fa2d4,0x58fa9b84d0117c5f9ade8,0x6071052ce459067ea4a72,0x67f9eaa31c347eb05b50c,0x6f880afdd1ba7f2266bd9,0x770ddae93b9a26ac4fadd,0x7e7daa404e24e0fc2a9bf,0x85c9cc02b750cf29c5cbf,0x8ce4c0bbf946abb799838,0x93c1627272bade8cd6daf,0x9a531053c1759f9bcce5c,0xa08dd7d87bf8aecbe6083,0xa666992f1a0b537ab4a7a]
scoredMarks money64 [0,0,0x2,0x78,0x8ae,0x7ae1,0x58523,0x355952,0x1bc10c5,0xcac07f1,0x5275d134,0x1e3b7de90,0xa171880f7,0x3173e45c19,0xdffb5d5a49,0x3af095d0a3b,0xe7dcc940514,0x35808dcaebfc,0xba1c90aad526,0x2641b2a607f1d,0x775535aa5bf60,0x1620486797395f,0x3e95f8ecc6118a,0xa92dd6a10a4c14,0x1b5f2b1275ae1ca,0x43fc2ccf227cc98,0xa24d25987cba0d6,0x175054bfb1da7250,0x33a9b3a879b097c3,0x6e8973bc376d44bc,0xe4a5cd4fbe64ac1a,0x1c9d0a903915e43c6,0x378576aa7f1a927eb,0x6884aec8a3c926aff,0xbf1506f8124d1e6a5,0x1539b5ab11acf80bb4,0x24b52eadd11f5a7c09,0x3dd4b9f01775101ef3,0x65878a4d539a0235a4,0xa2aa88a36184c4e098,0xfe81299a87736db2f0,0x1852f4fe4ba13ede493,0x2462940d9038e7cf1b3,0x3548ce67cd3af12b5de,0x4c75742580abd4a34f6,0x6b96a6c07b0f509555f,0x9495bc935fdd78d9ba0,0xc990703eaf5bfc92562,0x10cce7ecf377f7b34f07,0x160b4302ae723e02e1c2,0x1c7b28c972d6222add35,0x244362bf72a6dc261477,0x2d8959202f867a42f778,0x386fff0a9efeb2842d52,0x4516cf900a92b10f1c70,0x5398e2a296d8ffe1f68d,0x640c1dbac66bf79a4ef5,0x7680820dfe08781ab3d8,0x8aff9995607653f8e3a9,0xa18c04aa66e018552f7b,0xba212afb28ea08773433,0xd4b3133551fbcc7794e6,0xf12e644f1858883dd290,0x10f789178d4f8ba0e7d2b,0x12f702eb8c9949b9bff5c,0x150ed68b5655787fac493,0x173c29741bc3f7ec16114,0x197bce0d0ce1ec78c8d50,0x1bca4e5987c684a1e961a,0x1e23f6bd78a0502333166,0x2084e0aacd7c13ee14e73,0x22e8fd50a0a549f040a00,0x254c2093c913f85bca049,0x27aa0ca5066c023b5a2a4,0x29fe7e6d9aa5327220022,0x2c453acf2c9fc385ec565,0x2e7a1c697956a7ac9fab6,0x3099215732293068184ce,0x329e7830dc8e1182d90a5]
end Q21K1

namespace Q21K2
scoredMarks money16 [0,0x1,0x4a,0x5dc,0x5327,0x392bf,0x1fe1ad,0xee5651,0x5f9e458,0x2191ff5c,0xa7875680,0x2efcb493b,0xbf8388fc3,0x2cae893954,0x99d72d5ab2,0x1eb7f9c1c5b,0x5b8b7684b8f,0xffa3a69bc10,0x29fa1a905223,0x6821347261b5,0xf4abf09efe90,0x2221d156d3121,0x488e847443c49,0x933daed508b1d,0x11ddb33a2d2faa,0x213f8b5dba021a,0x3b6af0718e84bd,0x6623e0a588b5e4,0xa92783c3f8335c,0x10e4618ed8f3c53,0x1a133c547b23d1f,0x26ef723a52cd475,0x384e74b97501d0c,0x4ef3d61b4256dda,0x6b7553e610f1985,0x8e1d0be84f944e5,0xb6ce3f8561fb457,0xe4f18177eeca193,0x1176cb370ed7dab0,0x14ca9ca399a3599f,0x182ad1da5fdf76f3,0x1b73980473c8c3d6,0x1e7fe001ad018616,0x212c785fb4567ab6,0x235afe6a0d4c34f1,0x24f447997002a920,0x25e9fcad51cf2a07,0x263741fffa4efc19,0x25e06dd28f7c8bad,0x24f1ee3bfed549e1,0x237e97b86388c65a,0x219da06cb210e930,0x1f688b417178694b,0x1cf93b7772034b88,0x1a685908c61da252,0x17cc1bfaea781445,0x1537840cd48b9c31,0x12b9f5126b4dc4e9,0x105f27c6de6d64ee,0xe2f5acb2cb06101,0xc2faf1585d4a13a,0xa629d2753c54905,0x8c873d082286f25,0x75fd52895c71f53,0x6262a14a31c3f54,0x51807d058f5b312,0x431855e52a17601,0x36e80854c7e4816,0x2cad32d4fb30eb9,0x2427aa8aa34af6c,0x1d1b2d6332e82aa,0x175072d810329bf,0x1295bbd509a6179,0xebeffecb22902b,0xba5d28a1b1ec45,0x92916bd256e140,0x72c94040a4236f,0x5987a6654a5c45,0x458e08e4121545]
scoredMarks money32 [0,0,0x7,0x9f,0x8f3,0x622e,0x36a03,0x198037,0xa3c55d,0x39993dd,0x12046748,0x512c8626,0x14c7d072d,0x4e0643c52,0x10e6d4d421,0x36660de03c,0xa36de4b671,0x1cc611eea2d,0x4c4e15a7322,0xbf2ad804ca5,0x1c5e2a6ff1a6,0x4003017860ef,0x89a08e7d990c,0x11a98c98312af,0x22b59c95558d3,0x41683cae581da,0x76669bfa04cfb,0xce3a91c6a5268,0x15a27caca5cc8f,0x230b537e47fdee,0x36da6c76cbbf2c,0x5312235a03a0f4,0x79dc92ad50b13f,0xad5b55a5a61784,0xef67687b12986c,0x14146e57deed4a4,0x1a361e0e4b38241,0x2150202f3d51fe2,0x29428ebcb66804a,0x31d8776ed09d288,0x3ac9bb95c21005f,0x43bf5c17e316de9,0x4c59cd2148bf617,0x54389555b72e390,0x5b0244011cf0de3,0x606bbc3b55065f3,0x643df1f0dca9c30,0x6659794f3d30e0c,0x66b7a20c2232a77,0x6569342596c843b,0x629332306c2de7b,0x5e6a3a1af41a48f,0x592d334bf9893ab,0x531ff1cf1be6793,0x4c86589062c7e45,0x45a059f8323b13f,0x3ea7083124b1902,0x37cabce9e56fbbb,0x3132408c87c7f37,0x2afac4b184daf06,0x25387c856577420,0x1ff79dc360335be,0x1b3d9ae89c1d986,0x170a7080a6fad15,0x1359e9909347313,0x1024c89c3efba98,0xd61caaa8385b67,0xb067fbe85d663f,0x907f88b8dc8e50,0x75b4bfca77270b,0x5f5f8d731771cf,0x4ce2896588ebcb,0x3dad8dd38a879b,0x313f0b5ff12451,0x27246695753eaf,0x1ef9a2535cf4db,0x18689016522c6a,0x1327b436e68617,0xef901f0b954d2]
scoredMarks money64 [0,0,0,0x12,0x12f,0xd36,0x7767,0x388f7,0x170848,0x8378fe,0x29b600a,0xbe9232f,0x31779b56,0xbc4e022c,0x2959da708,0x86e81551d,0x19acde5db9,0x494e54ce39,0xc506477dc1,0x1f442c34fab,0x4b3c4663285,0xac0eb276925,0x176eccebd878,0x30c467635eef,0x612328384485,0xb98af047be5d,0x15478016339dc,0x2592d4ce91722,0x3ff041243462d,0x69018c4c4f6f5,0xa6a73f2afd522,0xffeb0d7758cf4,0x17cb378d390c0b,0x22537594f4ed58,0x3013168d6c5025,0x416e08064285bc,0x569eeb3cc38294,0x6fa64de05c80ec,0x8c3d653fd2de6d,0xabceeec134da90,0xcd7837079da6b4,0xf013300fe8b45e,0x112491da50d2dcf,0x132abfb1350bb1b,0x14fd39d6eaaf03b,0x1687af5ea10d107,0x17b99d67f2932b7,0x18878349d0d753a,0x18eb8f589a26fa8,0x18e5b9c717439e6,0x187b579b8ac878a,0x17b64050ec87639,0x16a3ab290415284,0x1552ec9f2f9c51e,0x13d43978b2664e3,0x12378d4e535fa08,0x108bc84a8b563aa,0xede0d5a1909120,0xd3960e135da7ee,0xba681337ecf057,0xa2bede90af09b0,0x8ce1185cfe3836,0x78f8137665bef9,0x6714803f047e7b,0x57334feaecca53,0x494267138cf70a,0x3d24e0cdd79d7e,0x32b6bf9ffc177b,0x29cffeed65402d,0x224706422645a2,0x1bf28972043c65,0x16aae605a928c3,0x124b11121fdbdd,0xeb129363f3ecc,0xbbebfbe2aceb5,0x958ea4f83678a,0x7682c5b662d0d,0x5d8452c02a8c9,0x497ecf20e9ae9]
end Q21K2

namespace Q22K1
scoredMarks money16 [0,0x1f,0x4c6,0x73f2,0x7fae8,0x6d2afa,0x4bd3701,0x2c3737e8,0x162fae7ae,0x9c3633ba5,0x3d3276738c,0x159a0db704e,0x6f04bfb51bd,0x20b7a301ad86,0x8e863c7bdc0f,0x241032dc17762,0x88630fa8f4764,0x1e3fd4c703e701,0x651f3bd9b25dc5,0x13f90d99d73c370,0x3bdab71534f04d0,0xaa92b20543a0e82,0x1cf6e53a1c8bce5a,0x4b326587036d401e,0xbaf125a849c81e1e,0x1bde29d381d7cf366,0x3fe28fc7169208d11,0x8cfd59e1dc3fdba72,0x12c019c9a42befb67b,0x2686099cd0734cf7b6,0x4c8612c4d486ed68ec,0x9326d33d638596937d,0x11240cc7d5b7e3f0259,0x1eff6359ac216136b2e,0x36737c1d367152bf584,0x5d021909aef5d9933a9,0x9aa2d56178fea9f265f,0xfa7f43977e265fe2072,0x18bbe8f02458b821345e,0x26251bd17666e4371348,0x397ace46fc0e72cfacc1,0x54b56a9b65691bbef05e,0x7a33708ff7b9fb5f2679,0xacb917f5282d6aeb7db9,0xef69d080a89fc49896eb,0x145bb555d4abb67d71664,0x1b362ad47faaa714c0bc1,0x23c3c096e8a46df1cff44,0x2e42eea6c48c9a157bf87,0x3af103030fda4a8874127,0x4a083b8e73c8e9d89a683,0x5bbdefc65d3338b5c1a30,0x7040db9f558338b1e390e,0x87b796fe14d24c6104d31,0xa23f40827d274bce5afb6,0xbfea5fb1aec641f978845,0xe0c0021c7ffb407e386bb,0x104bb182d34520e2d28b03,0x12bca178707046deb9f559,0x155cee8efea31a60ba06ce,0x1829f259dddf10a9298644,0x1b204a3459a8a2a78eb67f,0x1e3be482bcc66486ccf578,0x217811a363d4a7c33141c0,0x24cf977541c0f585a0e809,0x283cc6408a9e6b306d96a2,0x2bb98df1e290c565679284,0x2f3f92f1735d4a3c65d623,0x32c8425598fcdd6f5b8862,0x364ce5a1df4fec8c276b9f,0x39c6b68c4e1dded614d8a9,0x3d2ef34d3810e7e84f3f26,0x407ef3c5056f507a561372,0x43b03f5952a4f88aec8bb8,0x46bca2f14c25252e9daf5c,0x499e46187cf47761ee5da6,0x4c4fbe2865d1c51a7e5701,0x4ecc1e7b6ed4ab216064f2,0x510f050f4b2aff8c1a7c00]
scoredMarks money32 [0,0x2,0x82,0xc72,0xda81,0xba3f3,0x812620,0x4b4b015,0x25d29606,0x10aef6711,0x68f0523f9,0x2535974416,0xc0465e2831,0x3905a135359,0xfa2b6c196b2,0x3fcc5867d8ef,0xf3562be8ae23,0x3676e8d248aec,0xb7d903076e939,0x24afa5d4766c37,0x6f20c31923992c,0x140431fd674c416,0x3704ef6bae6d782,0x9091d042115129a,0x16be40b5dedab006,0x36f10c002f2f8efd,0x7f9ab727b2396250,0x11d64d67e14398c52,0x26796311e6dfd818f,0x50258d6db17bca275,0xa1738ce4a00695e82,0x13ae64ace5970da08a,0x2535cf16c11a6fb5b7,0x44452c44b4393f63fd,0x79ae07dccc5d174f36,0xd2e4d433933c96a337,0x163c9f1bd7033ac8b95,0x248cfbceaf2723bd5b7,0x3a96ce256233c8f2bd2,0x5bab9b763422c94b0aa,0x8c20657a52fb44b0ebe,0xd1728dd48f51f807d80,0x13263a9813c4e2a82f26,0x1b707b9e22717743ce82,0x268c1f1db6474a2dd626,0x3522d82acd6c790b6296,0x47ef1bd4896bf37c1a6e,0x5fb82da58e56495dd810,0x7d4d29cb738c06043d54,0xa17f56b330e526085777,0xcd1c133b4c653a53161c,0x100e6b5880398865a4e3d,0x13d92a2c3d097dfe651a3,0x183bdd5c79fe8eb0bb80c,0x1d3ebf71fbd176524dfb0,0x22e821922a27c6d0069e4,0x293c3220704cefcecae91,0x303ccec9602991f22c496,0x37e962bfd7857699c42ac,0x403ed243b10a4b8ba5a1e,0x4937749ff8afff7a5bfe0,0x52cb1d75f2b1a51a3353b,0x5cef3554b5ac498d56e7f,0x6796e06d6901a0faac4f2,0x72b330f59c30cd0f796e1,0x7e3361d8761a38b890c77,0x8a0516044ea82d2da1e8f,0x9614991231c99d58dbe40,0xa24d1f227774006063c6c,0xae990346cc0c80fa71b16,0xbae2053d3418664b81463,0xc711882722fea9ba22d8b,0xd310d3ff4acff9c5282ee,0xdec95acc255631dcfb344,0xea250126f0447f8887d0b,0xf50e68179d6111fafb4ad,0xff713501c35d5debee95c,0x1093a53d988a08919408b1,0x112583043ee2a3ff3c9256]
scoredMarks money64 [0,0,0xe,0x1a4,0x1d5a,0x19635,0x11dcaa,0xa90ade,0x56253ae,0x268b0eae,0xf5e03601,0x58685117b,0x1cf3140a8d,0x8b433fff4e,0x26b5b02af7e,0xa019e333285,0x26af0a67a06d,0x8c687ac18f89,0x1e05b545f54c5,0x6125aca65887d,0x12a3f370673396,0x36724b601dbfd3,0x97af52d7bbd2b6,0x193fbd93373a11e,0x406b67b857e4988,0x9dc01797820133e,0x1736ae223e5fe234,0x34a29a49f1b9f435,0x731b6ee254bcc039,0xf31fb8878c29ecb7,0x1f09d266454f39f03,0x3d637f6fec59b2b8b,0x75b349f7f33f07a4a,0xdaffe82a64331c484,0x18bdb5f0086921ea34,0x2b7d18501e0136ffd0,0x4a682f69cca20843fb,0x7c08433397338c4fef,0xc99e70c27a163ce5c8,0x13fe12442fcfcbc38fa,0x1efc3e6b1584079d65c,0x2ef3a26bddf189c03d2,0x459e1c22ebc437cb9a9,0x651800bf73302d14f9b,0x8fe3ca3a5dd1a88f572,0xc8e8910c4f821abc211,0x1136aa8ae99a7d33208a,0x172fe3d86e9d6ee262a3,0x1eb7466898348fd93beb,0x280c3a2f3693b3343760,0x336ed1d90ac738826c54,0x411e03b57fa63fe152ea,0x5155deef5e8fb9249475,0x644dd0f8b716dfa9f46e,0x7a3709a5e1127eb5d531,0x933b06e7a210208e30f4,0xaf7a4cd0a30b32d9e7ef,0xcf0b4c7450995ea33b46,0xf1f97c458aab3f67c848,0x11844a62e122b0f1e94ba,0x141e0715de24e3a2305fa,0x16eb42e6bb75158112990,0x19e9aead1982f6e9444e5,0x1d163cce0cd66cec225d2,0x206d2b3a5e25bbc0f47bc,0x23ea1104823cc30834bd5,0x2787ee9eeb74ae08fd1e4,0x2b413fb92626504dd78aa,0x2f100dd086b287212416d,0x32ee02d97d27aee88a951,0x36d47bd2055f6ce9d8db2,0x3abc9b735743d05d6e1b0,0x3e9f5d786922485e44790,0x4275aaf26ad7f866e811b,0x46386fe901d786994c061,0x49e0b21ae8667dca8276c,0x4d67a83d4317113c9841f,0x50c6d0ba8584cd11d7e31,0x53f806cc665a4e3ceb62e]
end Q22K1

namespace Q22K2
scoredMarks money16 [0,0x7,0x10f,0x1465,0x11aba,0xbe151,0x67af7f,0x2f6781c,0x129ddf22,0x6669a478,0x1f4b81245,0x89a70f758,0x2262ce1b1b,0x7ded7ee6e2,0x1a98b03eba7,0x536f39b1881,0xf43fb626ae3,0x29e4a621a5f3,0x6c3546a158b7,0x10800c90f4309,0x2625707d0ae16,0x53ce0d1dc5b91,0xaf69d26966b12,0x15ea16964bf8bc,0x29ebf4c66dbdd0,0x4ce6290d3eb0a8,0x8781942a948e65,0xe5c2db4277e07e,0x17771bb83b424c4,0x2501889238bd65b,0x3866867db7422f5,0x532da520d52f7a1,0x76d7f04acbe9b43,0xa4b16784bd424f4,0xdd9b47bcd5f1e67,0x121d61895e605285,0x170d41e4391b42e5,0x1c91cff9899eeea1,0x22849d1f7ee0a7de,0x28b1d723bcd4dbb9,0x2edb8a9a3d2d779f,0x34be4f91ecfecc66,0x3a16cfe946d78d82,0x3ea771390832914b,0x423d67acc02ede53,0x44b493245f910dce,0x45f9bd744b7f7cab,0x460b137060f36399,0x44f6f4e2d951829c,0x42d96d967609d5ce,0x3fd8cb5664496275,0x3c21cf9be4594eb1,0x37e3f1ddbc2d9966,0x334e0ed6d6b5edac,0x2e8bc0e1808d0015,0x29c37ca068813fe5,0x251570e6fe804388,0x209b1432f0180351,0x1c673dea89d06f1d,0x1886a521d6bbf10d,0x1500a00f1eed4581,0x11d80471a0a79309,0xf0c10045422b44c,0xc99472a458dccc4,0xa7a3e5e93cfe892,0x8a848209899b3d1,0x71c04fa7797c1e3,0x5cdd5fa32388d38,0x4b633b92a64b1ab,0x3cded1591ac632b,0x30e513f7b80374d,0x27148d8693872d5,0x1f161be83d35e3c,0x189d0cb22a274ef,0x1366c6062c808c8,0xf3a2298652da72,0xbe69f8c29a6cfb,0x94373b8253cdb5,0x72ea19916ff167]
scoredMarks money32 [0,0,0x1b,0x22c,0x1e17,0x142c8,0xafcd8,0x505d1b,0x1f98d4e,0xae3adb8,0x356cf1ae,0xec0cf69b,0x3b49309f6,0xda7afd04e,0x2e787a9d1f,0x92eb9422bc,0x1b1c125d73a,0x4b138bfd209,0xc3cdf2553a8,0x1e2a05160594,0x467cd4b93adb,0x9c99ce316a46,0x14b9ec5ed0fe7,0x29ee67e991ff2,0x51373eecf6ad6,0x96e4652f0a720,0x10d64c3c0a0d44,0x1ceedbef171ad0,0x2fed8226edbf88,0x4ca4196fd3ed01,0x76771e28e74b81,0xb138c84c825b56,0x100e41d98bdc610,0x16937fe6ad2211e,0x1ed389c8b6a946c,0x28ea4adae627e8b,0x34d716df4a469e0,0x42763857e32e0a0,0x517d9e4273fd89f,0x617da4050bb3c3d,0x71e65bd79239a05,0x82110f5045fd93f,0x914cf6eb2cf807a,0x9eed9d9e3584c14,0xaa591dce27cc359,0xb3146eeec88fb7e,0xb8cc5232293716c,0xbb59fc1cc77007c,0xbac3419e0d18ce4,0xb736b04591ae2cc,0xb10476ae8c03498,0xa8954b7221b8eba,0x9e6091cf90d8738,0x92e2db102fd90e6,0x8695a173ebd9db7,0x79e8c718369e3b8,0x6d3e116fc227d3d,0x60e694e4bba1095,0x5521d2fc97d0755,0x4a1e3162b4617d8,0x3ffa673635c37b7,0x36c78323b1064c1,0x2e8b3ad0a263dc4,0x2742460d0ac5022,0x20e29a6dc3a150a,0x1b5d6c0f3c1ced9,0x16a0e53515f78cc,0x12999016406b600,0xf3374befda984c,0xc5af11e74a0cc6,0x9fd53ae4584fc0,0x809422ce1f6262,0x66ef605fd353de,0x520578ad2b3733,0x411003da28b63c,0x3362b5aa6e9f2c,0x2869a961b6ee26,0x1fa73d50b828a5,0x18b1b895976d04]
scoredMarks money64 [0,0,0x2,0x47,0x406,0x2bf0,0x1848c,0xb4321,0x47dec7,0x191f7e6,0x7d011c1,0x2300d8b1,0x8e9db0f9,0x214cf9cd5,0x72e10810e,0x170234abe6,0x44d91990c6,0xc13c7cd4aa,0x1fec1072c45,0x4fbd6d41c9e,0xbcd6cb36240,0x1a92d7ab838a,0x3907aff400c6,0x74ef0a85ae9b,0xe58cfe2e5008,0x1b046c81eae95,0x30e47993942e6,0x552ae002fa045,0x8f053ba155b95,0xe7dcbeba19909,0x16b5db19fc942a,0x22729830094da0,0x32a1ba5c507f5e,0x4831679b3f535c,0x63f61940a4e3ca,0x868bb183c07dfd,0xb0355a4177c3cd,0xe0c0dca279e425,0x117727caec0cf8c,0x152fdccfd053f78,0x1918e6388c2cb02,0x1d0e1121e2c8f67,0x20e6bad0c2c46cf,0x2478f05c94f36e6,0x279cd0a55b81cdc,0x2a2fc4d6669ea5b,0x2c172b49664e47b,0x2d4228755fddb1c,0x2daa7453d90e4e7,0x2d542121ca47bf3,0x2c4c7b66c41204d,0x2aa83d136bd07e9,0x28815b34af681e1,0x25f4b6dbda5486c,0x231ff086672bbf2,0x201f8d138cdef8d,0x1d0d8839ae7d84f,0x1a005e0d3523ab0,0x170a861993180ca,0x143a5022186a035,0x119a0d0ab4c362f,0xf306d007527849,0xd00fd9ff4565f2,0xb0cb65270bddef,0x95285537ee1144,0x7cfd3fc747ea6b,0x680fc933dc5ea2,0x561aeb9b24d9b8,0x46d41b40b29265,0x39ef528fd084fb,0x2f221dfdcb112d,0x2625c7ccbdb4a5,0x1eb8c6e3182ec8,0x189f940735ce6b,0x13a506d79a00ad,0xf9a588e6890bd,0xc56e6918692ff,0x9b7ca72359d56,0x79f58a969664e]
end Q22K2

namespace Q23K1
scoredMarks money16 [0,0x6f,0x1015,0x17d71,0x19b1d4,0x1581d37,0xea0dffc,0x85b165e2,0x41bc951e1,0x1c5bb9b1bd,0xae53321120,0x3c5f7e6b392,0x1308cb10e70a,0x5821bd09a2e2,0x179272f3f623c,0x5dc9ae4cb5d5f,0x15cb97c8f9fbaa,0x4c127fcf0370fd,0xfa38d7393e8fca,0x30a5984e7243afb,0x8f8d111e882e324,0x192f8f075905d6ab,0x436d88c65dc13edf,0xac8ee4fa036bc1ae,0x1a7034762db962cee,0x3e33d41cbb7661a76,0x8cb42e5081749e393,0x13281a96991e9ca753,0x283f9d4092c29fe7df,0x51acfa253a3ee5b7e7,0xa04c4d9a6ce216aa32,0x130a6857bb2136f2f64,0x23158adde71665260b1,0x3ebf0fe431e3e4556ce,0x6d0a420301b309a6111,0xb8506db7a032cac75a6,0x12f5a021073c31dd3976,0x1e69b07513618d3bb27b,0x2f9801b2697ba59ea917,0x48bb0976559affb6f757,0x6ca23bf930f0f031a8df,0x9ebe38ae61237beef806,0xe32594254ef894b6b16c,0x13e9075058bb478047910,0x1b649fcb65356d4846516,0x250176ccf496bb6a6fd59,0x31215ffff0c47c64311d7,0x402915151d0f501fbfdcd,0x527d4c7464e4036e34084,0x687fab11953448c223052,0x828bb9b7dfe06556561b6,0xa0f3fed4c0530ba3a06ef,0xc3ff543de85fe8975688f,0xebe687631a0671e30b392,0x118d24c13e88100b301590,0x14ad9878bcd3990b27655c,0x181fffa6eeb8cd7fd7767b,0x1be35531956e26121915ef,0x1ff54b3bdcbd0327420bd2,0x24524b71ab31e8529ec73e,0x28f57f9c3969e61809aabb,0x2dd8e2555a63369894d796,0x32f55701a5ddb0b8f492d5,0x3842c79577d26d4db8eca2,0x3db8463c5040867178354e,0x434c30e81ab76e1eb5d2c2,0x48f4552009bd096933d2c0,0x4ea61308c94b74410d1209,0x54567f63fcc368e226f55a,0x59fa84f0e8e12661690ab1,0x5f8705f6fe0e3cd04184c0,0x64f0feb6b1321e433b1e92,0x6a2da9092103e9b64d09e5,0x6f32a0c060039c2bddf370,0x73f6079c641a31db4d9303,0x786ea722f7ae6001e8fb20,0x7c940e8a6c284adc5cf398,0x805eab3e1ef9f92d3b6e82,0x83c7db3ad169d519a6ef13]
scoredMarks money32 [0,0x9,0x1b5,0x2887,0x2b86d,0x24590b,0x18b30ef,0xe1d5e35,0x6f3c66a0,0x30206acae,0x12907df330,0x676211cf86,0x20c97826f16,0x98d4eab5882,0x292f17d10e62,0xa53579ff8080,0x26bbdc6bd4f7d,0x887a0fbbc28f3,0x1c56d4ce94834b,0x5916332de85b6b,0x109cc49a143b25f,0x2f2c00d6ecdb01c,0x7fcccbab7e28772,0x14b1943720ecea4a,0x335fa30395ba8dbc,0x7a71cbf85eae6160,0x118aad9d0e605ec5f,0x26bb8a5cba29f1675,0x528156f12b731ae84,0xa9c83f19f7699026a,0x151f7c226e38ed3b99,0x28b9338db99a4fa068,0x4c20c33fce1c4ee519,0x8a25129933e1067f1b,0xf3991bd0085d20263a,0x1a1d5389001a9b20ce0,0x2b9d322971159c5620b,0x46fd7c3ae0a06179cb2,0x70b85b7f41fff5d893f,0xaec1814215ab41db0f8,0x108c6ac2ee2f7a841126,0x188661e0fb4bc8d9f61c,0x23953935497402a0dba3,0x32964c4b1362821f77fa,0x46880046f5889f652792,0x6086a06512781152664f,0x81c72fae086846725734,0xab9065c9c4f3dcdb94ac,0xdf3238effeb8e658c3ce,0x11dfc741a28747a05268c,0x16934e25cb6bb344f73d2,0x1c20d8ebf4c44f75d7cda,0x2299b7f9ee8499eac7804,0x2a0ce35642d8ccfd0300a,0x3286816e5133457c72442,0x3c0f7e153417dee406e0e,0x46ad329a342eb3a20fbd3,0x5261200c89ee0aa5a98e1,0x5f28bd5b958f309ca6ddd,0x6cfd5b85a006e5f3f4168,0x7bd421ffaa5938a21ba27,0x8b9e24a94758caad91afb,0x9c4892fcb3c673b5989c4,0xadbcfe107f1b55f7b1f68,0xbfe1b0f8633ee9c2fb678,0xd29a15b6bcd0fa50ccff2,0xe5c720b1fb5892b2441ab,0xf947bda4018aa542356d3,0x10cf93afd4a3e93a5b594d,0x120b7b326a0ff333d9c9c5,0x1345e752c96369c9d1e203,0x147c86f83d09e02d48a1d8,0x15ad09f5c19f7c958fcaf4,0x16d52856e1c7ad7be82dd5,0x17f2a9eceea7738a32ade2,0x19036dddf0b8b91e024d0d,0x1a0571daf03a430b761434,0x1af6d89c8d5744af0a1455,0x1bd5ef564ee7d8d5ad9b5f]
scoredMarks money64 [0,0,0x37,0x56b,0x5e9c,0x50258,0x374023,0x2007c4d,0x1000e953,0x705cf744,0x2bf470f14,0xf8336e8b4,0x4fce1bc1de,0x1791cec1466,0x67025a0c72e,0x1a2d4f730a0b,0x63865791e90e,0x163664f9f1ab8,0x4acaa3eeda8be,0xee46c8972e539,0x2d07bfcd056987,0x8196bbcc5008bb,0x163d37f836b32b2,0x3a655f3bea92714,0x92f0e1a0d899cef,0x162fe9a5b83eb6bc,0x338dae48031833a8,0x73656253b2a43e36,0xf933974883408042,0x207ed2a71c22475a4,0x4195fa1a317a4113c,0x80362190b674843e4,0xf309a0a8c249b5ce3,0x1bf3982e668e884d5e,0x31fb7c28c54b42c5a4,0x56f0b107573d713705,0x933e40af72eaf0cff4,0xf308608356d4c7c02d,0x1874b28da374817a103,0x267153bcdc48d2c962f,0x3b0ca45c437cbfc4baf,0x58b51f7db5a29193401,0x82712e0479436297003,0xbbe96caabdf43803b81,0x1096b9256b211420cf0f,0x16fe479285a241b8cefc,0x1f4d089be86a11af914d,0x29e22ad785855244c7cd,0x37222d4ab97f5b7f576e,0x47745e09e899e069a3d6,0x5b4013cf7aef216bf5aa,0x72e9c972286e6be382a8,0x8ed03ee41afb9e637a0b,0xaf49bc2338c3b80c71ff,0xd4a189873570577fd7d4,0xff15a8a636f9524b31a7,0x12ed4d39f5a8c6e831026,0x163fcc6e7b0fe56ad3510,0x19e98db4e97c5b70689c2,0x1dea0f936967009ef01a4,0x223f8f0b8d4ffebf555d8,0x26e7042739bb4e5ed3a82,0x2bdc260e19b20d827044c,0x311976a6857ae8b6b3827,0x36985525dcf168a2c5776,0x3c51165a759933d40e002,0x423b2110b83d10f47ac7d,0x484d0cdeed73032a203a6,0x4e7cc1e94a550680574dc,0x54bf98bf97ab22bb95ce5,0x5b0a7a24bd84553b1c94c,0x6151ff285a74d94cb9df6,0x678a924a7737bdb3c95e8,0x6da8924dea9cd80eb98f2,0x73a076ead5220593254ae,0x7966f6e27f9d3ddb88d3e,0x7ef12e406566bacf7b920,0x8434c31453313b163a8a7,0x892806d30bb7992aa2835]
end Q23K1

namespace Q23K2
scoredMarks money16 [0,0x1f,0x39d,0x437f,0x3938e,0x25a856,0x141cdf4,0x901a570,0x3772ff41,0x12afd6925,0x599771bf2,0x182978754f,0x5ec765fa95,0x154ccfbcfa3,0x46b3e49f08c,0xd9f556802ab,0x273453299c8a,0x69cfd8aa8437,0x10ce687726d61,0x285b9ee023b21,0x5bde1ba3bc57f,0xc6cc236b04748,0x19a01bd1a7983a,0x327d385fabf91f,0x5f3c2eb5fac189,0xac4fee8cf6c830,0x12b988e5529eb14,0x1f5647f9af0a3cb,0x328ee9f74e03882,0x4ebfaa120602cb5,0x769379c409b2cdd,0xacd2fcb21404561,0xf41c59aba73d144,0x14e88a7b360f1440,0x1bd48d36b55c0fb7,0x240480a86b7aeeac,0x2d5e3ccd4a090048,0x37ac8cfe830ef917,0x429ffac1e9361b4d,0x4dd2d5db4c10a02f,0x58d034ad9169c5ca,0x631d26f13d36b1f5,0x6c42f3bfd9ebc7dc,0x73d90f50ed93f741,0x798d84c675022c77,0x7d2ad78c102c3596,0x7e9accf15df8e172,0x7de60a027be42b57,0x7b30e2f16c8f19cc,0x76b60d85ef53c323,0x70c01481fcf44d7e,0x69a26dbfb1d1a16d,0x61b2f703c7921a0c,0x594469f8700be1ee,0x50a21bb7cd8d5ea1,0x480d234790e4d2ab,0x3fbad4689f078bab,0x37d45d029a95e570,0x3077436c5bc95aba,0x29b6807e34b5b5b1,0x239bf60e0a8149b0,0x1e2a0d5802196053,0x195d55a5d27705f5,0x152e07f0b66c1794,0x11915ee60b4aa77c,0xe7abb1a4e5a4a00,0xbdc91530ebd7b33,0x9a924f493d60acf,0x7d31334955fe82b,0x64db51e44359bd3,0x50d5f0984f0d8d3,0x40784282724eea0,0x332c467e70c5001,0x286ea431fa29792,0x1fcdd50665818cc,0x18e8d8973875fd4,0x136da6d9c90c5cb,0xf17860ec1f0b3f,0xbad5ff0021de2e]
scoredMarks money32 [0,0x2,0x60,0x721,0x6071,0x3f565,0x21cd16,0xf24d7e,0x5d66a06,0x1f91bb4c,0x97f5ae31,0x292fa0c62,0xa281f7105,0x24c416c63f,0x7af3c40d3d,0x17e22529847,0x4557df4c324,0xbced92d26ab,0x1e4f1f6427c5,0x498d79b7fbdf,0xa9489117c945,0x1728c21273828,0x3055f99e97a4e,0x606987b23c542,0xb82c28a22f602,0x15195ada5b290e,0x252cdf8fe09186,0x3f10aa419482b3,0x6729cc4c3d6d22,0xa2f53a1b51568d,0xf8e4c12d940a2d,0x17006b9899eab4b,0x20f72c435a12a49,0x2dd7febbd6ff0a6,0x3ded4b39ff0d32d,0x5156d9af5f6403e,0x67fbf4fd99da770,0x8181c8963651895,0x9d4828414e61077,0xba6e2729396587d,0xd7debc423f18e97,0xf4646653db28b26,0x10ec194f772a6454,0x125cacca4c14c7fd,0x1387f349581c9ed0,0x1461c896b26cb99f,0x14e2c3a41b4676b3,0x1508890eb1866ea8,0x14d59f669df64b60,0x1450d7159e3d66f8,0x138463a1c5e9901b,0x127cc9b3e2ba2048,0x1147c4d253300b85,0xff342633d5059f0,0xe8c872423f03d18,0xd1f8ad9fe1208c5,0xbb68d406d14df53,0xa59e05633450da1,0x90fdf9616b06bd2,0x7dd09701972c3b7,0x6c43009ba27d29f,0x5c6b75897bb0982,0x4e4d8790557f4ff,0x41de431df4dd4de,0x370808e1d5a1480,0x2dadf1fcd7eec7c,0x25aeacbc873e59f,0x1ee6ceb9e30b39a,0x1932a319940b50e,0x146f81ad60cf893,0x107cbede9fb2ee3,0xd3c457037b3f98,0xa92eaeec2d2ebf,0x8688e83f3f605a,0x6a8102dc1bc4e0,0x53f2c546893a8f,0x41e4599118c030,0x33824a3b309a2f,0x281b3d077905ba]
scoredMarks money64 [0,0,0xa,0xf1,0xd14,0x8b80,0x4b857,0x2252c1,0xd6b962,0x499baa5,0x1674e521,0x62be1d5b,0x18aff5495,0x5a974992f,0x13314bf2c1,0x3c7558951a,0xb1e70dfbdd,0x1eb3701ff59,0x4fdc408761c,0xc4656480d67,0x1ca0f8f8e9bd,0x3f8159b644b9,0x8651f1c8208d,0x10f8527f2391f,0x20daa4a73725a,0x3d090a8f0cfa5,0x6d0026526ed5c,0xbb6e920559b98,0x136cd756add0cb,0x1f1b28a2125603,0x302a734a9831f3,0x48352628279014,0x68ed1e7f0d4ad5,0x93f3d17505b310,0xcaa728562863d0,0x10de7fb345d6157,0x15de18f88d97219,0x1b9daffa1e18587,0x2201b6a9286fa67,0x28de804c43d312a,0x2ff9fbf0a79a696,0x370f3cba65be877,0x3dd37a6744ee12f,0x43fbf5f10919b8d,0x4944084edb5c6df,0x4d729b488d377e6,0x505e668810d625a,0x51f07f2eff3cf04,0x52250ae1c30d92a,0x510a2b37e82e800,0x4ebd6fbeb3b3eef,0x4b6842ca1bdb0cc,0x473bd4a913cb89a,0x426d02c2d42132a,0x3d30a1a83c5f55c,0x37b8712c19df658,0x3230df319e68184,0x2cbf9edfd93c3bf,0x2783020a6cb0c36,0x2291f36b2c9544b,0x1dfc6967e46cf8c,0x19cc28fee154f32,0x1605b4ef45098db,0x12a94c2467fc532,0xfb3e213bc10a6f,0xd2002e4a241a14,0xae69b36c4362ea,0x8ff9ff33721691,0x76295d6ea0a702,0x606fa882a3f607,0x4e4924f3f929a8,0x3f39e30182288a,0x32cfe59655c919,0x28a44c858e1c93,0x205bbb9132f820,0x19a63158b72f06,0x143e79d9c3af2b,0xfe96066812eab,0xc74bd68463113]
end Q23K2

namespace Q24K1
scoredMarks money16 [0x3,0x173,0x339f,0x4aed2,0x4f1d03,0x40e339e,0x2b41c4ca,0x18397e909,0xbae93fbe7,0x4f1c202f6c,0x1dd504d346b,0xa250678055c,0x3244c55db9e7,0xe4b9a9506a64,0x3c244fc2711b4,0xeb5711e12aa98,0x35cf08619c7b38,0xb8da19279131b9,0x256adfdad467287,0x72a521f9ead8e29,0x14d589fcc7bdd374,0x39a5fa629dfddb23,0x982eab47513b4852,0x18026824b1625cdac,0x3a1313687901042db,0x86dc9a577df304fbf,0x12d338ea6a6aed4e5a,0x288095519b0c901a5a,0x5412a1137927c0d2cd,0xa89be0d0cc87af6519,0x14723aedcebcd992821,0x266d565c56d5649c7ee,0x460a77f0e80159c745a,0x7bf34aa35bb49076d30,0xd534923c9538ecc8563,0x164d3b1996eb1c8424d8,0x245a83b9bb52ab9eb817,0x39c641b292c9268302d6,0x599a6da8f2c281002222,0x87bebab904cc9cc91d5c,0xc9118d213a69b68e2580,0x123774a708479f4689ad9,0x19ddca635881834b9bcdc,0x2402979960f2187b16510,0x31323130b89bc348713a2,0x4203e8949dde77c7d8f4c,0x5716532446c53c979910a,0x710aea47b3967a5ac70d7,0x9081464c8fd3af5e8fbac,0xb61237d1d06ecbf60ea7b,0xe24afbef1b05ef5639d27,0x115a8b97d03e0f5cd7709b,0x1509466442d44e9bb927a2,0x1935f25ba2c862ef769913,0x1de3f2b600531b298f1ef2,0x2314d29ad1bab4b50710b4,0x28c825a2f41dfd7e983253,0x2efb730d74874c50f985b0,0x35aa2cf48c000872c19f2f,0x3ccdb4a2bbf7ea6c917991,0x445d6c892129457ac411af,0x4c4ed75a1deccb54776cbf,0x5495c2a57f3f93b1ee4480,0x5d247a517a21736ce003e6,0x65ec01b81462f15dc2791e,0x6edc4f399778058f14e1ae,0x77e487bd40215c5189ad2a,0x80f338b40f23a105d3c60d,0x89f6906c656c8ed4253d70,0x92dc958172e2a49fbceff3,0x9b935ea20b235cabf46557,0xa4094bac47ae4b3052494d,0xac2d4042b366ed4b0b7754,0xb3eeded2fbace622e9056a,0xbb3ec1e87dfcafa5d8d5af,0xc20eb0f71b4f2bb842c6ba,0xc851cdcb78f01279cb5e65,0xcdfcb885e8beaafa601d36,0xd305a94399b1726ea3e351]
scoredMarks money32 [0,0x25,0x572,0x7e32,0x84ded,0x6ccd4f,0x48836c6,0x28a6eb1f,0x13a627aaf,0x858574b29,0x329392ec22,0x114ae14878e,0x563aa95131a,0x18b24b507152,0x68b7e0d9c813,0x19d47a9d67926,0x5f5ce5ee71200,0x14ad0968e249bf,0x43a7f7d4b2f0c6,0xd18bdc6b06f4fc,0x2683170f65fa6c7,0x6bd19894dea383e,0x12017c6a8d903e8e,0x2e05cfe50c5e0190,0x70c2067300f8a297,0x1094fc5d4ce32984a,0x2588e5f3792f509d9,0x51de4a95574c6f559,0xac515bd1334eb65d2,0x15e7e556ea0fd87617,0x2b1cff43640876fecf,0x52345ca5e9c5b5bfc8,0x9806b77dbfe44396c7,0x110ff5d2a476091c729,0x1dc83523f421c9a0278,0x3294bcab3cb01e188a6,0x53ab2d96da1f07fb455,0x86ecff25d709b791c2e,0xd4518d4fefd36a1ad89,0x14650fcd04cc26c401ce,0x1ea4615b6073279d5e9c,0x2d0bb9e5422995676e22,0x40d997e5ba26bc804284,0x5b8275673e87753c3acc,0x7eadd49a43a8f60cd710,0xac3001e662f76ee783f5,0xe600af4bdd9a98624ba0,0x12e2edb89e1c1e782195e,0x186d2b5572a2f8e6976ae,0x1f1fe4d7c054b4e5f805e,0x271aded61be498407f80d,0x307b8cdc01532a090616e,0x3b5c2bc27c94876bb5e96,0x47d2f0bdd842bae0c05db,0x55f150464e22c52ef1599,0x65c35e7e1c562be7b5936,0x774f4a7f775e005324d9c,0x8a94f6c71f37004ca45b8,0x9f8db215f5e9ead6e2113,0xb62c14d8d2757bd8627b2,0xce5c06beaed19c21bbaad,0xe802ee555c3cf3bf4b6ea,0x10300097ebb26e40c76189,0x11f2ce9fe88a45a32594db,0x13c5e0e353da4c4bd6b772,0x15a638c453048f5c75c3b8,0x17909c5f618c60b5d53889,0x1981a1dbc9623803d7ae6f,0x1b75ba8c78ab27a4384407,0x1d693ddd4e28138c4dd19d,0x1f58743a26a6e60d1a2f2e,0x213fa231d3204286c0b46c,0x231b1408c0cb8832356ada,0x24e729c1c252bd8282da4c,0x26a063656aab9d6f0a9fd5,0x28436d15d275d554b8da0c,0x29cd2a58dc649572499e85,0x2b3ac002b2d86141a54720,0x2c899c4ef5734ea9b84bb1]
scoredMarks money64 [0,0x3,0xb8,0x1115,0x12401,0xf282f,0xa3f2e9,0x5d3bc46,0x2db55cb7,0x13b019b9e,0x78ff22dd1,0x29f1fbb740,0xd40b82fc80,0x3d8fdffa34c,0x108961035bfb,0x422572281be4,0xf77fc57ef3e0,0x3661d2604442b,0xb45651527408c,0x2360848b98fbae,0x696cbde34e1fc4,0x12b1c34ae491670,0x329f99f80976d87,0x832350ad84370aa,0x145a403e49ca813f,0x3089cba476635c8e,0x6f5e3cd985b77206,0xf63bb60eac56b352,0x20d66261a376f0358,0x43b685104cb9504cd,0x871d111fce26715e7,0x1053462e2bb6714add,0x1e9cccbdd40c9eb91b,0x37bd78171ba4c38a5d,0x62a7ce7629bccf631a,0xa9e666d9b9fc4b2369,0x11cf8e8629865dd5e30,0x1d1f74b872b5907ce00,0x2e76f2d1bbbe7dc16f2,0x48662fe934894e810d8,0x6e44676b7fcaad745f0,0xa44c90436334bd8f759,0xefb388fda9f9c6d9c32,0x156b46b6e664b208e336,0x1e09020e9db2544a79ba,0x2957e3dd56159e379e49,0x37e8e7535091042c4484,0x4a57b69811b77f988a7e,0x6147100f123d8a61d2e3,0x7d5c972f123ce8692332,0x9f3c4d547beaebf9a8db,0xc783ef09514d50254fbe,0xf6c66a5acd0f056c5f63,0x12d8795d9ccd0ef692781,0x16c3841b6434a9975f75f,0x1b332b0dd3e358a6b690b,0x202b781c4adfc4bd3ed40,0x25aeb0e547ea500da583e,0x2bbd34eb329a6d0c34b12,0x32556508ed632d1f1a24b,0x397395813e684c4759bf1,0x41120be07a3c8d787d561,0x492909615a69090e560ab,0x51aee1a3ca36a090e4803,0x5a981c787a6742066bb3c,0x63d7a09458050dbf1c2b3,0x6d5ee4702e59c79fc88c2,0x771e229708b2a3efe17a3,0x81048f34f7dd993aa49ec,0x8b008daedca6973d0a942,0x94ffe62013b31a7d2b1ee,0x9eeffb7620703f87e07e6,0xa8be033e31d654d384e69,0xb2573ff4f4bf7bb3ec3a0,0xbba93dd950d13194af78b,0xc4a21126dc692b1fe2e22,0xcd30938fc66a1e1495d92,0xd5449e285655a30c06ab0,0xdccf3cf263d170e05958f]
end Q24K1

namespace Q24K2
scoredMarks money16 [0,0x6a,0xbb0,0xd558,0xb1283,0x723a67,0x3bca1c9,0x1a3f010d,0x9e7560bb,0x346334dfc,0xf67dd5a84,0x4144266e82,0xfb758ec5ea,0x37874ddd735,0xb5302810f59,0x2254a067f1dd,0x61335c0ea9a9,0x1023184809d85,0x286049f932da2,0x5f7f09446a4d0,0xd62eacce1688c,0x1c8d3657a060aa,0x3a0f82833fd15c,0x70d4ac4aaf767b,0xd1fc8ca5714ede,0x176fd31efbb202a,0x283b491d8fcea21,0x427f03cbaddff85,0x69fcd093c1d2187,0xa3245590ef04d73,0xf2d5fd79adf6593,0x15dfba71b6832d15,0x1e8fa27316773dd4,0x297079f7502ccb96,0x3697b6930988e8b7,0x45f329644d8fdaf9,0x57425cf0d8b8e64d,0x6a14961eb52a971e,0x7dcc6cc4cd22f4df,0x91a9163e51b58750,0xa4d48ba32e507812,0xb674e02b4746d170,0xc5be90258c11edbe,0xd2056a7f5f2c51f1,0xdac9fb53eb3a320e,0xdfc1fad9e35cad6a,0xe0db150b30fef59b,0xde3837a7ac05a67a,0xd82a4d1c336343ec,0xcf25c6c550052f3e,0xc3b68bdccc854d8d,0xb673d0557ec992d5,0xa7f510734a5dc63a,0x98c909cdbc48d2ea,0x896f1f8977884197,0x7a53385839ac2ff2,0x6bcbdcab4abe82b0,0x5e1a2eb0595c2acf,0x516b428335da963f,0x45da5e16e80dd2f6,0x3b73b6d94d88d00e,0x323758696dadf0cf,0x2a1bf6a9f7d8517e,0x231182921efe9628,0x1d036a930afdc465,0x17da7cb0bd260353,0x137e69d11b8ae120,0xfd6efec14a4d09f,0xcccb474905ac07f,0xa49da2f959eb0ce,0x83a5e465fc313b7,0x68c4816b9509c2f,0x52fb6656e674a4c,0x416d359716b0cdd,0x335b737fa3b7a94,0x282405e6daeffcf,0x1f3e58a5a67de33,0x1838636757f953f,0x12b3bb9584729ac]
scoredMarks money32 [0,0x9,0x139,0x1654,0x127ff,0xbe96c,0x63bf0c,0x2bd627a,0x10948175,0x5802008a,0x19ff2e3fd,0x6ebbad71b,0x1ad524c25f,0x5f7a5df8b2,0x139fc3fddbc,0x3bfffc4e3a8,0xab6ff8f7e76,0x1cbd6c7154bb,0x48a6f8a2f548,0xadb2eee1d40f,0x189fe3f16a752,0x3523ddd3fc2be,0x6d61528bff39b,0xd73c75b591e00,0x195c0d8f8b2e36,0x2de321c1cdb7fc,0x4fd691d0c9c5c9,0x85c8cd9d841690,0xd83d05f3038a87,0x15199e2dff3bec4,0x1fdca2003ed935f,0x2e979109358926b,0x420e702378a6bf8,0x5ae65272951f799,0x7989ecea17510ef,0x9e0e96135f81e86,0xc81e07fc50c4b76,0xf6e93715dd0671f,0x12927acf938517ac,0x15d2526d1a2e7f4a,0x190dd05df3e005a1,0x1c220db446c3847d,0x1eec57747e0f9f71,0x214d0cb830718554,0x232a2d6359c80dab,0x24714b0f4628e534,0x2518a85c35fff2ae,0x251f73dc35f2a91c,0x248d2c9d84106ff5,0x2370592bb22c6b8c,0x21dccad0c892fbe5,0x1fe9ac99683df363,0x1daf9924055f66da,0x1b46e64b8273d1a3,0x18c645cb39277198,0x1641c978b7a74e20,0x13ca4b4a74559d91,0x116d2eb523fc9827,0xf346a79d9e010b1,0xd26c7781cc7c97e,0xb48419b0c264813,0x99a7a76973352a1,0x81d309fe027280d,0x6ceb26fc10699c6,0x5ac462b7b9f2bc0,0x4b28442a485dc9e,0x3dda258dfbe876d,0x329af3bd23daa48,0x292c0ce3539d8b6,0x2151577a372fde1,0x1ad2ae93b3f69e8,0x157cc17282713e7,0x1121836557cb828,0xd984673d67fb42,0xabd9835ab82967,0x872f48be620e30,0x69e5e3e92fb4bf,0x529e9f6923de41,0x40344dc7c7331a]
scoredMarks money64 [0,0,0x27,0x303,0x289c,0x1a85d,0xe1446,0x646a8b,0x26855ba,0xcf5c835,0x3e1c7a1f,0x10c3c77a7,0x41e4ae950,0xedab9be75,0x318334926d,0x996cf4de80,0x1bc45681bdc,0x4b79a8d1ebe,0xc1580d41877,0x1d46b45b83f1,0x434a9c97bb88,0x93274fa8a408,0x132f05f62dadb,0x264139c552e5e,0x4915a272d7272,0x860675173cbcd,0xec571c0591bae,0x19168edf5ff3a1,0x291a6611863006,0x410ce2be6955da,0x63940005da93ea,0x939f8886529718,0xd430ec63d4ea90,0x1280c14bd471f4e,0x19156e34f2d1f50,0x21131f2155e33ef,0x2a759034494ad0a,0x351db45e6acb53e,0x40cfa5719379b6b,0x4d33a90a9c71085,0x59da854b6cd75c1,0x6644dd40e9cbe07,0x71ecce63c15eedf,0x7c50a8a4e9c6a82,0x84fd6c4bae36024,0x8b97c4fe1c49b49,0x8fe27b63b287358,0x91c1bfaf251492b,0x913b28ff45f40f0,0x8e72b8b6c949677,0x89a58a68985011e,0x83230d17325f5f1,0x7b45ae7c23d543d,0x726bc9f86829ff0,0x68f17d3026d560a,0x5f2bc8d69400a91,0x556528adf04c73b,0x4bdb9b30b0a1f6a,0x42bfecd5e8bd3fc,0x3a3605c622fc9c5,0x3255f19019ade25,0x2b2d5bb3b914bf5,0x24c145cd5a0a86d,0x1f0fc937e17b670,0x1a11c36068edc6d,0x15bc57fcab40883,0x12023e01cdbb858,0xed4d36c8d09c91,0xc24f8e29690ee4,0x9e3b95b866d9c0,0x802c3ca820d08b,0x674bd944f77c80,0x52d74c6afd4a95,0x421f8bcb358dcb,0x3489f489a7000f,0x298fbbbffe722d,0x20bcc514b7b809,0x19ae1a012b0ea9,0x14102f762b92d0]
end Q24K2

namespace Q25K1
scoredMarks money16 [0x12,0x494,0x9ea7,0xe1bd5,0xe9b714,0xbbfda29,0x7aee934b,0x438caf672,0x1ff907ff5f,0xd49804a572,0x4ebeb38146a,0x1a4fff9ae0e2,0x802b10ab566d,0x23d7d3d19e395,0x945963518a0aa,0x23b4e666f85966,0x809aacd3774aca,0x1b32100fd6c62cd,0x56c7a2e3b158cef,0x106101ffa64ab81b,0x2ef48e6482b5fb2e,0x8025500854e57ed7,0x14dc2f3ab709520ef,0x33f84cef81c3113fd,0x7c1b626166b175e2c,0x11ca0d5725c941ad2a,0x27400c549085010bfc,0x53739aa67150beadf1,0xab3c51c0907703124a,0x1539309392c9a3ed863,0x28baddb4e0226326918,0x4bbcfeb9618df87b66d,0x88a0755d8cb529e504a,0xef5e782b65ed142e972,0x197bd8ef80be838b3954,0x2a3fcd73f0ec724376a8,0x443e0c8616e8373abe4c,0x6b7f75f71114c9b899d8,0xa54d39a42efb11da34f8,0xf85ed8385dce0b67b4db,0x16cfc93d758418f4993fb,0x20d10853c1024da3f5971,0x2e421747474f7e3cc0a49,0x3ff3453aafb68dce502ba,0x56c939670c9ff163bf8b4,0x73b7e3874ad0085d0bfb4,0x97bc2a6a20fce1ae9a882,0xc3d4b77c3e72c4b779085,0xf8fa4ac6297c0ef3262c9,0x13817ff769f67b3ee25597,0x18203d869a2d8bfa1be25c,0x1d777d40737473cfacd239,0x2390bae8c23f8ac3c5a46c,0x2a72f67c9a45aada448a3e,0x3222699716d0742d730631,0x3aa04ad22058fe76fe1fd4,0x43eaa09f8a3e72480ede75,0x4dfc25a648a49c1c9094d4,0x58cc40dead425d8da1b08d,0x644f132e7b4e8ade26bc95,0x70759b1168cc58ad303eb8,0x7d2ded1d144a9e65b7bf68,0x8a637e4f361d4458f75557,0x97ff7b9070d5fea9e1b1f5,0xa5e9291c8dbfec2faf55ce,0xb40644cc91e489ee8a6c9d,0xc23b677fa7238fa1f852f3,0xd06c63bafef2c9acfce86a,0xde7ca182d64789eea9736d,0xec4f78d44d35252a7729b2,0xf9c88c9c4d49545d2fac07,0x106cc276926629ca69ffb12,0x1133f99980d9b28420ba6d0,0x11f0996e2bc6c599bb614f6,0x12a128f9306c5a71a484ab8,0x1344500d0842c3fc506cded,0x13d8db7c715a5403fef8608,0x145dc04c375ce40498263fa,0x14d21dd7616ace3e7a02b23]
scoredMarks money32 [0,0x78,0x109e,0x17941,0x185bfc,0x139342e,0xcce3647,0x70c4d288,0x35870abc8,0x16550a4f07,0x8500bc6db6,0x2cb3f1c1b1c,0xdb35069921b,0x3dc2e84773a6,0x101b7de15f6fc,0x3e94db58ec158,0xe38a063359ca9,0x309a090aa0eb0d,0x9cbb2c7e3a1686,0x1de902338152f47,0x56bd2063fb4ec99,0xef8efa55f3a5a7c,0x277ac0f48c0a8d59,0x639ca7184baac256,0xf0fddac5eb00832d,0x23017d727508aa70f,0x4e4ac667924d94a7f,0xa8c68f44d93adf7d5,0x15f3491daa600640a6,0x2c270333a22a96c150,0x55f59cf99ee008e09c,0xa22d72905a86f27336,0x128dbb9691cc9631413,0x20fc6331b2d02c8222e,0x390514a300a8fee79ab,0x5fee9b0ca1c7a56112e,0x9d3de116c2021d642ff,0xfb55bcc6dd413705ee3,0x1881fe76dc797e41b306,0x255b1e612699ccacf7f5,0x37add37e9440915fc13d,0x51398520fcfba15be548,0x7412e7542cefcd38258f,0xa2a279c3b667fe900800,0xdf9df7515118cfd2a1a7,0x12dfc9d386d7eba477956,0x190e6b1d1a305df828898,0x20ba127482a126b9800ac,0x2a176893a764e456463f1,0x3559e87cdd5e832cadd76,0x42b25648dc8276746b66d,0x524d44e93bf34ec5f9ee8,0x6451b6e43c36511ca7129,0x78dfe13d74b78334e75b1,0x90101430a9c44bc4eccdb,0xa9f1cbd648cc6dfd7b4c9,0xc68aeb3fb48c8c7b2a37c,0xe5d7266159ff0ec99e2a4,0x107c7a10afd188eefa1329,0x12c42c9f6a35b0932ca1e9,0x1532477aee48887a74a8af,0x17c3e49777a185665c13d2,0x1a758490f6f73e769fa54a,0x1d431c4524aaa30ab88236,0x2028250fcfecd08122740b,0x231faea8fa343a480e3b84,0x262471b2c2fef720e53bc1,0x2930e243cf35f89ac856dc,0x2c3f4217d1bd25e57d63e8,0x2f49b26f4fb13c7793678f,0x324a45ec4e635f9c8eb059,0x353b12cdc4945ae18d8104,0x381645c8e33fa6b46c417b,0x3ad6357089d52afc782ff5,0x3d7575b9d04a37af556445,0x3feeead85542eb56f81171,0x423dda823b0da23a65c782,0x445dfaba2f11dbcc3f49b9,0x464b7d839800f8117b1293]
scoredMarks money64 [0,0xe,0x23c,0x33ab,0x361e0,0x2c19d5,0x1d42c69,0x1055c0b7,0x7dd25bc7,0x353bf1605,0x141795440c,0x6d8b81c211,0x2208b835964,0x9b841ce6a0c,0x291ba84ac999,0xa1de3cf19a17,0x2546f72ed6f26,0x811a3e021df96,0x1a5e5470e1709f,0x5196c893bbaac5,0xefc46f41362237,0x29f0e66fec64802,0x7012a4aa8ff21f5,0x11e92be23633ca4a,0x2bea68ee8c5dc8c7,0x677204a8fccf9c15,0xea802dbeb3b10d89,0x200680f3a5c29fa05,0x438db757b6d7fa58b,0x89bfa285a64e1ee64,0x10fe0c63881dc7f5bd,0x2080ae7a0d77889599,0x3c51f02caf04a0711b,0x6cbb6abba3c92c708e,0xbe9283393016e35a51,0x14516d43a50c7fd7c0b,0x21c432e0d069670394a,0x36b886e21a31f1f8c8c,0x568d8376277ebd19089,0x85bd212ee9db3c5087c,0xca0d28da51761a71096,0x12ab9522c88727478259,0x1b0912e7f2b8e4071f2f,0x26604bea033012bde41d,0x3571b93e00e7ba93a36f,0x491540e2742e5836ae4b,0x6236a728ef5f0a6b86ac,0x81d09e082195393b32c0,0xa8e6b325aa0da026a335,0xd87e73f98bceb0baf88a,0x1119828958b637805a043,0x1552780d910619211e836,0x1a40c7fec6ddd759b75c4,0x1ff0cdc094aa529f39628,0x266cdf32e346e6b958951,0x2dbcf65f819ee376fb26c,0x35e6663b755e254e27ce1,0x3eeb9b5dc98d2d5939360,0x48cbea1bd61a50ecaf308,0x53836c0f7ed563e1da0cf,0x5f0aef4955f7168524b4d,0x6b57f91328801d1f19161,0x785cdd1daf32c88ed1215,0x8608e867d2ad6031a5809,0x94489d7ac378940021312,0xa305fe2ebe04f22d2f0cc,0xb228de7668d78ade21ed0,0xc1973be127f051818262f,0xd1359692cc145ca118d3a,0xe0e74a08a0c37b0f4a694,0xf08ee5abd4a3d188dbe2d,0x1000e866326584c98304cc,0x10f4832afe6ea2a64f4cbc,0x11e1e3a45dcdac1969d4bf,0x12c7398a9e20e999b325a3,0x13a2c58a8cc83afcf406e3,0x1472df4f6797f001f07cfb,0x1535fb17cacf840bf99b66,0x15eaae91ce10a1e3a8ed54]
end Q25K1

namespace Q25K2
scoredMarks money16 [0x5,0x152,0x2424,0x28642,0x20e248,0x14cabbb,0xaac987c,0x498db18c,0x1b3d0bec4,0x8d7491d4a,0x28dad4c63d,0xaa0e1bd538,0x283fe7a3eeb,0x8bd5d538973,0x1c0d64c64689,0x53b0671b6fb9,0xe9444d2b9174,0x262397b6eed58,0x5e037dae79df8,0xdb2525607e207,0x1e493aec0d4300,0x3fb540637c2ec7,0x7fd04411f4c757,0xf521b77cce272e,0x1c261f70e806e96,0x31a4434deeb3da9,0x542e1431f00b8e7,0x897d1d141da0909,0xd89d430999e5edd,0x149adbd715ad2ff8,0x1e55b5f690c4d4b8,0x2b410e483dfafd99,0x3bce82eb78af7e8c,0x504776c458c2d232,0x68ba354a4b3eab9b,0x84ea8215c3fea447,0xa448a721f24ea097,0xc5f1695d6f9242e0,0xe8b80dc04705f280,0x10b3a01f35711ce01,0x12bfa1ce026dfd2dd,0x149801cf5a913f3a8,0x162785235b68009a0,0x175cf650f188e1606,0x182c6e1cc766fc62b,0x189006d5d87515ccb,0x1887f04cc68a7aa76,0x1819f17f0f1529932,0x1750771178a670c9f,0x1639586638ee433a8,0x14e47fc69faf706b2,0x13629dc1e3da65056,0x11c406ad6f94d1097,0x1017cdafed8c7255b,0xe6b254f835b73003,0xcc903debcf2b2ec6,0xb3a03502ffa57b67,0x9c470232d7e1352c,0x86c79e7e7f5605eb,0x734789a482787926,0x61d3c057b21dde47,0x5265cd980196ca4e,0x44e8996769a7fe49,0x393cb9fdacbd6e96,0x2f3c2885ca7912f7,0x26bd4f0c2fdb5fb7,0x1f957368b9469b5b,0x199a8be48e3271d1,0x14a48f70303c5650,0x108e558d06452d44,0xd361a6fd5b4e637,0xa7dbaf4e716688c,0x84aba3670e82de7,0x686204a4e101da8,0x51c3f232391128f,0x3fc680368051e99,0x3189989bae8ef14,0x2652c3ba2f4d547,0x1d881a6c8e626ec]
scoredMarks money32 [0,0x21,0x3c1,0x431e,0x368c5,0x227708,0x11b3ecb,0x7a32b6c,0x2d6224fe,0xec9e5764,0x44ad62340,0x11f8922b9f,0x4482b36264,0xefcb88d2df,0x307fac0147c,0x91f7b6e443b,0x19ab5c6f57d8,0x43d37818d67c,0xa8f6d87d93d9,0x18e39cd392840,0x37abfbbb941dd,0x768382df60171,0xf0b780e26cc4f,0x1d391280fece9f,0x3665677e3954e5,0x6137eab2c94c08,0xa71ed609398cb9,0x114c4a759c46206,0x1ba3e9bdbc38b45,0x2aac6b332b1db39,0x3fbd87ffc7e4b49,0x5c398be533f5f0d,0x8168c3df2af21a1,0xb04c7932f2d9aac,0xe96e7409efde3f0,0x12cb3e8a1da89110,0x1793b8e0ca52bbe2,0x1cd4e08f2a046477,0x22665b9e7f19edec,0x2814fa630414bfca,0x2da6337b80fc628b,0x32dcac29dddb2993,0x377d3e6c4243751e,0x3b53d984e1f6ada7,0x3e37a16ce64b03de,0x400dd37580476505,0x40cb2a2b46490c9b,0x4073b55f8ccd96be,0x3f1951afebbb6136,0x3cd913e6a8b5b1fb,0x39d812f64829bc8e,0x363ffe5ed1b284e2,0x323be183ee8a7bb4,0x2df55c506284ce6d,0x29927caf7bc89ba8,0x2534487eb21052f0,0x20f5f0a49569ed07,0x1cec960c8f38c954,0x192780aff308a725,0x15b0a69601d770ac,0x128d6319def3c346,0xfbf43f0b1d6ba06,0xd44d7b6aff9d8ae,0xb1a7001b5d15089,0x93ace6000fdf947,0x79fb7efd787f4a0,0x6426e5b1cc5f1a2,0x51c0f1cf79f18fc,0x425db45c010354f,0x3596aa8327a241f,0x2b0cda74e78e710,0x226a0e01dafbc41,0x1b615be11e17792,0x15af2bd0325eafc,0x1118dbe062c4cae,0xd6c26e8d0a2a4c,0xa7e65bbf1365e7,0x82bbecff054e44,0x65652c8bf54b1a]
scoredMarks money64 [0,0x2,0x80,0x92d,0x7913,0x4d91e,0x286851,0x11ae25b,0x6a8c59f,0x2335408d,0xa5c84b57,0x2bfaf19df,0xa9f6956d8,0x25afbc155f,0x7b9a174313,0x17901e6a90b,0x432fbf94efe,0xb3e5024ca43,0x1c61b71c0faf,0x43c7f099169e,0x99a07f5190bf,0x14b636a407198,0x2aa0e029c18e4,0x53e7e8f3b57b9,0x9e45ef2fcfb37,0x11eaa9f6d7dddd,0x1f36be124d74d8,0x3464599439a991,0x54da47a44195c5,0x84c9b7b40a12b1,0xc90e1456d23b3d,0x126e574dc3df66e,0x1a37ecabaa10caf,0x2436256a7180cd7,0x309c19eeeb84e2d,0x3f7c44859e12f1d,0x50becc41c8d5ec6,0x641b0f0e5a2965a,0x7915e91b941311c,0x8f05a0aab60dd4d,0xa51b8a012e26b34,0xba728f767aa71f6,0xce20fb7b7c13aee,0xdf4b58270ce51a2,0xed360c9c5c9adf8,0xf7539aec18ff8bc,0xfd4df1a6cfac081,0xff0a0b22d71a2c3,0xfca5e926502f28e,0xf671b75cd41fc42,0xece5649aa11ab3e,0xe09443cbf635d02,0xd220422b6adc693,0xc22e05f54cd70a2,0xb15aeb9da45f243,0xa0356da49e5d263,0x8f381f9e6802ccf,0x7ec71519efa5da6,0x6f2f572cc1d2fce,0x60a7efd74f5dbb4,0x53540d295f7fd44,0x4745c8bc7b33c95,0x3c81340e25b9a4c,0x32ff61b4c84de86,0x2ab13a2676a2a22,0x2381fe53ccc85b7,0x1d5969ab154cf17,0x181d702e84a3e82,0x13b39cb536ff3d2,0x100217facd44b90,0xcf063918262491,0xa67d4c0db443d1,0x853db5145d3bd8,0x6a21f919f20605,0x54281c44b0254a,0x42703c424c19dd,0x343a43a1d81421,0x28e3147a9d8d15,0x1fe172e4a7dbcb]
end Q25K2

namespace Q26K1
scoredMarks money16 [0x3a,0xdcc,0x1d46c,0x28df6e,0x2986d08,0x20c87aec,0x150b6c27d,0xb5acecb44,0x54768fdf72,0x227d2983cd4,0xc8e7b940131,0x4202ab5de1d8,0x13c48bbe9d823,0x5709f86e8810c,0x1629fe1dec9ba7,0x540e68af8401c6,0x12a3ed578ec7865,0x3e2781eecd878bf,0xc3864871fe34487,0x2464d6ec90c11aef,0x66edbd30ee7942f3,0x11535f808c45e26f0,0x2c8c0bc37f18705c7,0x6d985c23112de1fb7,0x102876fb3c1d65c6a3,0x249de50c38fe49403b,0x4fdb0bb4c842c032ee,0xa7de8bcb704d818602,0x154ab6454974e396011,0x29c59d3763a6aca2361,0x4f54a5ca977db1018af,0x920654586507edfdd66,0x104d4531bf5fcdb1918a,0x1c49c0a41acd799fae23,0x2fbd604eae1e5d20b5e1,0x4e6fe405a9fcaf0796a9,0x7d9815ceeaf29fd95529,0xc42e043e9d9282641599,0x12b39a75481190e77737f,0x1be1558e13aa0faf59a99,0x28a9ad8fcee4bc6a6928a,0x3a13224dcd4da59a72eb0,0x514bb524092c39a9fd2c3,0x6fa4fc4765eec1855898e,0x968daf93fff9abaa43571,0xc788f34d0c46ab063d81d,0x10423dc3ba44a7ca9523dc,0x14de9cc29bb4be97933a57,0x1a65850617f636920f9b91,0x20ed31e0ed13ff5f586a76,0x28898a869ebc7f9fa2b434,0x314b7a4cf533dd0dfcc93c,0x3b405accc7b25c121850c9,0x4671716d9f3b81235d9e35,0x52e381826c53bf545c9953,0x609674a8215d8ef4a46320,0x6f851c1b884df69304e28e,0x7fa50e9558794a16684d9b,0x90e6a64df2b1b1063b6d16,0xa33521b6c2d0e1b1590d3c,0xb676e740e172d00dd488ee,0xca8de998730aeed9c40253,0xdf5826c66bee77e69b0daa,0xf4b03a78404a6b1c4c845a,0x10a6dfade41febf7f48a1cb,0x12067186682605739bf5c60,0x1366fbada685c68393dbe48,0x14c5b196a9e7109c69490f2,0x161fc0e1ada46f7654ba7d2,0x17725a6e760fd46e353f0ae,0x18babb757cc0a597c68606b,0x19f636be88764b1c4f91287,0x1b223de375d78c4b59b68d7,0x1c3c6a603b8dcc86a069e28,0x1d42860cf687873354fe1de,0x1e329290adf29452ace1476,0x1f0acf695a4bf912c44c263,0x1fc9be4cb9243c40ce95cc9,0x206e25daee7aff750f87b03]
scoredMarks money32 [0x5,0x16e,0x30bc,0x43e03,0x44dbfc,0x365836e,0x22eb526b,0x12e1cb5e0,0x8cec5c2bf,0x39cbaa1aef,0x15278ecf0e2,0x6fe763caf90,0x21bf6424ca71,0x95c102e5cbdf,0x2675687a694cc,0x933058e1bed50,0x20f593e1f420a4,0x6f08acf49b7c34,0x16113b53365dbb3,0x4276dabf62fafd6,0xbe2fbf89fe41680,0x20675ad0e20f097f,0x545cc707cc8e8b0a,0xd23b25c1037328a2,0x1f67d7f01ff1d3a61,0x48221eeb64bf425a3,0x9f7b4b07146ac1392,0x153f544b4710041ce4,0x2bbb80d0215da40563,0x57088f7606ceefdc84,0xa7b1872e101d70bb33,0x13933b44492d886cce7,0x237b18a3f3d2bf69b61,0x3e7af644ce7035aecb7,0x6b01b25240b50bc4e83,0xb26ade422fd1ba34de9,0x121e6b8989d59b18eadb,0x1cb7a3afbb8ccb947cc1,0x2c706c1511f138cf8006,0x433428469ff2d51dc916,0x636868aaba62640d7801,0x8ff5511eb67911fbe0dd,0xcc47dbdd6bfb78bd1c2c,0x11c4cb4c7622d8d7282eb,0x184630a3ab0c85ba049fa,0x2094774b5aaceb1b62326,0x2aff7dd13fae365c6a07d,0x37d91ef351b3950f146b4,0x4772e0f0e71e4f940ce4f,0x5a1b8e0f78865e3a3bea1,0x701cd45d4e2b3c84a5fc4,0x89b9044b83d3c9e742a43,0xa728fddd7f7bbac30f044,0xc89a551aa34a5c6d506af,0xee2db1ea01245118594bd,0x117f56e54b4ff7498cf81e,0x145f477f94c9d0970df421,0x1781d7cd480a79ef3949de,0x1ae526e68039ae98135f8b,0x1e86466ca14f9b02970a6b,0x22613f8169c998723e5021,0x26711e8114bb6a61464c31,0x2ab0050c717adf31547cbf,0x2f17415d40c4d0ebfbf4d4,0x339f6971ad6a6a88de502d,0x384078730e0c311b3d141f,0x3cf1ece550a9f363b8927b,0x41aae69c882739df47cc84,0x4662440c40308f3b018a7c,0x4b0ebf1339ecfa6dc9dced,0x4fa709c22cd3036de26d90,0x5421eba8aa2655bf528992,0x58765fecb7988187eb2bd1,0x5c9bb3ef0916ad93f3d355,0x6089a5a983cfbae7900ff5,0x64388080d4e0ce18f5fa3d,0x67a1371442eca19c9c5e28,0x6abd78c2a4d9397a2657a1,0x6d87c2173b3dbb61a6d5c6]
scoredMarks money64 [0,0x30,0x6a7,0x9663,0x9aa19,0x7bbd11,0x50a256b,0x2c386ca0,0x14eb23856,0x8b30cdd8f,0x33a7ba6375,0x115032d622e,0x54aeb2018b2,0x17ce004dc20d,0x6321fea7622d,0x1807e7e22552d,0x573fd6be49d5f,0x129d9155c99047,0x3bfbdb0be7058e,0xb711abefcdeb0e,0x212d2bb14716eb6,0x5ba5731b93f3753,0xf1c8e6357a5dcc8,0x262976ed75ffcf9e,0x5c703c6fe8b246ba,0xd72cb1e655114dc8,0x1e22ac225a00bd2e6,0x411c1a78820f9c757,0x87d684b4291fae4a1,0x112086877e6f1b6141,0x2173eb74260d4ac652,0x3f571a7b70a957595d,0x74646313b42612cd52,0xcfcbf8d405b43bc214,0x168cf45f69939bfeeb4,0x261eccb97b0cf78c4d4,0x3ecbceeb6335d24eead,0x64e6906ab45bf8a4cbd,0x9e4896ec926d90a3d3f,0xf2a189dd11469431445,0x16bc0d5253db7515d23b,0x215d1a92f16052119ea9,0x2ff80f1cbe52fdae4355,0x43a05aab08a99680eaf9,0x5d905f0a9acd25047901,0x7f25621ed1c36e08fa66,0xa9d92e327f194f26ab74,0xdf39a5f42b01ab525f1a,0x120debfa1a31bda9ea7c9,0x1705f774755411ef71e1f,0x1cf464e911a4a246f677a,0x23f05e27ada10ac784719,0x2c0ee0209c008a77a51a9,0x356218e323b30a35d2985,0x3ff8d4c009038f6c9bac1,0x4bddfbec4979292db5cdd,0x591821bd744178ff103c9,0x67a9272b55c05d538243a,0x778df3412460f7a2e005e,0x88be4500c3e004fec5000,0x9b2ca260efb9b48fe7c89,0xaec6672c8ee5447ae68e6,0xc373f49d262f40edc3aff,0xd918ffef0caddca0012d4,0xef94fb82a39597d13c598,0x106c39416914bf18866179,0x11e7d3ad49f80ff2b75b13,0x13697b58a2fc50ba08705e,0x14ee6b0471eae344e498f4,0x1673c4e30e5052e12d7df4,0x17f69b9d1ba341dcb93267,0x1973fb6c77043155068c60,0x1ae8f36f21961f61809cb4,0x1c529f40b8470a2f9a04d7,0x1dae30c48d408a1a5d856d,0x1ef8f9e0aa87b3386356e8,0x203075c89a3aceb4780a34,0x21525169275a23999c5b22,0x225c7291db15fed63fbed2]
end Q26K1

namespace Q26K2
scoredMarks money16 [0x13,0x407,0x6b4c,0x75a07,0x5df7d4,0x3a4eca4,0x1d61db30,0xc6c8d91e,0x484c438f6,0x170df312d6,0x68b4b62966,0x1ac80c4dd0e,0x63c0f4f9e9c,0x155001199989,0x4355e30dbaff,0xc5cf224ccabb,0x21f1e86822e76,0x578173d76b9c9,0xd4a2fa4a91646,0x1e8c784a2eb504,0x42a2c30f514958,0x8a5244eef23e05,0x111ef1a6f97bace,0x206c79b853eaa0a,0x3ad7e5dc1a56290,0x6688cad8dd947c1,0xabd9e37f7676b14,0x1157fcd4a0fe8089,0x1b060622d86f8821,0x28afd26f878e9aca,0x3b45ecd5411dd3d0,0x53a84068efbf0e41,0x728704aa5de0902a,0x98412aedc7b34067,0xc4c52c3ce5b9e8f8,0xf779b1f776c4ff27,0x12f3322e5a494a08c,0x16a3994dd2114594f,0x1a66038a22b431e1b,0x1e12c7f1b50c6e793,0x218088a5b696e193d,0x2487a8bcd81ee0da4,0x27059e255d4d5d3e5,0x28dfb43a30a84cf35,0x2a04ed5c69d4620bd,0x2a6ed77f6ce8ca1db,0x2a215116c6aeff396,0x29296130f6e7565de,0x279b609853fef81b8,0x2590bf61475704f08,0x2325b2547d6af76be,0x207708b39ba543b9f,0x1da0590497ab938bf,0x1aba9f47ccdb9ef9b,0x17db540a01211b47f,0x1513f4b7023418231,0x1271eb9927f17f3bd,0xffec105ea66c0a10,0xdc07e7b4bb252918,0xbba2ea210722053d,0x9ec68fa513b8ebe7,0x855dc55f19902e43,0x6f3cf6d56d246e53,0x5c2926128974ce39,0x4bddeb76c520ac7d,0x3e1255853eb612c1,0x327cb5d491b5761f,0x28d57507b2616568,0x20d90e795e30fdd4,0x1a4956dafd3e637f,0x14ee30c00b201d01,0x1095cfdbb3283d83,0xd14a848a3464221,0xa4523139485ec8f,0x8072cdd095dc799,0x63faf15d135b658,0x4d8005de37920da,0x3bd55118c3fc2a3,0x2e0362b5d51614b]
scoredMarks money32 [0,0x69,0xb17,0xc238,0x9af9a,0x6027ca,0x3082166,0x148edfc5,0x78098249,0x267259582,0xaf8c63921,0x2d2e6d510f,0xa97954c835,0x247d9322c64,0x7444af8a7f4,0x158add63cdfa,0x3bb992ad8e8a,0x9b8cd95f99af,0x17e14144b8afe,0x37836d644b8b0,0x7a847d49d988e,0x1016c40bee8e08,0x2043976d38eea0,0x3de4bbb8218771,0x71d15f147788dd,0xc905856f2dbca0,0x1559696fcb2adf4,0x22f5d1d95533856,0x37408d6b1811fdb,0x5465128d2d524ba,0x7cc032c1ced492f,0xb2ad2df8d232cee,0xf840ca6c5015320,0x14ef86632d28eeb4,0x1b766eb09e641b71,0x230ec4d725fafa35,0x2b984e806184e916,0x34dbc1070c26bf19,0x3e8c8c85719d1f2d,0x484d51f352f4b1ef,0x51b69ef7cc797b3c,0x5a5f283c1c281240,0x61e47a6b7cde6a8c,0x67f307a37dd38d74,0x6c4c957b8f4d0df4,0x6ecc56f16258e9e9,0x6f685d5b4c6268cb,0x6e30703ea029b9c7,0x6b4ab2f5037a8eed,0x66eebaf0883cdd4c,0x615fd3fce7d67db8,0x5ae72a4c008efc8d,0x53ce7369de3e3a78,0x4c5b8188e8dee652,0x44ccfa8465ddbf94,0x3d583e4af73ae66d,0x362864dfe3a56743,0x2f5e253c5139a973,0x29106bb330ac1b83,0x234d65d104978f80,0x1e1bcfe249456294,0x197c5a329321a7e0,0x156b071ab3777632,0x11e06d49ba8ccb26,0xed2d25d5f5ca1b7,0xc371881d0c67668,0xa017e852fd6cf81,0x82634df41baa13d,0x699cc02bcc0de32,0x551813c0a6c2c19,0x4436fb097f613d0,0x366aaf5ea40697d,0x2b348555c945eba,0x2225b430bbb43b7,0x1ade8e7daad48e2,0x150d5ef956a0d16,0x106d121a5afc561,0xcc3cae1eb47e64,0x9e17905c023976]
scoredMarks money64 [0,0xc,0x180,0x1adf,0x15bba,0xdabc4,0x6fe582,0x301777d,0x11cc145d,0x5c7aae1b,0x1ac1e3ab7,0x6fb37b1f1,0x1a8b3fbeb7,0x5caf16071d,0x12b4a05bb42,0x3831fb53d50,0x9ddfc64909c,0x1a0a35ccdaa4,0x40cf596ee94e,0x98a892e66239,0x15560730699b8,0x2d6c5b963b0d0,0x5c4c527e2d4e0,0xb369b16907648,0x14e53038dc7f3b,0x2565d895cf4ad9,0x4066a85ca8d76f,0x6ae0f2faf02403,0xab325b456c3732,0x1090a91a573d84f,0x18d1cfb44b20900,0x2408b1e9d028b74,0x32c07061940ff32,0x456bab6f63194a3,0x5c510f4e343b973,0x77788757c604e18,0x969c1da44170aae,0xb91f78a6b6b9ff1,0xde103cccc2d0561,0x104306723707ebbc,0x12a0a336c4a8c826,0x14e0b967da0954eb,0x16ea614d61e1370f,0x18a6f06025c69692,0x1a03c4aa6af6c040,0x1af3a19cebfa9d51,0x1b6f7ac6c9a3a675,0x1b769f5652bca71b,0x1b0e4fabfb669e02,0x1a40d8b4bd2610b7,0x191c5c98f13c8dc1,0x17b174977a284278,0x1611d53a52b3f59d,0x144f163069eb9f54,0x1279b45256913ad9,0x10a058faaeda8074,0xecf67c2922b1b16,0xd10cc095927094b,0xb6bfae4c794a66d,0x9e61c05fcb7997e,0x8824c3b9626441d,0x741edccc6d9cdef,0x624fd40ba570a94,0x52a63b01c0f88d2,0x4504218ed40f1f6,0x39433215208727d,0x2f382334507052a,0x26b57e7ad7754a8,0x1f8dc65d9c4fa0b,0x19950c2ff0c93c9,0x14a20a0507dceb1,0x108ed559f63c808,0xd393edff653898,0xa82f23eaf01273,0x851668c56506e3,0x68dadcd05ee403,0x5242f43d394e00,0x40455ebfd57be2,0x3203a303e4344f]
end Q26K2

namespace Q27K1
scoredMarks money16 [0xad,0x27f8,0x53470,0x722a3d,0x71e8d5e,0x5852748a,0x37b241527,0x1d87361e58,0xd7e3b53f9c,0x56acaa3652c,0x1f0983dcf6d0,0xa089e5341223,0x2f51c7d94a8b0,0xcd26540c8622d,0x3374dbbfdc767a,0xc049cd7efcc53d,0x2a08450712304eb,0x8a328fcf0bba1d4,0x1acd316b46082c38,0x4ec277dfe23695a9,0xdbdcf62f82648521,0x248aac3553e72dad4,0x5ccc4796d8a2d3f18,0xe19020ce0c49cd495,0x20dde1bf3b355761d1,0x49a1e5b753fb4609c4,0x9ecc57626947f8b32d,0x14a35a97f2bfb48a093,0x297108a230bb46ad381,0x507867b5a0170eb6768,0x974d47c62ab6dd36bf9,0x113ce6bd7573fd195477,0x1e803302108a8f54dd5c,0x3471adac2b8f4d2fff83,0x57b9093ce4102ea71ea6,0x8ee4f6c1f48c896a6661,0xe2e8017c4e1276c4693d,0x15f9741f61b29c99b05e8,0x2141f167af83829857164,0x3135ffcd4cee909f90b82,0x47425357bbaff90f31673,0x651286ee75b4df92299dc,0x8c8d966934c8bc82fc4b3,0xbfce5cff5e2788711bc0e,0x101184182d25d04bc6f568,0x152c89b3162537b3503236,0x1b745a6a36d8644851dbb0,0x230ec0cff1dd7e980b9224,0x2c1fc0277569de8c63beac,0x36c86e0126420d37c14fef,0x4325de41a36b4a7db78033,0x5150285d3682eb0172eb3e,0x61598958e62c8fa7ef76f9,0x734da4622ade50dc713874,0x8730e3c0439cfd6742aba7,0x9cfffd26354b11eaf45524,0xb4af9e2975705d1b543982,0xce2c46cc5e507b119aa169,0xe95a57c0d8fd43e9ebb68d,0x1061657d838cd0503619274,0x124357032642c26697605cc,0x1438619f346ceb05b07c790,0x163d0f3bf3d02e58e8cf4fe,0x184d9b232a62d0fee65b661,0x1a6601dd1b781658664efe2,0x1c82112c462a16abe1b79f0,0x1e9d77a91f036c765edc05f,0x20b3d3cd7c959e59ec9fccb,0x22c0c283d64511bbc42a91b,0x24bfed768a0703add0e5c83,0x26ad195b9ccfbfe7c3ad30a,0x28843452c9d3962060b3f4e,0x2a41642b8a78d6c02ad496c,0x2be11424ab307bcef2d0706,0x2d60018628923ef005c0b95,0x2ebb4669d723b23f1a09bdf,0x2ff06225dacbcbaf9540346,0x30fd3f0e123e7c12451afa7,0x31e0359535f811b63af6ae3]
scoredMarks money32 [0x10,0x424,0x89de,0xbca72,0xbc11e0,0x91ddf49,0x5c1f9ba5,0x30f8cc6b2,0x16767aed88,0x90fc4e6413,0x343727d61c9,0x10fdce174c23,0x50b96979bb6c,0x160d022789e58,0x59459f4a12770,0x150be88f269f65,0x4a5872a5fef788,0xf704c4241e159c,0x306f8083ef7e632,0x8ff9684d2bc7d34,0x196b883e43c64042,0x446eec6c7807ef42,0xafffc4cdf941a8b9,0x1b163997ab70db36d,0x3ffe5d5e6eaa56d38,0x91530d83cea26abdb,0x13dc4d6acfd760c274,0x29e1c286211217ed04,0x554d978d715f390b1d,0xa809a6636f992df103,0x140903f6fa088456249,0x250f2b0ccda89487e8f,0x428ac82a729f8c32aa1,0x741c57d12606ce0f79a,0xc5190a91fd78a9b1386,0x145cfbacc758e6c4685f,0x20cfe0dd49f04bf5fbb1,0x33963119f079fff9e63a,0x4f35250eaec84e5e9f01,0x76e2149c3666805f3c0b,0xae94378bc2e0badbb7ea,0xfb0e8a001c5090d76f4a,0x161df6b87d8f67ef1954a,0x1e954514715e9618b2f97,0x29860f4b45e10959eafc9,0x3767a9f9868f1d67af3e5,0x48b695e4ccbeaf87819e1,0x5df11c5c04eb468f96d23,0x7793a7434d07c9eb47124,0x9615072c07cea9612b362,0xb9e2d2fd68c0997afb498,0xe35e0175fffcdf001d939,0x112d7d08dc7f1693f88330,0x1488f04ccaa3ce80af6b96,0x184ad8559b6f69491a45f9,0x1c746598878e76750e669c,0x2105410d1a57519934c9b2,0x25fb7a3d35a8e7a6f78416,0x2b537e0ee89e74a98a4003,0x3108176905111c1009a483,0x37127a6c9929f8795f4eb9,0x3d6a5a4109e12139b86634,0x44060885670941a3a67980,0x4ada9c9a2676d494b420a2,0x51dc205f3d960efa1be22b,0x58fdbfdeda85dea103de74,0x6031f9b816cc1098575a83,0x676acedce7f9a3bb436462,0x6e99f1226e43a3e30a6575,0x75b0f0f375434eb2ddbf13,0x7ca16aeb1ebf8cc22d2141,0x835d3615b76e1c73fb5dab,0x89d69313baeb7c4fe93f01,0x90005b8a18ac985b131199,0x95ce306fade4b824678e1d,0x9b34a52bae8ae43986c296,0xa0296551b661c986d4e9a5,0xa4a35328f7078e72cf8aca,0xa89a9dfd57d1b7a46b5ea2]
scoredMarks money64 [0,0x8e,0x130c,0x1a68a,0x1aadad,0x14fa5e9,0xd6f60c4,0x73e1e5a3,0x35e68675e,0x160c02d51d,0x80cc19ce9d,0x2a7c934e450,0xcc985e2cb87,0x38a48e91319e,0xe865976e0a35,0x378592c550692,0xc6bd683b774e9,0x29d1a489f1154d,0x84f04e3228f387,0x190661235c75516,0x47a1c5373eb6ae0,0xc3669398925a4b7,0x1fd38f6018097e11,0x4f6a74ced5a8c6fe,0xbe21b177158b1bee,0x1b590e9d7b1504dd6,0x3c9abae5db811c259,0x8187866f4656dd9b3,0x10b65e6f8e1c52a067,0x215ea73ac8b94eedf5,0x408757b7bcfd06b549,0x78fe9c021f1fcdf02c,0xdc3cc215145c519e04,0x18595ba4196d1f77238,0x29e6d8ad0d7bbdd2dee,0x46381b1d3c7f0ba3823,0x72b3cd2649917281d7b,0xb6ce2fc7322c9371b44,0x11c836bbb568b6f6796f,0x1b0d0804f220bd154372,0x2841f6601b50a65c8893,0x3aa9986b2adc69db3586,0x53c53be574e047b7eaa8,0x75548f4fb633e9a99809,0xa151c010375d8ddf7c31,0xd9e9e741c7a3187bbcb9,0x12171f7fbebd73ba40897,0x17a58b5244f47e052ba90,0x1e71674412ce6dfd88cf9,0x26a1b93d1d3cc6b4e4bea,0x305be8aa53f5452ce7e93,0x3bc2a56a01597442265c9,0x48f4ddf66fa661cda8b67,0x580ccab5e6aa38919d9bb,0x691f11a1364ed660aa011,0x7c3a040a310f34b88c909,0x9164f85ef87a22994c0b6,0xa89fc3000e2fe1e6e4474,0xc1e252e02fd1db7b3ea40,0xdd1c77c4d3d90b3cf2f1c,0xfa35d7d34fc3abf99d223,0x1190e183c3b3aaa83f686f,0x1397d39731f6774aad9c24,0x15b542322a25465e6fdff6,0x17e5d57fc83632884c2442,0x1a25dc6b2613ced3c0c0ec,0x1c715ac95cc9721ef77f36,0x1ec417fca8d3245adc2855,0x2119ada2d802ae75f3c4f2,0x236d9621aacfc3fd75ede7,0x25bb3b1da4fe23bfe2d55a,0x27fe040923761fbddbba0a,0x2a3164f83773a77255453a,0x2c50edc26ec124f0c42896,0x2e585941d89afe8b233897,0x30439c411d29e002b224dd,0x320ef37dc651633e7f9501,0x33b6f0177456deb371898e,0x353881de85a6c844d7e6f1]
end Q27K1

namespace Q27K2
scoredMarks money16 [0x3e,0xbc0,0x132ca,0x14a39c,0x1030d26,0x9ddcd1b,0x4e234028,0x207619e6a,0xb9a55d943,0x3a32eb927a,0x103f22cf5e1,0x4169774692f,0xefc973922fc,0x32706080f6b3,0x9cf43849a2fb,0x1c649c0f7d610,0x4cd677fbdcf6f,0xc34d247146baf,0x1d416d0ed82853,0x425a195a5f391b,0x8ed9f2fec9d976,0x124c4cdba484106,0x23ca322beef44ee,0x42f6650be157dd5,0x781903fb1d8755d,0xcedfe1368f2c9d5,0x156dcb6963a54295,0x223a0c2a21c7a85b,0x34c3e753dd132762,0x4ea037c191331473,0x716567e8f065624c,0x9e7cacd15a699cc5,0xd6eab3d5a6b9e913,0x11b16a7a609e13eff,0x16a9867b106874c37,0x1c41742ff6d8f72a9,0x225411fa395b3de0d,0x28adec3857a2a33ec,0x2f10579a72faaa09f,0x35361718728f6571c,0x3ad8ffa0ee9f765d6,0x3fb7e044847d4f467,0x439beb81404b3df57,0x465cf683c4ad4cc49,0x47e417473f1a2496f,0x482c6e80817a4e922,0x4742300a62b57cbfa,0x45403734ba606edc0,0x424c9afb8f9d1b85a,0x3e94c536abd1031d7,0x3a4988df1c3e13c02,0x359b9c0e4803bcb61,0x30b8b9b6f4b7514f7,0x2bc98ca127a029200,0x26f066bc56cb9ebac,0x2248b0fccab0b91f5,0x1de6f1f504446341f,0x19d943970bf16e857,0x1628113c8a9180b72,0x12d6fc03747513aac,0xfe5ca979fe36c464,0xd5150faf21d9aba4,0xb1443ac5ede15ff9,0x927ef2238cf4e5ee,0x784d0bffc14545d4,0x623115e5b9bd5ec6,0x4fae3607a9e865e0,0x404c76badb4bbdcb,0x339bb61207cb3b12,0x293575ee68038d30,0x20bdc70b31852979,0x19e384ec6a75e6a0,0x14601247db858fd3,0xff6be47809a9073,0xc73f390e12aa469,0x9ac4ad1ba3546b8,0x77b941218122a1d,0x5c3e4734a30d63b,0x46cb16c140e53ff]
scoredMarks money32 [0x5,0x134,0x1f8a,0x21e83,0x1a9592,0x10355f6,0x8093f99,0x3590b7b9,0x133852b00,0x60df58975,0x1b32bac8b2,0x6e3a2267c5,0x1970cd848c7,0x5650f77b7f0,0x10ef3eab9a9f,0x3179f820896e,0x873b73ba5561,0x15b590cba8699,0x349b52dc36ac3,0x78b01fce17053,0x106f1791fecfbc,0x221904d7e9629f,0x438b3914e1d58e,0x8007baeb3c2e06,0xe8b4a8aaf211f5,0x196584da6379adc,0x2aadd6db7316111,0x4522f83b9635bc5,0x6c1ea6888701b16,0xa375d0efa88589e,0xef384f4c553975e,0x1534f2195a2fd722,0x1d2fea645e262565,0x27059596e03edad7,0x32bb5e9fa32e3039,0x4033f10a0c6d3763,0x4f2b339a7cd55f18,0x5f365333bf1d31ef,0x6fc863016de2f895,0x803b6142f85279f0,0x8fdcb6cfb3f53890,0x9dfbb0deba81c328,0xa9f81ff77400541b,0xb34f448c946990e0,0xb9a57f95c307e250,0xbccbc873d56ccb9d,0xbcc0931a94e06eb9,0xb9ac7812b919bab5,0xb3db76274dbcd7b1,0xabb3f896ca5f783b,0xa1ace659ed64a27c,0x9643e5565284f013,0x89f4bd5fc0e72558,0x7d3274c09cadba07,0x70626beba52824b7,0x63d97554718a5906,0x57dab1185a5fc443,0x4c97d4869ab69a3a,0x423279cc4fb1126d,0x38be1787298f8dee,0x30424d4d07d61908,0x28bd442fc9ae4ee3,0x2225f4ee56627cf3,0x1c6e36494397ca0d,0x1784838a77e5457d,0x1355756ff597b79b,0xfcceea34ef45855,0xcd70151e5b70c06,0xa6095faf5e1863a,0x857dcaf4c413fea,0x6ac923a11169932,0x550224967f1be2f,0x435aee828ffff28,0x352049781b36fd9,0x29b813658e67d34,0x209f2bd459dad8d,0x19671bc0757797f,0x13b3a86d5601d5a,0xf3872740d0336f]
scoredMarks money64 [0,0x27,0x459,0x4be2,0x3c4ae,0x25437f,0x12bb979,0x7e9d634,0x2e11122e,0xeb699c80,0x4301bddf5,0x11346e31f5,0x4065a578bb,0xdd6f622734,0x2c069e91384,0x825780f4e8d,0x168fd110f889,0x3ab7b589fca0,0x902a97825d78,0x14f1a89f49ae6,0x2e3b8b5b160af,0x6130e35802f40,0xc31199a62b2d1,0x176a6a6a41d2ce,0x2b1ffa2efca471,0x4c4e614245adf2,0x81f220cdf6bab5,0xd552cfd7d7342a,0x152189ba6accf45,0x2060d56edad95d1,0x3006ebd219e6133,0x450c409c1488593,0x6053d274c873fd0,0x828bad2d325b955,0xac0b84c9acbbf85,0xdcb62853db6f484,0x113e306a48ff8205,0x1505483a41fc5312,0x1903e619459f5186,0x1d15d3c53b5822a8,0x2111d6d36c76ca94,0x24ccd2b1d1e0f52a,0x281d3de6914d9e2f,0x2ade7cab7ff80850,0x2cf3b8608f57ef70,0x2e49e1b2fb982f22,0x2ed8ad9f93259985,0x2ea28482b75213c8,0x2db37edb115ac7c7,0x2c1fa7427e574a16,0x2a00c8ea01ce9c4c,0x277414e99ad556fc,0x2497e0bb7ffc486a,0x2189b0ae31363285,0x1e64ae0296fb6d87,0x1b409584d6761df0,0x18311b7f127677c6,0x1545b67ad38aab42,0x1289bbc0e2c6f2f0,0x1004b6614f40132b,0xdbae2b73bdc256e,0xbadbb9adcecd70e,0x9dc8aa6a5039560,0x844f13cd3a02a30,0x6e363ca5e9657fc,0x5b393d6a324ff88,0x4b0c7b67dffc7d4,0x3d620493a25a1cb,0x31ece216bf0ec43,0x2863808caefdddd,0x208150d04557a79,0x1a07c4d65b75b55,0x14beca820a651a9,0x1074e365d4b26c9,0xcfef496c183182,0xa37e5807d4fb35,0x80020635e9cd0f,0x63d031312eaa6d,0x4d84ae0653e9b4]
end Q27K2

namespace Q28K1
scoredMarks money16 [0x1f3,0x6fb7,0xe4c87,0x134342f,0x12e33b5f,0xe64b1a9f,0x8ec0f146f,0x4a69b9edc8,0x217148703d2,0xd358476e0fd,0x4a7aff4242f2,0x17b45c7f73642,0x6e18f4f3eea1f,0x1d640271a6518c,0x743eac727abb6a,0x1ac445009e07e0b,0x5c5371e1f1e4e58,0x12b7afb6bfca1503,0x3951c1cfce8f9fcd,0xa649d784915983d7,0x1ca6ca7fb6af37220,0x4b4415a08d3c983e4,0xbce0612c7e08cfe11,0x1c5ce06b7bb4c12b67,0x41617351189a43c92b,0x90def5a69718672dd0,0x1351a4b61b2a8d9a538,0x27c15fa2b6cc79fab55,0x4f05dc3eded28261692,0x97effbc9b6956bb7b5d,0x11af26d494cac03b2cc9,0x1fefe6edf7f238c077bf,0x38001d051189d3ae003f,0x5f7285a346ab9bc8bc51,0x9e4d2e5253cf4c2b92ad,0xffbf3ab4eb70f7cafef5,0x192e2f7b74d4e7399de0b,0x26b7d16ee7e7f0cb3cbf4,0x3a2a59c41b504e5ca2b2a,0x557449350e85f8f1e0f06,0x7ae4cee31eec82241200f,0xad2a3788abaa1402a406c,0xef4a66eb5a8b57ff23424,0x1449533451cdc978ea9818,0x1b09116d3abfedc5172f58,0x236e33a6c96f891b2cc3b7,0x2db3442fd6d9a0005f4dae,0x3a11379cf09e524ff4452e,0x48bd9d805387c15e9aaab6,0x59e8e3b999ceb80eae3681,0x6dbcbad4aaaad87b73355f,0x845aa3f8bb8c38a8118485,0x9ddaac7dd47d0c99ab99a2,0xba4a5959c27139c6bc959c,0xd9abc547434ec30aa7519a,0xfbf4f6fe7b579ec2db2e7d,0x1210f7795f89fdecc9291c2,0x148d83291735a430e51d7a9,0x1731fa80194e2a52652f554,0x19faa74f6f5fed852e059c9,0x1ce322ff87c415984d9a745,0x1fe668f9716a1950a9e6c61,0x22feeca82e5b60d9888d632,0x2626b1c7a4b6a032ebddee1,0x295765b29ca56985147d1b1,0x2c8a789af6964e4be77a912,0x2fb935fe2eace2fb2b68d53,0x32dcdc1e469784ac33f975a,0x35eeb2a9ab3246356b536fb,0x38e820eefeefc202b641e2a,0x3bc2c3ee35448215cc9f41c,0x3e788454de4e8064d267b75,0x4103ac0f6b8e3faf66717a6,0x435efab69f5c9bcee162658,0x4585b7e12573682ca04374d,0x4773c25c9f657a4e2595eee,0x49259b8c4f8e0ac6496882f,0x4a986e97788c360be938196,0x4bca1390ef6ac7732be60fa]
scoredMarks money32 [0x30,0xb84,0x1792b,0x1fb71e,0x1f16e3b,0x17b63ffd,0xeba6e150,0x7b39cd05e,0x379d040028,0x161481efed9,0x7d425334cb5,0x282434bc50ae,0xbbdf5338d7ba,0x3292d9399c4cc,0xc9d640124c847,0x2eec968f8461cb,0xa382aae69acc9a,0x21816a8e03d27b9,0x67c25be97d54063,0x1308972846d35969,0x351b9ca5050f5d4a,0x8d41bb91743e0ad3,0x16709e2e450282ed1,0x36a06cfba4bc22642,0x7f9f1e957efd906be,0x11eacb607e67e1189a,0x26c3859ae4b0c59968,0x50e717a1f7d1ca2a03,0xa320121c2f570b1e9e,0x13e32df6cdd36fbc290,0x2594025f4ccc06a1e88,0x44dd8f27fdd84e57f77,0x7a8a3b947e3b7c99b0b,0xd3f44e2f7229755e0b5,0x164bdaac6b42ee2a9b2f,0x248dbc8c1bab87cc9715,0x3a6e5791034c22ee2c5a,0x5b2807b008153c7d7706,0x8aebd56f4fe551849736,0xcf0236e6e8959311b20e,0x12de28c947396605923c3,0x1af3d37080e69276658ec,0x25bf4e5b9d8ef79be2ba7,0x33e05169aaf45c9a136a9,0x460557d40bd49fc1a9fda,0x5ce7be8e151be4a451958,0x7946fede6a6a5e1d1575b,0x9be34c62372ffe93c3095,0xc577e576cfaf9d059b253,0xf6b56124d81f6e32907e8,0x1303c384092102d6c7ea6b,0x17297b4ddf94f762488d15,0x1be3960cb8035aa0ec618a,0x21374fe54ce184f01e5fef,0x2727d110174c1658ddfb52,0x2db5ffe863314635a1d591,0x34e05d81c04dbe8c2892cb,0x3ca2ee5625a19ba7172a0b,0x44f730ed71ecde73528596,0x4dd4242e9bfc453a1ac0b5,0x572e5e457f1e715ab60819,0x60f833c8674e5834445038,0x6b21ed54781786c52054e4,0x759a088da04e17f1d6d100,0x804d80a745a88888250522,0x8b281a8e6745cda5e7762c,0x9614b1806eb38df5e694e6,0xa0fd8216f554038946da6d,0xabcc733a0f00cc7a151419,0xb66b5d93d4ff793dfb2d96,0xc0c452b006a28fd557c5d5,0xcac1e4c04c7e6efe2284b2,0xd44f6f1ce5fb9da766056d,0xdd595e55bc47cb25b28d37,0xe5cd756ca8be5589c9dc59,0xed9b0d095fa18122f3cec3,0xf4b3496960f7583ce82e96,0xfb0944891d2661aa2c0e26,0x100922b585c23bed43688aa]
scoredMarks money64 [0x4,0x195,0x34b5,0x47cd6,0x475064,0x3723367,0x22b9ca80,0x1269ba531,0x86d1160b2,0x3644b8b4b8,0x13818b88429,0x6561a490317,0x1e0eab66911c,0x833336da30f3,0x2129dd7190557,0x7d00ce5425478,0x1b95c6d4d2eece,0x5ba35139806c84,0x11f886e381bf7f6,0x35710fa2f999952,0x9715946e96fc282,0x1972bb137a8c2ab0,0x418a2ef671eab226,0xa1aa743c1a0a3081,0x17eb8d674b79464d8,0x3673097650feee1b6,0x7761678347fcd285a,0xfc82142dfea9567fc,0x20402fb099b3b6a8a0,0x3fc31e719c9bcc261a,0x7a1ea86baf87b813fb,0xe2d9063b124e437df4,0x1992c4c022da2a54725,0x2cd6d0eba286fef1768,0x4c80b8155e049381821,0x7f23dc199a67141b7e1,0xce03069cb7dff61f342,0x145c5a14529599755cd5,0x1f7345eb2291e593ba98,0x2f7ee34c38c51a1feb05,0x4630326e4bc30347cd7f,0x65960d780fdf0742552b,0x901fdd5b23ed286d7234,0xc89b4667adbee5a85e63,0x1122c3dd71f0aa985f6eb,0x1703f7a61301ccde5aa92,0x1e677ba225e2b1b47bcd3,0x27896d08615037438ffe1,0x32a63c2bdfe5c6f6dd535,0x3ff8f5b6703aabba91aef,0x4fb988c5ab3c1fe5731f3,0x621b1ba4a54f78f3bb4a5,0x774a7bc03ca65a52d7e1b,0x8f6cb06b2eba491187e4d,0xaa9db4630e37a4bd59758,0xc8ef58927f5e3aebd2d07,0xea685350eaba7ed4684c7,0x10f0381a26db6c7cba9b09,0x136af6279a3ad595399a08,0x1614dd552276f94eba4dc3,0x18eb4249147ca352cd309b,0x1beab608cccc911477a353,0x1f0f10a5b4e0a2c457f31e,0x2253806def34cfa489ac7d,0x25b29cc76c16facdbbd7ac,0x29267b9fdbf4a7698e2ed2,0x2ca8c853b331b4c54fbd81,0x3032db1bceb58619bd7b9b,0x33bdd066375d91a3faa0e2,0x37429fe1319e0981cde57d,0x3aba33523cc67790afdc7f,0x3e1d7d7bf2cc33569d62bf,0x41659149c6cc1211d44e2b,0x448bb93c17520a7cb636b8,0x47898eb60706b8423f71dc,0x4a5910767b3cb018a9c375,0x4cf4b74c181180ce8761a6,0x4f57880db7100a0d7d51d8,0x517d2212e81c27d748a3e2]
end Q28K1

namespace Q28K2
scoredMarks money16 [0xb5,0x2105,0x34f0c,0x37fe5d,0x2b29cd9,0x19d95db9,0xc9362668,0x522dfdc73,0x1ce2e3b777,0x8e87c5fbe5,0x2727486f4c9,0x9b2dbf3c034,0x2302d28b3192,0x7413cc198239,0x163f3e2d7cb32,0x3f7a7318001ad,0xa968ab2de3de5,0x1a8c7d00d3f390,0x3ecb199813f1c7,0x8c969f30500195,0x12ae40301672f78,0x25d185b6fa18526,0x49175aa6d86c6fd,0x872b3dd8b280c53,0xefb0a6e8d704494,0x19856989ccfef717,0x29d8227356de6a0f,0x422340ea43bbf451,0x64ece53f54b14c50,0x94e778a510a1280f,0xd4b0bf092f36c614,0x1267d45d7c273e8cf,0x18bb8b4d885acb684,0x204a7f17afeb2a779,0x2901c99d9c2e02ef8,0x32b49227bf0b5ce1d,0x3d1c174c0836de942,0x47dadacfdd033a713,0x5282ca52ae1ea023d,0x5c9dbef683c7ea77b,0x65b7475a433b1fccc,0x6d6677ae93b0d7f16,0x73567e2a828d5c1ed,0x774cf41ff113cdccb,0x792d46fd8da07c246,0x78f90aae95739c7f0,0x76cd7844503328972,0x72deb4c72db91d19a,0x6d71b04cfa0629efd,0x66d579fb37fa7f985,0x5f5ccf9483bfa50f3,0x57588130dc2f20394,0x4f13087ecaba4169d,0x46cd7a22ec0eeedbc,0x3ebdc828c8ae8f62f,0x370e2ab6fe48e1026,0x2fdd715a582729b96,0x293ff974a453f46f4,0x23410a4ef6a997f52,0x1de4612fba4f13205,0x1927c43fed9afb998,0x15047f798de97c613,0x1170b9bed1d5c8053,0xe6098e3fca435bd6,0xbc731cf0efe0c072,0x997461f6f5c7711f,0x7c3d37f1250fd485,0x6407a3b139bd2cef,0x501c166486a02a65,0x3fd3ed9fefd74a08,0x329a919056aa880d,0x27ed88a034ebc349,0x1f5bcc9e0cd27dc4,0x1884a116a590c2b4,0x13161e2af041b91a,0xecb97741c58f914,0xb6bfc1666ce2021,0x8c84446b2b5e284,0x6b9f95b922eea3d]
scoredMarks money32 [0x10,0x361,0x56b7,0x5ba5c,0x46a637,0x2a5ae2c,0x14a6a2ff,0x8763e15b,0x2fcb3ce55,0xed0f0d7f8,0x4184ce6921,0x10578e970a3,0x3b722451147,0xc6bdfe9ccab,0x266f42800676,0x6eb99ed29033,0x12a84edd36451,0x2f4902a92d107,0x7118e1b888c8c,0x1002dcb67f2516,0x2273f3b71bc4f0,0x469f8f960414b6,0x8a40f72e28cd5c,0x1030f5ae3c8807d,0x1d19aafbf2446fc,0x3242c5f55c53fdf,0x53912c61fed8de3,0x85f8b9387b36f88,0xcf66a2dbc1f6097,0x1367afa24b738637,0x1c209e052ba5b289,0x2786608ea2e23311,0x35e819e662fc0075,0x476fe7a53c38f948,0x5c14ffbbbd54ad6e,0x73914dac224fe0b9,0x8d5cc3fa8b1f32dd,0xa8afec2ba2bab127,0xc48e34a84246c1b1,0xdfd7410923e71135,0xf95d56309e9a4cf0,0x10ffe1e64dea83b58,0x122ba9f982bfc52df,0x130cb68a528e6b298,0x139aea3da81b9f7ad,0x13d2ebe1150e186e6,0x13b61732437514eec,0x134a01b592e28e95f,0x1297adcfcabbbe1df,0x11aa8d143cf26cbcd,0x108f738606d0495e8,0xf53995c05b9313ff,0xe03c15999e2bd73f,0xcab90ebcef500873,0xb551ea8a9bc1d42c,0xa08b4c689da481fa,0x8ccc045aa7771d0c,0x7a5e2ec5e574db2d,0x6971d9034cf5ba37,0x5a208ebeafd77361,0x4c714e04ae20163f,0x405c7f3383d45bd4,0x35cfaccc0d0df2d1,0x2cb0d1c825ae26ed,0x24e12a144d34872e,0x1e3f7ffc5d9f84a9,0x18a9fb85133d8fd1,0x13ff7ee142229178,0x10209e82c900703a,0xcf04497806d8d5a,0xa540fbaf100cb79,0x8347bbd86bf8698,0x67ce1ec1bf2fae9,0x51b5c7b2265b001,0x40096cdc79d3a5f,0x31f92683d165914,0x26d6691a9531c15,0x1e0ff128bf942e3,0x172dd233b21c1fa]
scoredMarks money64 [0,0x74,0xc19,0xcf5e,0xa1f27,0x6267ea,0x30a4bbd,0x1435a9c1,0x73bbcd58,0x245f9eb78,0xa30e00056,0x29393bffde,0x97fb34f241,0x202edddfdf0,0x64e900829d3,0x12691570e928,0x324aa97ca930,0x81238138ab26,0x138f05866da96,0x2ce290bcc15ea,0x61da5554fcf1f,0xcb3875208b2ee,0x19310ec0e30b1f,0x2fd39fcb44e613,0x5718338d295c4e,0x986bbdcec2b059,0x100cbeeb0a63655,0x1a12eb1f49c275e,0x28e7dd3ed3dc4e8,0x3e0f3c2ebc9eb31,0x5b2b2400ac92e6f,0x81d8583bb355ee3,0xb37ebecfe3882d6,0xf11a5e2d1c3cfd0,0x13b03a095d1fe1d7,0x190bf4f845f02011,0x1f0df05886641c62,0x258f96fc3dde437e,0x2c5beb6cab6cadef,0x3332942d457ba2a9,0x39cc6902c5bf8099,0x3fe0fd50cca02d4c,0x452c79ee3dd38127,0x49750cce1696da64,0x4c8f4827550a9a8b,0x4e60f85ff94ae415,0x4ee235d149daedd2,0x4e1cb90f5c3c3400,0x4c29b1d4be3d0c95,0x492e8940d70d6b67,0x45590b6cb6135667,0x40db72cde652c037,0x3be8bd87366ba5ba,0x36b197e9a2080153,0x316206c513f769d0,0x2c1fdd943018a107,0x2709f40b8e28c26f,0x2237fe12d471f9cf,0x1dbae0c12292f45c,0x199d5d602c9656b0,0x15e4eecc081cbe05,0x1292bbb34a3ddd8c,0xfa4877cd406f2fa,0xd1592a374589768,0xadf6165f027bede,0x8fa6469191d64e9,0x75e82579c398c71,0x60383d4c4f55b32,0x4e1647b35e5d390,0x3f08c5c5624939f,0x329f5bc57f1667d,0x28742bfd83875bd,0x202c686696000a5,0x19784d3f2e8a017,0x1412aff763f754c,0xfc046b0ec15a0b,0xc4ec573d942bd0,0x993e792c541e18,0x76c75d086d9d77]
end Q28K2

noncomputable def readBoth (U q : ℕ) : ℕ × ℕ :=
  if q = 5 then
    if U = 16 then (Q5K1.money16,Q5K2.money16) else
    if U = 32 then (Q5K1.money32,Q5K2.money32) else
    (Q5K1.money64,Q5K2.money64)
  else
  if q = 6 then
    if U = 16 then (Q6K1.money16,Q6K2.money16) else
    if U = 32 then (Q6K1.money32,Q6K2.money32) else
    (Q6K1.money64,Q6K2.money64)
  else
  if q = 7 then
    if U = 16 then (Q7K1.money16,Q7K2.money16) else
    if U = 32 then (Q7K1.money32,Q7K2.money32) else
    (Q7K1.money64,Q7K2.money64)
  else
  if q = 8 then
    if U = 16 then (Q8K1.money16,Q8K2.money16) else
    if U = 32 then (Q8K1.money32,Q8K2.money32) else
    (Q8K1.money64,Q8K2.money64)
  else
  if q = 9 then
    if U = 16 then (Q9K1.money16,Q9K2.money16) else
    if U = 32 then (Q9K1.money32,Q9K2.money32) else
    (Q9K1.money64,Q9K2.money64)
  else
  if q = 10 then
    if U = 16 then (Q10K1.money16,Q10K2.money16) else
    if U = 32 then (Q10K1.money32,Q10K2.money32) else
    (Q10K1.money64,Q10K2.money64)
  else
  if q = 11 then
    if U = 16 then (Q11K1.money16,Q11K2.money16) else
    if U = 32 then (Q11K1.money32,Q11K2.money32) else
    (Q11K1.money64,Q11K2.money64)
  else
  if q = 12 then
    if U = 16 then (Q12K1.money16,Q12K2.money16) else
    if U = 32 then (Q12K1.money32,Q12K2.money32) else
    (Q12K1.money64,Q12K2.money64)
  else
  if q = 13 then
    if U = 16 then (Q13K1.money16,Q13K2.money16) else
    if U = 32 then (Q13K1.money32,Q13K2.money32) else
    (Q13K1.money64,Q13K2.money64)
  else
  if q = 14 then
    if U = 16 then (Q14K1.money16,Q14K2.money16) else
    if U = 32 then (Q14K1.money32,Q14K2.money32) else
    (Q14K1.money64,Q14K2.money64)
  else
  if q = 15 then
    if U = 16 then (Q15K1.money16,Q15K2.money16) else
    if U = 32 then (Q15K1.money32,Q15K2.money32) else
    (Q15K1.money64,Q15K2.money64)
  else
  if q = 16 then
    if U = 16 then (Q16K1.money16,Q16K2.money16) else
    if U = 32 then (Q16K1.money32,Q16K2.money32) else
    (Q16K1.money64,Q16K2.money64)
  else
  if q = 17 then
    if U = 16 then (Q17K1.money16,Q17K2.money16) else
    if U = 32 then (Q17K1.money32,Q17K2.money32) else
    (Q17K1.money64,Q17K2.money64)
  else
  if q = 18 then
    if U = 16 then (Q18K1.money16,Q18K2.money16) else
    if U = 32 then (Q18K1.money32,Q18K2.money32) else
    (Q18K1.money64,Q18K2.money64)
  else
  if q = 19 then
    if U = 16 then (Q19K1.money16,Q19K2.money16) else
    if U = 32 then (Q19K1.money32,Q19K2.money32) else
    (Q19K1.money64,Q19K2.money64)
  else
  if q = 20 then
    if U = 16 then (Q20K1.money16,Q20K2.money16) else
    if U = 32 then (Q20K1.money32,Q20K2.money32) else
    (Q20K1.money64,Q20K2.money64)
  else
  if q = 21 then
    if U = 16 then (Q21K1.money16,Q21K2.money16) else
    if U = 32 then (Q21K1.money32,Q21K2.money32) else
    (Q21K1.money64,Q21K2.money64)
  else
  if q = 22 then
    if U = 16 then (Q22K1.money16,Q22K2.money16) else
    if U = 32 then (Q22K1.money32,Q22K2.money32) else
    (Q22K1.money64,Q22K2.money64)
  else
  if q = 23 then
    if U = 16 then (Q23K1.money16,Q23K2.money16) else
    if U = 32 then (Q23K1.money32,Q23K2.money32) else
    (Q23K1.money64,Q23K2.money64)
  else
  if q = 24 then
    if U = 16 then (Q24K1.money16,Q24K2.money16) else
    if U = 32 then (Q24K1.money32,Q24K2.money32) else
    (Q24K1.money64,Q24K2.money64)
  else
  if q = 25 then
    if U = 16 then (Q25K1.money16,Q25K2.money16) else
    if U = 32 then (Q25K1.money32,Q25K2.money32) else
    (Q25K1.money64,Q25K2.money64)
  else
  if q = 26 then
    if U = 16 then (Q26K1.money16,Q26K2.money16) else
    if U = 32 then (Q26K1.money32,Q26K2.money32) else
    (Q26K1.money64,Q26K2.money64)
  else
  if q = 27 then
    if U = 16 then (Q27K1.money16,Q27K2.money16) else
    if U = 32 then (Q27K1.money32,Q27K2.money32) else
    (Q27K1.money64,Q27K2.money64)
  else
  if q = 28 then
    if U = 16 then (Q28K1.money16,Q28K2.money16) else
    if U = 32 then (Q28K1.money32,Q28K2.money32) else
    (Q28K1.money64,Q28K2.money64)
  else
  (0,0)

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- 2026-12-18, Kasimir. Group the one-sided pair savings on a finite
-- score. The score need not include all points in the measured bins.
namespace ShrincsGolfCandidate.CodeW.PathClip
open Finset
set_option maxHeartbeats 1300000
variable {ι κ : Type} {t : ℚ}

def saving (t joint left right : ℚ) := max (joint - t * min left right) 0

def paid (t : ℚ) (s : Finset ι) (p f g : ι → ℚ) :=
  ∑ i ∈ s, p i * cap t (min t (f i)) (min t (g i))

def moment (s : Finset ι) (p f : ι → ℚ) := ∑ i ∈ s, p i * f i

theorem credit_cell (ht : 0 ≤ t) (s : Finset ι) (p f g : ι → ℚ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    {j x y : ℚ} (hj : j ≤ moment s p (fun i => f i * g i))
    (hx : moment s p f ≤ x) (hy : moment s p g ≤ y) :
    paid t s p f g + saving t j x y ≤ moment s p (fun i => f i * g i) := by
  have b := cell_bound ht s p f g hp hf hg
  have raw : paid t s p f g ≤ moment s p (fun i => f i * g i) :=
    b.trans ((min_le_left _ _).trans (min_le_left _ _))
  have side : paid t s p f g ≤ t * min x y := by
    rw [mul_min_of_nonneg x y ht]
    exact b.trans ((min_le_right _ _).trans (min_le_min
      (mul_le_mul_of_nonneg_left hx ht) (mul_le_mul_of_nonneg_left hy ht)))
  unfold saving
  rw [add_comm, ← le_sub_iff_add_le]
  exact max_le (by linarith only [side,hj]) (sub_nonneg.mpr raw)

variable [Fintype κ] [DecidableEq κ]

theorem regroup (s : Finset ι) (tag : ι → κ) (p f : ι → ℚ) :
    (∑ k, moment (s.filter fun i => tag i = k) p f) = moment s p f := by
  simp only [moment,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp

theorem credit_bins (ht : 0 ≤ t) (s : Finset ι) (tag : ι → κ) (p f g : ι → ℚ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    {j x y : κ → ℚ}
    (hj : ∀ k, j k ≤ moment (s.filter fun i => tag i = k) p (fun i => f i * g i))
    (hx : ∀ k, moment (s.filter fun i => tag i = k) p f ≤ x k)
    (hy : ∀ k, moment (s.filter fun i => tag i = k) p g ≤ y k) :
    paid t s p f g ≤ moment s p (fun i => f i * g i) - ∑ k, saving t (j k) (x k) (y k) := by
  have h := sum_le_sum (s := univ) (fun k _ =>
    credit_cell ht (s.filter fun i => tag i = k) p f g
      (fun i hi => hp i (mem_filter.mp hi).1)
      (fun i hi => hf i (mem_filter.mp hi).1)
      (fun i hi => hg i (mem_filter.mp hi).1) (hj k) (hx k) (hy k))
  rw [sum_add_distrib,regroup s tag p (fun i => f i * g i)] at h
  rw [le_sub_iff_add_le]
  change moment s p (fun i => cap t (min t (f i)) (min t (g i))) + _ ≤ _
  rw [← regroup s tag p (fun i => cap t (min t (f i)) (min t (g i)))]
  exact h

theorem common_credit (ht : 0 ≤ t) (s : Finset ι) (tag : ι → κ) (p z : ι → ℚ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hz : ∀ i ∈ s, 0 ≤ z i)
    {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) {m v : κ → ℚ}
    (hm : ∀ k, moment (s.filter fun i => tag i = k) p z ≤ m k)
    (hv : ∀ k, v k ≤ moment (s.filter fun i => tag i = k) p (fun i => z i ^ 2)) :
    paid t s p (fun i => a*z i) (fun i => b*z i) ≤
      a*b * moment s p (fun i => z i ^ 2) -
        ∑ k, saving t (a*b*v k) (a*m k) (b*m k) := by
  have scale (u : Finset ι) (c : ℚ) :
      moment u p (fun i => c*z i) = c * moment u p z := by
    unfold moment
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have joint (u : Finset ι) :
      moment u p (fun i => a*z i*(b*z i)) = a*b * moment u p (fun i => z i ^ 2) := by
    unfold moment
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [← joint s]
  apply credit_bins ht s tag p _ _ hp (fun i h => mul_nonneg ha (hz i h))
    (fun i h => mul_nonneg hb (hz i h))
  · intro k
    rw [joint]
    exact mul_le_mul_of_nonneg_left (hv k) (mul_nonneg ha hb)
  · intro k
    rw [scale]
    exact mul_le_mul_of_nonneg_left (hm k) ha
  · intro k
    rw [scale]
    exact mul_le_mul_of_nonneg_left (hm k) hb

end ShrincsGolfCandidate.CodeW.PathClip

-- 2026-12-18, Kasimir. Group two diagonal multipliers by the sum of
-- their scores, retaining the one-sided estimate within each class.
namespace ShrincsGolfCandidate.CodeW.PathClip
open Finset
set_option maxHeartbeats 1300000
variable {ι κ : Type} {t : ℚ}

theorem shift_price (a w : ℕ → ℚ) (h : ∀ i j, a i * a j ≤ w ((i + j) / 2))
    (p i j : ℕ) : a (p + i) * a (p + j) ≤ w (p + (i + j) / 2) := by
  rw [show p + (i + j) / 2 = ((p+i)+(p+j))/2 by omega]
  exact h _ _

theorem damp_joint {x y a b w : ℚ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a*b ≤ w) :
    damp t a b x y ≤ w*(x*y) := by
  unfold damp cap
  refine (min_le_left _ _).trans ?_
  refine (mul_le_mul (min_le_right t (a*x)) (min_le_right t (b*y))
    (le_min ht (mul_nonneg hb hy)) (mul_nonneg ha hx)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right h (mul_nonneg hx hy)

def debit (t : ℚ) (s : Finset ι) (p f g a b : ι → ℚ) :=
  moment s p (fun i => damp t (a i) (b i) (f i) (g i))

theorem debit_cell (ht : 0 ≤ t) (s : Finset ι) (p f g a b : ι → ℚ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1)
    {w j x y : ℚ} (hw : w ≤ 1) (ab : ∀ i ∈ s, a i * b i ≤ w)
    (hj : j ≤ moment s p (fun i => f i * g i))
    (hx : moment s p f ≤ x) (hy : moment s p g ≤ y) :
    debit t s p f g a b + max (saving t j x y) ((1-w)*j) ≤
      moment s p (fun i => f i * g i) := by
  rw [add_comm,← le_sub_iff_add_le]
  refine max_le ?_ ?_
  · rw [le_sub_iff_add_le,add_comm]
    refine (add_le_add ?_ le_rfl).trans (credit_cell ht s p f g hp hf hg hj hx hy)
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (damp_mono ht (hf i hi) (hg i hi) (hb i hi).1 (ha i hi).2 (hb i hi).2) (hp i hi)
  have e : debit t s p f g a b ≤ w * moment s p (fun i => f i * g i) := by
    unfold debit moment
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm w]
    exact mul_le_mul_of_nonneg_left (damp_joint ht (hf i hi) (hg i hi)
      (ha i hi).1 (hb i hi).1 (ab i hi)) (hp i hi)
  linarith only [e,mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hw)]

theorem debit_bins [Fintype κ] [DecidableEq κ] (ht : 0 ≤ t) (s : Finset ι)
    (tag : ι → κ) (p f g a b : ι → ℚ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1)
    {w j x y : κ → ℚ} (hw : ∀ k, w k ≤ 1) (ab : ∀ i ∈ s, a i * b i ≤ w (tag i))
    (hj : ∀ k, j k ≤ moment (s.filter fun i => tag i = k) p (fun i => f i * g i))
    (hx : ∀ k, moment (s.filter fun i => tag i = k) p f ≤ x k)
    (hy : ∀ k, moment (s.filter fun i => tag i = k) p g ≤ y k) :
    debit t s p f g a b + ∑ k, max (saving t (j k) (x k) (y k)) ((1-w k)*j k) ≤
      moment s p (fun i => f i * g i) := by
  have h := sum_le_sum (s := univ) (fun k _ =>
    debit_cell ht (s.filter fun i => tag i = k) p f g a b
      (fun i hi => hp i (mem_filter.mp hi).1)
      (fun i hi => hf i (mem_filter.mp hi).1)
      (fun i hi => hg i (mem_filter.mp hi).1)
      (fun i hi => ha i (mem_filter.mp hi).1)
      (fun i hi => hb i (mem_filter.mp hi).1)
      (hw k) (fun i hi => by
        obtain ⟨hm,rfl⟩ := mem_filter.mp hi
        exact ab i hm) (hj k) (hx k) (hy k))
  unfold debit at h
  rw [sum_add_distrib,regroup s tag,regroup s tag] at h
  exact h

end ShrincsGolfCandidate.CodeW.PathClip













-- 2026-12-18, Kasimir. Conditional rank products for the paired
-- opening prices. Leaves and all hidden labels stay fixed here.
-- The permutation argument also works for arbitrary functions of
-- the two marginal scores.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

abbrev OpenRanks (q : ℕ) := Fin q → Fin 512

def source (k : Live.State q) (x y : OpenRanks q) : OpenRanks q :=
  fun i => if k i = 0 then x i else y i

theorem source_swap (k : Live.State q) (x y : OpenRanks q) :
    source k (source k x y) (source k y x) = x := by
  funext i
  simp only [source]
  split <;> rfl

def switchRank (k : Live.State q) : Equiv.Perm (OpenRanks q × OpenRanks q) where
  toFun p := (source k p.1 p.2,source k p.2 p.1)
  invFun p := (source k p.1 p.2,source k p.2 p.1)
  left_inv _ := Prod.ext (source_swap _ _ _) (source_swap _ _ _)
  right_inv _ := Prod.ext (source_swap _ _ _) (source_swap _ _ _)

def localRank (k : Live.State q) (f : OpenRanks q → ℚ) : Prop :=
  ∀ x y, (∀ i, k i = 0 → x i = y i) → f x = f y

theorem local_product {k l : Live.State q} {f g : OpenRanks q → ℚ}
    (d : ∀ i, l i = 0 → k i ≠ 0) (hf : localRank k f) (hg : localRank l g)
    (u v : ℚ → ℚ) :
    joinPrice (fun x => u (f x)) (fun x => v (g x)) =
    umean (OpenRanks q) (fun x => u (f x)) * umean (OpenRanks q) (fun x => v (g x)) := by
  unfold joinPrice
  rw [← umean_prod_fst (B := OpenRanks q) (fun x => u (f x) * v (g x)),
    ← umean_equiv (switchRank k),← umean_prod_mul]
  refine umean_congr fun p => ?_
  change u (f (source k p.1 p.2)) * v (g (source k p.1 p.2)) = _
  rw [hf (source k p.1 p.2) p.1 (fun i hi => by rw [source,if_pos hi]),
      hg (source k p.1 p.2) p.2 (fun i hi => by rw [source,if_neg (d i hi)])]

theorem different_live (v : Visitors U q) {p z : Pth U} {r : ℕ} (h : own p r ≠ own z r) :
    ∀ i, Live.state v z r i = 0 → Live.state v p r i ≠ 0 := by
  intro i hi hj
  unfold Live.state clsN at hi hj
  split_ifs at hi hj <;> first | contradiction | omega

theorem ax_local (v : Visitors U q) (p : Pth U) :
    localRank (Live.state v p 0) (ax v p) := by
  intro x y he
  refine mass_congr fun t => ?_
  unfold testA
  rw [accepts_eq _ _ _ (by decide),accepts_eq _ _ _ (by decide)]
  refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun _ =>
    or_congr (exists_congr fun i => and_congr_right fun hi => ?_) Iff.rfl)
  simp only [draw0,he i hi]

theorem bx_local (v : Visitors U q) (p : Pth U) :
    localRank (Live.state v p 1) (bx v p) := by
  intro x y he
  refine mass_congr fun t => ?_
  unfold testB
  rw [accepts_eq _ _ _ (by decide),accepts_eq _ _ _ (by decide)]
  refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun _ =>
    or_congr (exists_congr fun i => and_congr_right fun hi => ?_) Iff.rfl)
  simp only [draw1,he i hi]

theorem split_a (v : Visitors U q) {p z : Pth U} (h : own p 0 ≠ own z 0)
    (u w : ℚ → ℚ) :
    joinPrice (fun x => u (ax v p x)) (fun x => w (ax v z x)) =
    umean (OpenRanks q) (fun x => u (ax v p x)) * umean (OpenRanks q) (fun x => w (ax v z x)) :=
  local_product (different_live v h) (ax_local v p) (ax_local v z) u w

theorem split_b (v : Visitors U q) {p z : Pth U} (h : own p 1 ≠ own z 1)
    (u w : ℚ → ℚ) :
    joinPrice (fun x => u (bx v p x)) (fun x => w (bx v z x)) =
    umean (OpenRanks q) (fun x => u (bx v p x)) * umean (OpenRanks q) (fun x => w (bx v z x)) :=
  local_product (different_live v h) (bx_local v p) (bx_local v z) u w

end
end ShrincsGolfCandidate.CodeW.Paired.Line













-- 2026-12-18, Kasimir. Bring the marginal rounding contribution
-- back to the same 79 scored bins. The fallback bin costs zero here.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset PathClip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ} [NeZero U]

def increment (p d e : ℕ) (v : Fin 79 → ℕ) : Fin 80 → ℚ :=
  Fin.cases 0 (fun i => paidDiff p d e (v i))

def nominal (p d : ℕ) (m v : Fin 79 → ℕ) : Fin 80 → ℚ :=
  Fin.cases 1 (fun i => paidRate p d (m i) (v i))

theorem increment_ok (p d e c : ℕ) (hd : 0 < d) (m v : Fin 79 → ℕ) (x : World U q) :
    let a := nominal p d m v (index x)
    let b := increment p d e v (index x)
    let A := 1-fraction p d c (fun i => m i + e) v x
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ A ∧ A ≤ a+b := by
  dsimp only
  generalize h : index x = j
  cases j using Fin.cases with
  | zero =>
    rw [drop_fraction h]
    simp [nominal,increment]
  | succ i =>
    rw [keep_fraction h]
    simp only [nominal,increment,Fin.cases_succ]
    have hn (a b : ℕ) : 0 ≤ paidRate p d a b :=
      (paidRange (by positivity) (by positivity) (by positivity) (by positivity)).1
    refine ⟨hn _ _,paidDiff_nn _ _ _ _,?_,chosen_shift _ _ _ _ _ hd⟩
    rw [chosen_paid _ _ _ _ hd]
    exact hn _ _

def surcharge (p d e : ℕ) (v : Fin 79 → ℕ) (H : Fin q → Selection) (i : Pth U) :=
  increment p d e v (index (position H i)) * View.Route.pathCov U (Set.range H) i

theorem surcharge_bound (hu : Pair54.Lane.Route U) (p d e : ℕ) (v : Fin 79 → ℕ)
    (u : Fin 79 → ℚ) (h : ∀ i, row U q 1 i ≤ u i) :
    umean (Fin q → Selection) (fun H => umean (Pth U) (surcharge p d e v H)) ≤
      ∑ i, paidDiff p d e (v i) * u i := by
  let bill := fun w : World U q => increment p d e v (index w) * score 1 w
  have E : umean (World U q) bill = umean (Fin q → Selection)
      (fun H => umean (Pth U) (surcharge p d e v H)) := by
    rw [← umean_equiv (lay U q),umean_prod]
    refine umean_congr fun H => ?_
    rw [← umean_equiv (takePath U)]
    refine umean_congr fun i => ?_
    change increment p d e v (index (position H i)) * score 1 (position H i) = _
    rw [← scored_position hu 1,pow_one]
    rfl
  rw [← E]
  unfold bill
  rw [weighted,Fin.sum_univ_succ]
  simp only [increment,Fin.cases_zero,Fin.cases_succ,zero_mul,zero_add]
  refine sum_le_sum fun i _ => ?_
  rw [index_eq U q (.inl rfl)]
  exact mul_le_mul_of_nonneg_left (h i) (paidDiff_nn _ _ _ _)

theorem shifted_price (p d e c : ℕ) (hd : 0 < d) (m v : Fin 79 → ℕ)
    (H : Fin q → Selection) (i j : Pth U) {t : ℚ} (ht : 0 ≤ t) :
    let a := scaledRate (U:=U) (fraction p d c (fun k => m k + e) v) H
    let b := fun k : Pth U => nominal p d m v (index (position H k))
    let x := fun k => View.Route.pathCov U (Set.range H) k
    damp t (a i) (a j) (x i) (x j) ≤ b i * b j * (x i * x j) +
      t * (surcharge p d e v H i + surcharge p d e v H j) := by
  have nn (k : Pth U) : 0 ≤ View.Route.pathCov U (Set.range H) k := by
    unfold View.Route.pathCov
    exact umean_nonneg fun _ => by split <;> norm_num
  have L := increment_ok p d e c hd m v (position H i)
  have R := increment_ok p d e c hd m v (position H j)
  exact linearShift ht (nn i) (nn j) L.2.1 R.2.1 L.1 R.1 R.2.2.1 L.2.2.2 R.2.2.2

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Count equal opening faces at a different
-- root of the same parity. Each marginal error occurs exactly twice
-- per partner, once in each position of the ordered pair.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local instance 10] Classical.propDecidable

variable {U : ℕ}

def rootPair (x y : Fin U) : ℕ :=
  if x.val % 2 = y.val % 2 ∧ x ≠ y then 1 else 0

def matchFaces (i j : Pth U) : ℚ :=
  if (takePath U j).2 = (takePath U i).2 then
    (rootPair (takePath U i).1 (takePath U j).1 : ℚ) else 0

theorem match_swap (i j : Pth U) : matchFaces i j = matchFaces j i := by
  have s (x y : Fin U) : rootPair x y = rootPair y x := by
    unfold rootPair
    by_cases h : x.val % 2 = y.val % 2 ∧ x ≠ y
    · have h2 : y.val % 2 = x.val % 2 ∧ y ≠ x := ⟨h.1.symm,Ne.symm h.2⟩
      rw [if_pos h,if_pos h2]
    · have h2 : ¬(y.val % 2 = x.val % 2 ∧ y ≠ x) := fun g => h ⟨g.1.symm,Ne.symm g.2⟩
      rw [if_neg h,if_neg h2]
  unfold matchFaces
  by_cases h : (takePath U j).2 = (takePath U i).2
  · rw [if_pos h,if_pos h.symm,s]
  · rw [if_neg h,if_neg (Ne.symm h)]

theorem root_count (hu : Pair54.Lane.Route U) :
    ∀ x : Fin U, ∑ y : Fin U, rootPair x y = U/2-1 := by
  rcases hu with rfl | rfl | rfl <;> decide +kernel

theorem match_count (hu : Pair54.Lane.Route U) (i : Pth U) :
    ∑ j : Pth U, matchFaces i j = ((U/2-1 : ℕ) : ℚ) := by
  rw [← Equiv.sum_comp (takePath U).symm (matchFaces i),Fintype.sum_prod_type]
  simp only [matchFaces,Equiv.apply_symm_apply,sum_ite_eq',mem_univ,if_true]
  rw [← Nat.cast_sum,root_count hu]

theorem match_charge (hu : Pair54.Lane.Route U) (f : Pth U → ℚ) :
    umean (Pth U) (fun i => ∑ j : Pth U, matchFaces i j * (f i + f j)) =
      2 * ((U/2-1 : ℕ) : ℚ) * umean (Pth U) f := by
  let c : ℚ := (U/2-1 : ℕ)
  have E : ∑ i : Pth U, ∑ j : Pth U, matchFaces i j * f i =
      c * ∑ i : Pth U, f i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [← sum_mul,match_count hu]
  have F : ∑ i : Pth U, ∑ j : Pth U, matchFaces i j * f j =
      c * ∑ i : Pth U, f i := by
    rw [sum_comm]
    refine Eq.trans ?_ E
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [match_swap i j]
  unfold umean
  simp only [mul_add,sum_add_distrib,E,F]
  dsimp only [c]
  ring

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Apply the first-bin correction only to the
-- merged class. The degree is U/2-1 in each of the two coordinates.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset PathClip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ} [NeZero U]

def matchedBill (A : (Fin q → Selection) → Pth U → Pth U → ℚ) :=
  umean (Fin q → Selection) fun H => umean (Pth U) fun i =>
    ∑ j : Pth U, matchFaces i j * A H i j

theorem spread_fee (hu : Pair54.Lane.Route U)
    (A B : (Fin q → Selection) → Pth U → Pth U → ℚ)
    (f : (Fin q → Selection) → Pth U → ℚ) (t : ℚ)
    (h : ∀ H i j, A H i j ≤ B H i j + t*(f H i + f H j)) :
    matchedBill A ≤ matchedBill B + t*(2*((U/2-1 : ℕ) : ℚ)*
      umean (Fin q → Selection) (fun H => umean (Pth U) (f H))) := by
  unfold matchedBill
  rw [← umean_mul_left,← umean_mul_left,← umean_add]
  refine umean_mono fun H => ?_
  rw [← match_charge hu,← umean_mul_left,← umean_add]
  refine umean_mono fun i => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm t (matchFaces i j),← mul_add]
  exact mul_le_mul_of_nonneg_left (h H i j) (by unfold matchFaces; split <;> positivity)

def mergedProduct (p d : ℕ) (m v : Fin 79 → ℕ)
    (H : Fin q → Selection) (i j : Pth U) :=
  let b := fun k : Pth U => nominal p d m v (index (position H k))
  let x := fun k => View.Route.pathCov U (Set.range H) k
  b i * b j * (x i * x j)

def mergedDamp (t : ℚ) (p d e c : ℕ) (m v : Fin 79 → ℕ)
    (H : Fin q → Selection) (i j : Pth U) :=
  let a := scaledRate (U := U) (fraction p d c (fun k => m k + e) v) H
  let x := fun k => View.Route.pathCov U (Set.range H) k
  damp t (a i) (a j) (x i) (x j)

theorem merged_charge (hu : Pair54.Lane.Route U) (p d e c : ℕ) (hd : 0 < d)
    (m v : Fin 79 → ℕ) (u : Fin 79 → ℚ) (h : ∀ i, row U q 1 i ≤ u i)
    {t : ℚ} (ht : 0 ≤ t) :
    matchedBill (U:=U) (q:=q) (mergedDamp t p d e c m v) ≤
      matchedBill (U:=U) (q:=q) (mergedProduct p d m v) +
      t*(2*((U/2-1 : ℕ) : ℚ)*(∑ i, paidDiff p d e (v i)*u i)) := by
  refine (spread_fee (q:=q) hu (mergedDamp t p d e c m v) (mergedProduct p d m v) (surcharge p d e v) t
    (fun H i j => shifted_price p d e c hd m v H i j ht)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (surcharge_bound hu p d e v u h) (by positivity)) ht)

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Separate the distinct-root, equal-face
-- charge from the complementary pairs before raising the first
-- histogram entries by their certified rounding allowance.
namespace Pair54.Row.Live.Radix.PairedRows
open Flow Fold Stripe Finset ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Rules)
open ShrincsGolfCandidate.CodeW.Paired (Selection)
open ShrincsGolfCandidate.CodeW.Paired.Line
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q p d u y z : ℕ} [NeZero U]

def marginal (w : ℕ) (i : Fin 79) := get w i.val
def upperFirst (w : ℕ) (i : Fin 79) := ((get w i.val : ℚ)+Clip.err)/2^196
def adjustment (U p d u y : ℕ) (t : ℚ) :=
  t*(2*((U/2-1 : ℕ) : ℚ)*(∑ i : Fin 79, PathClip.paidDiff p d Clip.err (marginal y i) *
    upperFirst u i))

def otherBill (A : (Fin q → Selection) → Pth U → Pth U → ℚ) :=
  umean (Fin q → Selection) fun H => umean (Pth U) fun i =>
    ∑ j : Pth U, if j = i then 0 else (1-matchFaces i j) * A H i j

def mergedNominal (U q : ℕ) [NeZero U] (u y p d : ℕ) :=
  matchedBill (U:=U) (q:=q) (mergedProduct p d (marginal u) (marginal y))

def remaining (U q : ℕ) [NeZero U] (u y p d : ℕ) (t : ℚ) :=
  otherBill (U:=U) (q:=q) (mergedDamp t p d Clip.err (2^196) (marginal u) (marginal y))

theorem faces_split (t : ℚ) :
    umean (Fin q → Selection) (dampPairs t (ratio (U:=U) u y p d)) =
      matchedBill (U:=U) (q:=q) (mergedDamp t p d Clip.err (2^196) (marginal u) (marginal y)) +
      remaining U q u y p d t := by
  let A := mergedDamp (U:=U) (q:=q) t p d Clip.err (2^196) (marginal u) (marginal y)
  unfold remaining otherBill matchedBill dampPairs
  rw [← umean_add]
  refine umean_congr fun H => ?_
  rw [← umean_add]
  refine umean_congr fun i => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  change (if j = i then 0 else A H i j) = matchFaces i j * A H i j +
    (if j = i then 0 else (1-matchFaces i j)*A H i j)
  by_cases h : j = i
  · subst j
    simp [matchFaces,rootPair]
  · rw [if_neg h,if_neg h]
    ring

theorem match_upper (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    {g : High.Cache.Paired.Face.Laws} (valid : Rules 1 g) (hc : Checked g U q u y)
    (i : Fin 79) : Paired.Line.row U q 1 i ≤ upperFirst u i := by
  obtain ⟨v,_,hv,_,hx,_⟩ := hc.rows
  have h1 := Head.Strip.power1.route hu
  rw [upperFirst,le_div_iff₀ (by positivity),mul_comm,← hx,
    ← readout hu lq hq (.inl rfl) valid h1 hv i]
  exact (limits hu (ended hq valid) h1 (.inl rfl) lq hq i).2

theorem terms_from_faces (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    {g : High.Cache.Paired.Face.Laws} (valid : Rules 1 g) (hc : Checked g U q u y)
    {t : ℚ} (ht : 0 ≤ t) (hd : 0 < d)
    {a b : ℚ} (ha : mergedNominal U q u y p d ≤ a)
    (hb : remaining U q u y p d t ≤ b)
    (h : a + adjustment U p d u y t + b ≤ (z:ℚ)/2^320) :
    terms U q u y p d z t := by
  rw [terms,faces_split]
  refine le_trans (add_le_add ?_ hb) h
  exact (merged_charge hu p d Clip.err (2^196) hd (marginal u) (marginal y)
    (upperFirst u) (match_upper hu lq hq valid hc) ht).trans (add_le_add ha le_rfl)

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Project the fixed histograms onto the
-- shared visitor paths and rank tape. Both slots of every pair
-- use the original marks and the original shared order bits.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q n : ℕ} [NeZero U]

def tapeIndex (v : Visitors U q) (w : TapeP q) (p : Pth U) : Fin 80 :=
  project (label U (tag p.1.val) (Live.state v p 0) (record (make 0 (takePath U p).2 default)
    (fun i => make 0 (takePath U (v i)).2 (spread w i))))

theorem tape_index (h : n * U = 64) (a : Fin q → Fin n) (d : DrawP U q) (p : Pth U) :
    index (position (hist h a d) p) = tapeIndex d.1 d.2 p := by
  have E : beginAt p.1 (fun i => (hist h a d i).u) = Live.state d.1 p 0 :=
    funext fun i => congrArg (fun x => clsN 0 x p.1.val) (hist_owner h a d i 0 (by decide))
  change project (label U (tag p.1.val) (beginAt p.1 (fun i => (hist h a d i).u))
    (record (make 0 (takePath U p).2 default) (hist h a d))) = _
  rw [E]
  rfl

abbrev PairTariff (U : ℕ) := Pth U → Pth U → Fin 80 → Fin 80 → ℚ → ℚ → ℚ

def booked (K : PairTariff U) (H : Fin q → Selection) (i j : Pth U) :=
  K i j (index (position H i)) (index (position H j))
    (View.Route.pathCov U (Set.range H) i) (View.Route.pathCov U (Set.range H) j)

def conditionalFee (K : PairTariff U) (v : Visitors U q) (i j : Pth U) (w : TapeP q) :=
  K i j (tapeIndex v w i) (tapeIndex v w j) (Xp v i w) (Xp v j w)

def tapeBill (q : ℕ) (K : PairTariff U) :=
  umean (Visitors U q) fun v => umean (Pth U) fun i =>
    ∑ j : Pth U, umean (TapeP q) (conditionalFee K v i j)

theorem booked_eq (h : n * U = 64) (hu : Pair54.Lane.Route U)
    (K : PairTariff U) (a : Fin q → Fin n) (d : DrawP U q) (i j : Pth U) :
    booked K (hist h a d) i j = conditionalFee K d.1 i j d.2 := by
  rw [booked,tape_index,tape_index,path_p h hu,path_p h hu]
  rfl

theorem tape_bill (hu : Pair54.Lane.Route U) (q : ℕ) (K : PairTariff U) :
    umean (Fin q → Selection) (fun H => umean (Pth U) fun i =>
      ∑ j : Pth U, booked K H i j) = tapeBill q K := by
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  let G := fun d : DrawP U q => umean (Pth U) fun i =>
    ∑ j : Pth U, conditionalFee K d.1 i j d.2
  let F := fun H : Fin q → Selection => umean (Pth U) fun i =>
    ∑ j : Pth U, booked K H i j
  have E : umean (Fin q → Selection) F = umean (DrawP U q) G := by
    refine from_hist h F G fun a d => ?_
    refine umean_congr fun i => ?_
    exact sum_congr rfl fun j _ => booked_eq h hu K a d i j
  refine E.trans ?_
  rw [umean_prod,tapeBill]
  refine umean_congr fun v => ?_
  change umean (TapeP q) (fun w => umean (Pth U) fun i =>
    ∑ j : Pth U, conditionalFee K v i j w) = _
  rw [commute]
  exact umean_congr fun i => umean_sum univ (conditionalFee K v i)

def fullTariff (U p d : ℕ) (m v : Fin 79 → ℕ) : PairTariff U :=
  fun i j l r x y => matchFaces i j * (nominal p d m v l * nominal p d m v r * (x*y))

def paidBin (p d e c : ℕ) (m v : Fin 79 → ℕ) (l : Fin 80) :=
  1-chosen p d (adjust c (fun i => m i + e) l) (adjust 0 v l)

def restTariff (U p d e c : ℕ) (m v : Fin 79 → ℕ) (t : ℚ) : PairTariff U :=
  fun i j l r x y => if j = i then 0 else
    (1-matchFaces i j) * PathClip.damp t (paidBin p d e c m v l) (paidBin p d e c m v r) x y

theorem merged_tape (hu : Pair54.Lane.Route U) (q p d : ℕ) (m v : Fin 79 → ℕ) :
    matchedBill (U:=U) (q:=q) (mergedProduct p d m v) = tapeBill q (fullTariff U p d m v) :=
  tape_bill hu q (fullTariff U p d m v)

theorem remaining_tape (hu : Pair54.Lane.Route U) (q p d e c : ℕ)
    (m v : Fin 79 → ℕ) (t : ℚ) :
    Live.Radix.PairedRows.otherBill (U:=U) (q:=q) (mergedDamp t p d e c m v) =
      tapeBill q (restTariff U p d e c m v t) :=
  tape_bill hu q (restTariff U p d e c m v t)

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. The first and second rank arrays determine
-- the two opening marks. Their values do not change the remaining
-- states or the marks from the paired middle and last rounds.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

abbrev LastTape (q : ℕ) := (Fin 6 → Fin q → Target) × (Fin q → Stop)

def lowInput (v : Visitors U q) (p : Pth U) (x : Fin q → Fin 512) : Live.Sample q 0 :=
  draw0 ((takePath U p).2.1,fun i => ((takePath U (v i)).2.1,x i))

def highInput (v : Visitors U q) (p : Pth U) (x : Fin q → Fin 512) : Live.Sample q 1 :=
  draw1 ((takePath U p).2.2.1,fun i => ((takePath U (v i)).2.2.1,x i))

def tailInput (v : Visitors U q) (p : Pth U) (w : LastTape q) (j : Fin 6) : Seen (Fin q) :=
  let l := fun a => (takePath U a).2.2.2 j
  (l p,fun i => ((w.1 j i).1,((l (v i)).1,(w.1 j i).2.1),((l (v i)).2,(w.1 j i).2.2)))

def tailLabel (v : Visitors U q) (p : Pth U) (w : LastTape q) :=
  guardLabel U false w.2 (suffix q (Live.state v p 2) (tailInput v p w))

def markA (v : Visitors U q) (p : Pth U) := Live.fine 0 (Live.population (Live.state v p 0))
def markB (v : Visitors U q) (p : Pth U) := Live.fine 1 (Live.population (Live.state v p 1))

theorem low_step (hu : Pair54.Lane.Route U) (v : Visitors U q) (p : Pth U)
    (x : Fin q → Fin 512) :
    Live.nextState 0 (Live.state v p 0) (lowInput v p x) = Live.state v p 1 :=
  (Live.advance hu (r:=0) (by decide) v p).symm

theorem high_step (hu : Pair54.Lane.Route U) (v : Visitors U q) (p : Pth U)
    (x : Fin q → Fin 512) :
    Live.nextState 1 (Live.state v p 1) (highInput v p x) = Live.state v p 2 :=
  (Live.advance hu (r:=1) (by decide) v p).symm

theorem low_mass (v : Visitors U q) (p : Pth U) (x : Fin q → Fin 512) :
    Live.portion U (lane p) 0 (Live.state v p 0) (lowInput v p x) = ax v p x :=
  (single_mass (A:=Fin 512) (Live.accepts U (lane p) 0 (Live.state v p 0)
    (lowInput v p x))).symm

theorem high_mass (v : Visitors U q) (p : Pth U) (x : Fin q → Fin 512) :
    Live.portion U (lane p) 1 (Live.state v p 1) (highInput v p x) = bx v p x :=
  (single_mass (A:=Fin 512) (Live.accepts U (lane p) 1 (Live.state v p 1)
    (highInput v p x))).symm

theorem guard_same (U : ℕ) (s : Bool) (x : Fin q → Stop) (a : Option (ℕ × State (Fin q))) :
    guardLabel U s x a = guardLabel U false x a := rfl

theorem tape_parts (hu : Pair54.Lane.Route U) (v : Visitors U q) (p : Pth U)
    (w : TapeP q) : tapeIndex v w p =
      project ((tailLabel v p w.2.2).map fun j =>
        markA v p (ax v p w.1) + (markB v p (bx v p w.2.1) + j)) := by
  let k := Live.state v p 0
  let t := Live.nextState 0 k (lowInput v p w.1)
  let r := Live.nextState 1 t (highInput v p w.2.1)
  change project ((guardLabel U (lane p) w.2.2.2 (suffix q r (tailInput v p w.2.2))).map
    fun j => Live.fine 0 (Live.population k) (Live.portion U (lane p) 0 k (lowInput v p w.1)) +
      (Live.fine 1 (Live.population t) (Live.portion U (lane p) 1 t (highInput v p w.2.1)) + j)) = _
  dsimp only [r,t,k]
  rw [low_step hu,high_step hu,guard_same,low_mass,high_mass] <;> rfl

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Matching faces have identical states
-- and visitor ranks after both openings on each fixed tape.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ} {p z : Pth U}

def sameFaces (p z : Pth U) :=
  p.1.val % 2 = z.1.val % 2 ∧ (takePath U p).2 = (takePath U z).2

theorem same_of_match (h : matchFaces p z ≠ 0) : sameFaces p z ∧ p.1 ≠ z.1 := by
  unfold matchFaces at h
  split at h
  next e =>
    unfold rootPair at h
    split at h
    next t => exact ⟨⟨t.1,e.symm⟩,t.2⟩
    next => simp at h
  next => contradiction

theorem same_leaves (h : sameFaces p z) : p.2 = z.2 := by
  have E := congrArg (fun f : Faces => ((takePath U).symm ((takePath U p).1,f)).2) h.2
  have A := congrArg Prod.snd ((takePath U).symm_apply_apply p)
  have B := congrArg Prod.snd ((takePath U).symm_apply_apply z)
  exact A.symm.trans (E.trans B)

theorem same_owner (h : sameFaces p z) (r : ℕ) (hr : 2 ≤ r) : own p r = own z r := by
  have L (i : ℕ) : lf p i = lf z i := by unfold lf; rw [same_leaves h]
  induction r with
  | zero => omega
  | succ r ih =>
    simp only [own,L]
    by_cases hr' : 2 ≤ r
    · rw [ih hr']
    have er : r = 1 := by omega
    subst r
    simp only [own,L]
    change (((p.1.val*16+lf z 0)%512)*16+lf z 1)%512 =
      (((z.1.val*16+lf z 0)%512)*16+lf z 1)%512
    have d := h.1
    omega

theorem same_state (h : sameFaces p z) (v : Visitors U q) (r : ℕ) (hr : 2 ≤ r) :
    Live.state v p r = Live.state v z r := by
  unfold Live.state
  rw [same_owner h r hr]

theorem same_input (h : sameFaces p z) (v : Visitors U q) (w : LastTape q) :
    tailInput v p w = tailInput v z w := by
  funext j
  simp only [tailInput,h.2]

theorem same_label (h : sameFaces p z) (v : Visitors U q) (w : LastTape q) :
    tailLabel v p w = tailLabel v z w := by
  rw [tailLabel,tailLabel,same_state h v 2 le_rfl,same_input h]

def tailValue (v : Visitors U q) (p : Pth U) (w : LastTape q) :=
  (∏ j, mx v p j (w.1 j)) * zx v p w.2

theorem same_value (h : sameFaces p z) (v : Visitors U q) (w : LastTape q) :
    tailValue v p w = tailValue v z w := by
  have M (j : Fin 6) : mx v p j (w.1 j) = mx v z j (w.1 j) := by
    refine mass_congr fun t => ?_
    change paired middle (start j) (Live.state v p (start j)) (joinRank (tailInput v p w j) t)
      ↔ paired middle (start j) (Live.state v z (start j)) (joinRank (tailInput v z w j) t)
    rw [same_state h v (start j) (by unfold start; omega),same_input h]
  have Z : zx v p w.2 = zx v z w.2 := by
    unfold zx testZ
    rw [same_state h v 14 (by decide)] <;> rfl
  exact congrArg₂ (· * ·) (prod_congr rfl fun j _ => M j) Z

theorem same_product (h : sameFaces p z) (v : Visitors U q) (w : TapeP q) :
    Xp v p w * Xp v z w = ax v p w.1 * ax v z w.1 *
      (bx v p w.2.1 * bx v z w.2.1) * (tailValue v p w.2.2)^2 := by
  change (ax v p w.1 * (bx v p w.2.1 * tailValue v p w.2.2)) *
    (ax v z w.1 * (bx v z w.2.1 * tailValue v z w.2.2)) = _
  rw [← same_value h]
  ring

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. The first ranks separate across distinct
-- roots. Only the second opening and the common suffix retain a
-- joint price. The fallback score keeps the full coefficient.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

def offer (a : Fin 80 → ℚ) (v : Visitors U q) (p : Pth U)
    (s : Option ℕ) (b x : ℚ) :=
  a (project (s.map fun i => markA v p x + (markB v p b+i))) * x * b

def earlyFee (a : Fin 80 → ℚ) (v : Visitors U q) (p : Pth U) (s : Option ℕ) (b : ℚ) :=
  umean (OpenRanks q) fun x => offer a v p s b (ax v p x)

def secondFee (a : Fin 80 → ℚ) (v : Visitors U q) (p z : Pth U) (s : Option ℕ) :=
  joinPrice (fun y => earlyFee a v p s (bx v p y))
    (fun y => earlyFee a v z s (bx v z y))

def equalFee (a : Fin 80 → ℚ) (v : Visitors U q) (p z : Pth U) :=
  umean (LastTape q) fun w => secondFee a v p z (tailLabel v p w) * (tailValue v p w)^2

theorem swap3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A × B × C → ℚ) :
    umean (A × B × C) f = umean C (fun z => umean B fun y => umean A fun x => f (x,y,z)) := by
  rw [umean_prod,commute]
  conv_lhs => rw [umean_prod]
  rw [commute]

theorem matched_at (hu : Pair54.Lane.Route U) (n d : ℕ) (m r : Fin 79 → ℕ)
    (v : Visitors U q) (p z : Pth U) (h : sameFaces p z) (x y : OpenRanks q)
    (w : LastTape q) :
    conditionalFee (fullTariff U n d m r) v p z (x,y,w) =
      matchFaces p z * (offer (nominal n d m r) v p (tailLabel v p w) (bx v p y) (ax v p x) *
        offer (nominal n d m r) v z (tailLabel v p w) (bx v z y) (ax v z x) *
        (tailValue v p w)^2) := by
  rw [conditionalFee,fullTariff,tape_parts hu,tape_parts hu,same_product h]
  simp only [offer,← same_label h]
  ring

theorem equal_fee (hu : Pair54.Lane.Route U) (n d : ℕ) (m r : Fin 79 → ℕ)
    (v : Visitors U q) (p z : Pth U) :
    umean (TapeP q) (conditionalFee (fullTariff U n d m r) v p z) =
      matchFaces p z * equalFee (nominal n d m r) v p z := by
  by_cases he : matchFaces p z = 0
  · simp [conditionalFee,fullTariff,he,umean]
  obtain ⟨h,hp⟩ := same_of_match he
  have E : own p 0 ≠ own z 0 := fun e => hp (Fin.ext e)
  rw [swap3,equalFee,← umean_mul_left]
  refine umean_congr fun w => ?_
  rw [secondFee,joinPrice,← umean_mul_right,← umean_mul_left]
  refine umean_congr fun y => ?_
  simp only [matched_at hu n d m r v p z h]
  rw [umean_mul_left,umean_mul_right]
  let a := nominal n d m r
  exact congrArg (fun x => matchFaces p z * (x * (tailValue v p w)^2))
    (split_a v E (offer a v p (tailLabel v p w) (bx v p y))
      (offer a v z (tailLabel v p w) (bx v z y)))

theorem matched_nominal [NeZero U] (hu : Pair54.Lane.Route U) (n d : ℕ) (m r : Fin 79 → ℕ) :
    matchedBill (U:=U) (q:=q) (mergedProduct n d m r) =
      umean (Visitors U q) (fun v => umean (Pth U) fun p =>
        ∑ z : Pth U, matchFaces p z * equalFee (nominal n d m r) v p z) := by
  rw [merged_tape hu,tapeBill]
  exact umean_congr fun v => umean_congr fun p => sum_congr rfl fun z _ =>
    equal_fee hu n d m r v p z

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Count the ordered first-root pairs that
-- can share a complete leaf sequence. At 64 owners the two lifts
-- of each residue modulo 32 use the same second rank array.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {U : ℕ}

def rootClass (x y : Fin U) : ℕ :=
  if x.val % 32 = y.val % 32 then 4
  else if U = 16 then (if tag x.val then 2 else 0) + (if tag y.val then 1 else 0)
  else 0

def members (U k : ℕ) :=
  ∑ x : Fin U, ∑ y : Fin U, if rootClass x y = k then rootPair x y else 0

theorem rootClass_bound (x y : Fin U) : rootClass x y < 5 := by
  unfold rootClass
  split_ifs <;> decide

theorem all_members (U : ℕ) :
    ∑ k ∈ range 5, members U k = ∑ x : Fin U, ∑ y : Fin U, rootPair x y := by
  unfold members
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp [sum_ite_eq,rootClass_bound]

theorem small_classes :
    [members 16 0,members 16 1,members 16 2,members 16 3,members 16 4] =
      [40,30,30,12,0] := by decide +kernel

theorem middle_classes : members 32 0 = 480 := by decide +kernel

theorem large_classes : members 64 0 = 1920 ∧ members 64 4 = 64 := by decide +kernel

end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Decide the joint law of the second opening
-- from the first two residues. Equal residues retain the original
-- square inside the expectation.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ} {p z : Pth U}

theorem owner_match (h : sameFaces p z) :
    own p 1 = own z 1 ↔ p.1.val % 32 = z.1.val % 32 := by
  have E : lf p 0 = lf z 0 := by unfold lf; rw [same_leaves h]
  change (p.1.val*16 + lf p 0)%512 = (z.1.val*16 + lf z 0)%512 ↔ _
  rw [E]
  omega

theorem twin_labels (e : p.1.val % 32 = z.1.val % 32) :
    lane p = lane z := by
  unfold lane
  have eq : p.1.val / 2 % 8 = z.1.val / 2 % 8 := by omega
  rw [eq]

theorem twin_mass (h : sameFaces p z) (e : p.1.val % 32 = z.1.val % 32)
    (v : Visitors U q) : bx v p = bx v z := by
  have E : Live.state v p 1 = Live.state v z 1 := by
    unfold Live.state
    rw [(owner_match h).mpr e]
  funext y
  unfold bx testB
  rw [E,h.2,twin_labels e]

theorem other_fee (a : Fin 80 → ℚ) (v : Visitors U q) (s : Option ℕ)
    (h : sameFaces p z) (e : rootClass p.1 z.1 ≠ 4) :
    secondFee a v p z s =
      umean (OpenRanks q) (fun y => earlyFee a v p s (bx v p y)) *
      umean (OpenRanks q) (fun y => earlyFee a v z s (bx v z y)) := by
  have X : own p 1 ≠ own z 1 := by
    intro g
    apply e
    unfold rootClass
    rw [if_pos ((owner_match h).mp g)]
  exact split_b v X (earlyFee a v p s) (earlyFee a v z s)

theorem twin_fee (a : Fin 80 → ℚ) (v : Visitors U q) (s : Option ℕ)
    (h : sameFaces p z) (e : rootClass p.1 z.1 = 4) :
    secondFee a v p z s =
      umean (OpenRanks q) (fun y => earlyFee a v p s (bx v p y) *
        earlyFee a v z s (bx v p y)) := by
  have E : p.1.val % 32 = z.1.val % 32 := by
    unfold rootClass at e
    split_ifs at e <;> first | assumption | omega
  unfold secondFee joinPrice
  rw [← twin_mass h E]

end
end ShrincsGolfCandidate.CodeW.Paired.Line





-- 2026-12-18, Kasimir. An opening score of at least 79 can
-- never regain a nonzero index by adding the remaining score.
-- Keep it as a single extra entry in the exact opening histogram.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

def joinMark (l r : ℕ) : Fin 80 := ⟨min 79 (l+r),by omega⟩
def pricedMark (s : Option ℕ) (k : Fin 80) := project (s.map fun i => k.val+i)

theorem join_mark (l r : ℕ) (s : Option ℕ) :
    project (s.map fun j => l+(r+j)) = pricedMark s (joinMark l r) := by
  cases s with
  | none => rfl
  | some i =>
    change project (some (l+(r+i))) = project (some (min 79 (l+r)+i))
    rw [← Nat.add_assoc]
    by_cases h : l+r ≤ 79
    · rw [min_eq_right h]
    rw [min_eq_left (le_of_not_ge h),project,project,dif_neg (by omega),dif_neg (by omega)]

def openMark (v : Visitors U q) (p : Pth U) (x y : OpenRanks q) :=
  joinMark (markA v p (ax v p x)) (markB v p (bx v p y))

def openWeight (v : Visitors U q) (p : Pth U) (k : Fin 80) :=
  umean (OpenRanks q) fun y => umean (OpenRanks q) fun x =>
    if openMark v p x y = k then ax v p x * bx v p y else 0

def openPrice (a : Fin 80 → ℚ) (s : Option ℕ) (v : Visitors U q) (p : Pth U) :=
  ∑ k : Fin 80, a (pricedMark s k) * openWeight v p k

theorem openWeight_nn (v : Visitors U q) (p : Pth U) (k : Fin 80) :
    0 ≤ openWeight v p k := by
  have H {A : Type} [Fintype A] (P : A → Prop) : 0 ≤ mass P :=
    umean_nonneg fun _ => by split <;> norm_num
  refine umean_nonneg fun _ => umean_nonneg fun _ => ?_
  split
  · exact mul_nonneg (H _) (H _)
  · exact le_rfl

theorem open_price (a : Fin 80 → ℚ) (v : Visitors U q) (p : Pth U) (s : Option ℕ) :
    umean (OpenRanks q) (fun y => earlyFee a v p s (bx v p y)) = openPrice a s v p := by
  let G := fun (k : Fin 80) (y x : OpenRanks q) =>
    a (pricedMark s k) * (if openMark v p x y = k then ax v p x * bx v p y else 0)
  have E (k : Fin 80) : a (pricedMark s k) * openWeight v p k =
      umean (OpenRanks q) (fun y => umean (OpenRanks q) (G k y)) := by
    simp only [G,openWeight,umean_mul_left]
  unfold openPrice
  simp only [E]
  rw [← umean_sum univ (fun k y => umean (OpenRanks q) (G k y))]
  refine umean_congr fun y => ?_
  rw [← umean_sum univ (fun k => G k y)]
  refine umean_congr fun x => ?_
  simp only [G,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  rw [offer,join_mark,mul_assoc] <;> rfl

theorem distinct_fee (a : Fin 80 → ℚ) (v : Visitors U q) (s : Option ℕ)
    {p z : Pth U} (h : sameFaces p z) (e : rootClass p.1 z.1 ≠ 4) :
    secondFee a v p z s = openPrice a s v p * openPrice a s v z := by
  rw [other_fee a v s h e,open_price,open_price]

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Subtract the discount for both opening
-- marks against a single common suffix. Any downward-rounded
-- weights can be used, leaving the remainder at full price.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

def grossOpen (v : Visitors U q) (p : Pth U) := ∑ k, openWeight v p k

def recovered (a : Fin 80 → ℚ) (s : Option ℕ) (u w : Fin 80 → ℚ) :=
  ∑ i, ∑ j, (1 - a (pricedMark s i)*a (pricedMark s j)) * (u i*w j)

theorem recovered_eq (a : Fin 80 → ℚ) (s : Option ℕ)
    (v : Visitors U q) (p z : Pth U) :
    openPrice a s v p * openPrice a s v z +
      recovered a s (openWeight v p) (openWeight v z) =
      grossOpen v p * grossOpen v z := by
  unfold recovered openPrice grossOpen
  rw [sum_mul_sum,sum_mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem credit_nonneg (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (s : Option ℕ) (i j : Fin 80) :
    0 ≤ 1 - a (pricedMark s i)*a (pricedMark s j) :=
  sub_nonneg.mpr ((mul_le_of_le_one_left (ha _).1 (ha _).2).trans (ha _).2)

theorem recovered_le (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (s : Option ℕ)
    (u w : Fin 80 → ℚ) (v : Visitors U q) (p z : Pth U)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ openWeight v p i)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ openWeight v z i) :
    recovered a s u w ≤ recovered a s (openWeight v p) (openWeight v z) :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul (hu i).2 (hw j).2 (hw j).1
      (openWeight_nn v p i)) (credit_nonneg a ha s i j)

theorem weighted_recovery (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (u w : Fin 80 → ℚ) (v : Visitors U q) {p z : Pth U}
    (h : sameFaces p z) (e : rootClass p.1 z.1 ≠ 4)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ openWeight v p i)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ openWeight v z i) :
    equalFee a v p z + umean (LastTape q) (fun t =>
      recovered a (tailLabel v p t) u w * (tailValue v p t)^2) ≤
      grossOpen v p * grossOpen v z * umean (LastTape q) (fun t => (tailValue v p t)^2) := by
  rw [equalFee,← umean_add,← umean_mul_left]
  refine umean_mono fun t => ?_
  rw [← add_mul,distinct_fee a v _ h e]
  exact mul_le_mul_of_nonneg_right
    ((add_le_add le_rfl (recovered_le a ha _ u w v p z hu hw)).trans_eq (recovered_eq a _ v p z))
    (sq_nonneg _)

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Convolve the opening histograms, leaving
-- unretained first and second marks outside the credited mass.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

abbrev PrefixFees := Fin 24 → ℚ

def frontFees (v : Visitors U q) (p : Pth U) (i : Fin 24) :=
  umean (OpenRanks q) fun x => if markA v p (ax v p x) = i.val then ax v p x else 0

def rearFees (v : Visitors U q) (p : Pth U) (i : Fin 24) :=
  umean (OpenRanks q) fun x => if markB v p (bx v p x) = i.val then bx v p x else 0

def convolution (a b : PrefixFees) (k : Fin 80) :=
  ∑ i : Fin 24, ∑ j : Fin 24, if joinMark i.val j.val = k then a i*b j else 0

theorem finite_mark (n : ℕ) (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i : Fin 24, if n = i.val then f i.val else 0) ≤ f n := by
  by_cases h : n < 24
  · have E (i : Fin 24) : n = i.val ↔ (⟨n,h⟩ : Fin 24) = i := by rw [Fin.ext_iff]
    simp only [E,sum_ite_eq,mem_univ,if_true] <;> exact le_rfl
  · have E (i : Fin 24) : n ≠ i.val := by omega
    simpa only [E,if_false,sum_const_zero] using hf n

theorem prefix_pair {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a b : ℕ) (k : Fin 80) :
    (∑ i : Fin 24, ∑ j : Fin 24, if joinMark i.val j.val = k then
      (if a = i.val then x else 0) * (if b = j.val then y else 0) else 0) ≤
      if joinMark a b = k then x*y else 0 := by
  let f := fun u w => if joinMark u w = k then x*y else 0
  have H (i j) : 0 ≤ f i j := by unfold f; split <;> first | exact le_rfl | exact mul_nonneg hx hy
  refine le_trans ?_ (finite_mark a (fun i => f i b) (fun i => H i b))
  refine sum_le_sum fun i _ => ?_
  by_cases e : a = i.val
  · simp only [if_pos e]
    refine le_trans ?_ (finite_mark b (f i.val) (H i.val))
    refine sum_le_sum fun j _ => ?_
    by_cases g : b = j.val <;> simp [e,g,f]
  · simp [e]

theorem convolve_lower (v : Visitors U q) (p : Pth U) (k : Fin 80) :
    convolution (frontFees v p) (rearFees v p) k ≤ openWeight v p k := by
  let G := fun (i j : Fin 24) (y x : OpenRanks q) => if joinMark i.val j.val = k then
      (if markA v p (ax v p x) = i.val then ax v p x else 0) *
      (if markB v p (bx v p y) = j.val then bx v p y else 0) else 0
  have E (i j : Fin 24) :
      (if joinMark i.val j.val = k then frontFees v p i * rearFees v p j else 0) =
      umean (OpenRanks q) (fun y => umean (OpenRanks q) (G i j y)) := by
    by_cases h : joinMark i.val j.val = k
    · simp only [G,if_pos h,umean_mul_right,umean_mul_left,frontFees,rearFees]
    · simp only [G,if_neg h,umean_const]
  let F := fun (i : Fin 24) (y x : OpenRanks q) => ∑ j, G i j y x
  have I (i : Fin 24) : (∑ j, umean (OpenRanks q) (fun y => umean (OpenRanks q) (G i j y))) =
      umean (OpenRanks q) (fun y => umean (OpenRanks q) (F i y)) := by
    simp only [F,umean_sum]
  simp only [convolution,E,I]
  rw [← umean_sum univ (fun i y => umean (OpenRanks q) (F i y))]
  refine umean_mono fun y => ?_
  rw [← umean_sum univ (fun i => F i y)]
  refine umean_mono fun x => ?_
  have N {A : Type} [Fintype A] (P : A → Prop) : 0 ≤ mass P :=
    umean_nonneg fun _ => by split <;> norm_num
  exact prefix_pair (N (testA v p x)) (N (testB v p y))
    (markA v p (ax v p x)) (markB v p (bx v p y)) k

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Only actually scored common suffixes
-- can earn a credit. The omitted suffix mark and all lower-bound
-- errors are left in the gross second moment.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

def suffixWeight (v : Visitors U q) (p : Pth U) (k : Fin 79) :=
  umean (LastTape q) fun t =>
    if tailLabel v p t = some k.val then (tailValue v p t)^2 else 0

def lowerCredit (a u w : Fin 80 → ℚ) (b : Fin 79 → ℚ) :=
  ∑ k : Fin 79, recovered a (some k.val) u w * b k

theorem suffix_once (s : Option ℕ) (f : Option ℕ → ℚ) (hf : ∀ i, 0 ≤ f i) :
    (∑ k : Fin 79, if s = some k.val then f (some k.val) else 0) ≤ f s := by
  by_cases h : ∃ k : Fin 79, s = some k.val
  · obtain ⟨k,rfl⟩ := h
    have H (j : Fin 79) : some k.val = some j.val ↔ k = j := by
      rw [Option.some.injEq,Fin.ext_iff]
    simp only [H,sum_ite_eq,mem_univ,if_true] <;> exact le_rfl
  · have H (j : Fin 79) : s ≠ some j.val := fun e => h ⟨j,e⟩
    simpa only [H,if_false,sum_const_zero] using hf s

theorem recovered_nn (a u w : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) (s : Option ℕ) :
    0 ≤ recovered a s u w :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (credit_nonneg a ha s i j) (mul_nonneg (hu i) (hw j))

theorem supported_credit (a u w : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) (v : Visitors U q) (p : Pth U)
    (b : Fin 79 → ℚ) (hb : ∀ i, b i ≤ suffixWeight v p i) :
    lowerCredit a u w b ≤
      umean (LastTape q) (fun t => recovered a (tailLabel v p t) u w * (tailValue v p t)^2) := by
  let G := fun (k : Fin 79) (t : LastTape q) =>
    if tailLabel v p t = some k.val then recovered a (some k.val) u w * (tailValue v p t)^2 else 0
  have K (k : Fin 79) : recovered a (some k.val) u w * b k ≤ umean (LastTape q) (G k) := by
    refine (mul_le_mul_of_nonneg_left (hb k) (recovered_nn a u w ha hu hw _)).trans_eq ?_
    rw [suffixWeight,← umean_mul_left]
    exact umean_congr fun t => by simp only [G,mul_ite,mul_zero]
  refine (sum_le_sum (s:=univ) (fun k _ => K k)).trans ?_
  rw [← umean_sum univ G]
  exact umean_mono fun t => suffix_once (tailLabel v p t)
    (fun s => recovered a s u w * (tailValue v p t)^2)
    (fun s => mul_nonneg (recovered_nn a u w ha hu hw s) (sq_nonneg _))

theorem compressed_recovery (a u w : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (v : Visitors U q) {p z : Pth U} (h : sameFaces p z) (e : rootClass p.1 z.1 ≠ 4)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ openWeight v p i)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ openWeight v z i)
    (b : Fin 79 → ℚ) (hb : ∀ i, b i ≤ suffixWeight v p i) :
    equalFee a v p z + lowerCredit a u w b ≤
      grossOpen v p * grossOpen v z * umean (LastTape q) (fun t => (tailValue v p t)^2) :=
  (add_le_add le_rfl (supported_credit a u w ha (fun i => (hu i).1) (fun i => (hw i).1)
    v p b hb)).trans (weighted_recovery a ha u w v h e hu hw)

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Apply finite score credits directly to the
-- paired path law, retaining the original product on unscored bins.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ} {t : ℚ}

def clipped (t : ℚ) (x y : ℚ) := PathClip.cap t (min t x) (min t y)
def tapeCell (t : ℚ) (v : Visitors U q) (p z : Pth U) :=
  umean (TapeP q) fun w => clipped t (Xp v p w) (Xp v z w)

theorem xp_nn (v : Visitors U q) (p : Pth U) (w : TapeP q) : 0 ≤ Xp v p w := by
  have n {A : Type} [Fintype A] (P : A → Prop) : 0 ≤ mass P :=
    umean_nonneg fun _ => by split <;> norm_num
  exact mul_nonneg (n _) (mul_nonneg (n _) (mul_nonneg (prod_nonneg fun _ _ => n _) (n _)))

def scoreWeight (A : Type) [Fintype A] (_ : A) := (Fintype.card A : ℚ)⁻¹

theorem uniform_moment {A : Type} [Fintype A] (f : A → ℚ) :
    PathClip.moment univ (scoreWeight A) f = umean A f := by
  unfold PathClip.moment scoreWeight umean
  rw [← mul_sum,mul_comm,div_eq_mul_inv]

def bucket {A κ : Type} [Fintype A] [DecidableEq κ] (tag : A → κ)
    (k : κ) (f : A → ℚ) :=
  PathClip.moment (univ.filter fun i => tag i = k) (scoreWeight A) f

theorem price_credit {κ : Type} [Fintype κ] [DecidableEq κ] (ht : 0 ≤ t)
    (v : Visitors U q) (p z : Pth U) (tag : TapeP q → κ) {j x y : κ → ℚ}
    (hj : ∀ k, j k ≤ bucket tag k (fun w => Xp v p w * Xp v z w))
    (hx : ∀ k, bucket tag k (Xp v p) ≤ x k) (hy : ∀ k, bucket tag k (Xp v z) ≤ y k) :
    tapeCell t v p z + ∑ k, PathClip.saving t (j k) (x k) (y k) ≤ price v p z := by
  have b := PathClip.credit_bins ht univ tag (scoreWeight (TapeP q)) (Xp v p) (Xp v z)
    (fun _ _ => by unfold scoreWeight; positivity) (fun w _ => xp_nn v p w)
    (fun w _ => xp_nn v z w) hj hx hy
  rw [le_sub_iff_add_le,uniform_moment] at b
  rw [← price_eq]
  unfold tapeCell
  rw [← uniform_moment]
  exact b

def cutPairs (U q : ℕ) [NeZero U] (t : ℚ) :=
  View.avgSig q fun S => umean (Pth U) fun p => ∑ z : Pth U,
    if z = p then 0 else clipped t (View.Route.pathCov U S p) (View.Route.pathCov U S z)

def tally (f : Visitors U q → Pth U → Pth U → ℚ) :=
  umean (Visitors U q) fun v => umean (Pth U) fun p =>
    ∑ z : Pth U, if z = p then 0 else f v p z

theorem cut_identity [NeZero U] (hu : Pair54.Lane.Route U) (q : ℕ) (t : ℚ) :
    cutPairs U q t = tally (U:=U) (q:=q) (tapeCell t) := by
  have h : 64 / U * U = 64 := by rcases hu with rfl | rfl | rfl <;> decide
  let f := fun d : DrawP U q => umean (Pth U) fun p => ∑ z : Pth U,
    if z = p then 0 else clipped t (Xp d.1 p d.2) (Xp d.1 z d.2)
  refine Eq.trans (b := umean (DrawP U q) f) ?_ ?_
  · unfold cutPairs View.avgSig
    apply from_hist h
    intro a d
    simp only [f,path_p h hu]
  unfold tally
  rw [umean_prod]
  apply umean_congr
  intro v
  unfold f
  rw [commute]
  apply umean_congr
  intro p
  rw [umean_sum univ (fun z w => if z = p then 0 else clipped t (Xp v p w) (Xp v z w))]
  refine sum_congr rfl fun z _ => ?_
  by_cases e : z = p
  · simp [e,umean]
  · simp only [if_neg e,tapeCell]

theorem cut_credit [NeZero U] (hu : Pair54.Lane.Route U)
    (credit : Visitors U q → Pth U → Pth U → ℚ)
    (h : ∀ v p z, z ≠ p → tapeCell t v p z + credit v p z ≤ price v p z) :
    cutPairs U q t + tally credit ≤ products U q := by
  rw [cut_identity hu]
  unfold tally products
  rw [← umean_add]
  refine umean_mono fun v => ?_
  rw [← umean_add]
  refine umean_mono fun p => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases e : z = p
  · simp [e]
  · simp only [if_neg e]
    exact h v p z e

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Apply the actual two multipliers to
-- every nonmatching pair. A partition into score or final
-- split classes can leave any unpriced cells at full charge.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset PathClip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local instance 10] Classical.propDecidable

variable {U q n d e c : ℕ} {t : ℚ}

def remainingRate (n d e c : ℕ) (m r : Fin 79 → ℕ)
    (v : Visitors U q) (i : Pth U) (x : TapeP q) :=
  paidBin n d e c m r (tapeIndex v x i)

theorem remaining_ok (n e c : ℕ) (hd : 0 < d) (m r : Fin 79 → ℕ)
    (v : Visitors U q) (i : Pth U) (x : TapeP q) :
    0 ≤ remainingRate n d e c m r v i x ∧ remainingRate n d e c m r v i x ≤ 1 := by
  rw [remainingRate,paidBin,chosen_paid _ _ _ _ hd]
  exact paidRange (by positivity) (by positivity) (by positivity) (by positivity)

def remainingFee (n d e c : ℕ) (m r : Fin 79 → ℕ) (t : ℚ)
    (v : Visitors U q) (i j : Pth U) :=
  umean (TapeP q) fun x => damp t (remainingRate n d e c m r v i x)
    (remainingRate n d e c m r v j x) (Xp v i x) (Xp v j x)

def outsideBill (f : Visitors U q → Pth U → Pth U → ℚ) :=
  tally (fun v i j => (1-matchFaces i j) * f v i j)

theorem outside_tape (m r : Fin 79 → ℕ) :
    tapeBill q (restTariff U n d e c m r t) =
    outsideBill (U:=U) (q:=q) (remainingFee n d e c m r t) := by
  unfold tapeBill outsideBill tally
  refine umean_congr fun v => umean_congr fun i => sum_congr rfl fun j _ => ?_
  change umean (TapeP q) (conditionalFee (restTariff U n d e c m r t) v i j) =
    if j = i then 0 else (1-matchFaces i j) * remainingFee n d e c m r t v i j
  by_cases h : j = i
  · rw [if_pos h]
    refine Eq.trans ?_ (umean_const (TapeP q) 0)
    refine umean_congr fun w => ?_
    rw [conditionalFee,restTariff,if_pos h]
  rw [if_neg h,remainingFee,← umean_mul_left]
  refine umean_congr fun w => ?_
  rw [conditionalFee,restTariff,if_neg h] <;> rfl

theorem outside_credit {κ : Type} [Fintype κ] [DecidableEq κ]
    (hd : 0 < d) (ht : 0 ≤ t) (m r : Fin 79 → ℕ)
    (v : Visitors U q) (i j : Pth U) (code : TapeP q → κ)
    {w z x y : κ → ℚ} (hw : ∀ k, w k ≤ 1) (ab : ∀ a,
      remainingRate n d e c m r v i a * remainingRate n d e c m r v j a ≤ w (code a))
    (hz : ∀ k, z k ≤ bucket code k (fun a => Xp v i a * Xp v j a))
    (hx : ∀ k, bucket code k (Xp v i) ≤ x k) (hy : ∀ k, bucket code k (Xp v j) ≤ y k) :
    remainingFee n d e c m r t v i j +
      ∑ k, max (saving t (z k) (x k) (y k)) ((1-w k)*z k) ≤ price v i j := by
  have E := debit_bins ht univ code (scoreWeight (TapeP q)) (Xp v i) (Xp v j)
    (remainingRate n d e c m r v i) (remainingRate n d e c m r v j)
    (fun _ _ => by unfold scoreWeight; positivity) (fun a _ => xp_nn v i a)
    (fun a _ => xp_nn v j a) (fun a _ => remaining_ok n e c hd m r v i a)
    (fun a _ => remaining_ok n e c hd m r v j a) hw (fun a _ => ab a) hz hx hy
  unfold debit at E
  rw [uniform_moment,uniform_moment] at E
  rw [← price_eq]
  exact E

theorem outside_le (f g : Visitors U q → Pth U → Pth U → ℚ)
    (h : ∀ v i j, j ≠ i → matchFaces i j = 0 → f v i j + g v i j ≤ price v i j) :
    outsideBill f + outsideBill g ≤ outsideBill (U:=U) (q:=q) price := by
  unfold outsideBill tally
  rw [← umean_add]
  refine umean_mono fun v => ?_
  rw [← umean_add]
  refine umean_mono fun i => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = i
  · simp [e]
  by_cases b : matchFaces i j = 0
  · simpa only [if_neg e,b,sub_zero,one_mul] using h v i j e b
  have B : matchFaces i j = 1 := by
    unfold matchFaces rootPair at b ⊢
    split_ifs at b ⊢ <;> simp_all
  simp [B]

end
end ShrincsGolfCandidate.CodeW.Paired.Line





-- 2026-12-18, Kasimir. Check all eight weighted sums. To use
-- these caps, JointUpper must separately certify the 72 entries.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open KeyW Input
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan (readBoth)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def proposed : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 5513844519063902375278849358961830101123778857664512, 32909985045658560936100659098428707538900570356056064, 252063450520673598662004951685061873217678792982528, 856784486291556246017721908162285897256451237216256, 2725101241211183440738736998611942465357037470482432, 8101644958282460955092159053526555281150282559389696, 22676448001315757139466837614894041997805159654096896, 60412520325863934787210760900099542535761355490721792, 154429046898169713761803179291536844498677060761288704, 381689193675260110024496441667532095689823047269744640, 915370347501464680017002403036453366629189728136593408, 2112188210085456361715293602872700161576302112394969088, 4799131698214394335848160484190134691201806032879747072, 10670375496824547390317506758205643488613457829843435520, 23261675067580693839575307347388095503613453328191586304, 49805121843952604493468580732749629493544744936617803776, 104854266295060464449143839296373718920534525801721233408, 217268269329233546190659507809494188084316241727649218560, 443594713777511734369276140142504123016517413829326405632, 893225746357492217975512155226354415178918483289673039872, 1774869184401897225016572829168374102095747621673580363776, 3481881574389515302840872451064174745154978417035987386368, 6747871208254406563179565105942510549858568176137804972032, 12924953125671720067755892889115181954034750659011626926080],
   [0, 0, 0, 0, 0, 1174476337956403430517195942075278389977075949764608, 6504391485287738843414837650717628979846528985202688, 55739743533851017824741692979504066520046955921408, 181195474278740876125964251175052536724466857672704, 551518662220127296779231785211204867014187504631808, 1574650298205291016810538815739945316048706740420608, 4247238000936903055688422226998314886116152870699008, 10928447466959921301558170047918614701594057895837696, 27023397258458088727940981827583256980563872075218944, 64573119750817330834753578688363810562499286541533184, 149837938883841751035242251823553760307615120895246336, 338824262453465634767019166822200066677876538472398848, 749098450142946350366306578413169175677756025058885632, 1622339485954238280273663886693776770634086097310711808, 3448549838075181665095343896345697639483681531588771840, 7206869020773747749319991553142017445550287556752441344, 14824903195296395721223132421047815084752772132941856768, 30048056799391009710191900976039661993035004004316217344, 60074467957292514677633476989108075365303073494987177984, 118575754368028194019138475781947490744329127889245044736, 231197912083325634700351492806784831821621240983323672576, 445520547951509946029163727337414428367022055933981229056, 848945646605518348494691309057345048122871931264806420480, 1600273632808749045718183844739495812694870103186888196096],
   [0, 0, 0, 0, 0, 314359526233032160952204767665600025083794973261824, 1733808155910903537886126382954814665015067452375040, 66364311793612155972651359947644216999342656978944, 225976780567539194253311542444271679270886525894656, 710441352358701639706753302000357286330637953794048, 2077998160930516655128821262865380244505279040847872, 5718011193823199426601906832672877817560316013182976, 14951123467948614931418121616678482979782386390138880, 37422655139121994218073395123010754007243632905551872, 90164235980385018513941910891442623138018267123154944, 210087138673204316366240678026529835075838862612758528, 474994370204481895659793771360383689098235913804185600, 1046085555213289171216835109190002027874647784273477632, 2249300367581816370336433475022940116191472417228455936, 4733332995859260303079036412713150649201612818967691264, 9767729106125367616450455046778909181500109953754464256, 19797005636831587999250462953949296142392301877960114176, 39462984319856289157507262039948438346596051342894039040, 77484325336039856986797896332425806347745621037256015872, 150043246849216176186487030068029259499315725236885782528, 286799882138221256257705270194718277037930760387256385536, 541582077970418232971664070208158743258488759121283645440, 1011307985858505499426285853135063607278054353649270784000, 1868727311333512364810982585660270009054285784201943842816]]

def commonCaps : Charges.Raw := fun k q => (proposed.getD k []).getD q 0

theorem capH :
    subtotal readBoth commonCaps WinH.numer WinH.denom inputH ≤ WinH.x := by
  decide +kernel

theorem capI :
    subtotal readBoth commonCaps WinI.numer WinI.denom inputI ≤ WinI.x := by
  decide +kernel

theorem capJ :
    subtotal readBoth commonCaps WinJ.numer WinJ.denom inputJ ≤ WinJ.x := by
  decide +kernel

theorem capK :
    subtotal readBoth commonCaps WinK.numer WinK.denom inputK ≤ WinK.x := by
  decide +kernel

theorem capL :
    subtotal readBoth commonCaps WinL.numer WinL.denom inputL ≤ WinL.x := by
  decide +kernel

theorem capM :
    subtotal readBoth commonCaps WinM.numer WinM.denom inputM ≤ WinM.x := by
  decide +kernel

theorem capN :
    subtotal readBoth commonCaps WinN.numer WinN.denom inputN ≤ WinN.x := by
  decide +kernel

theorem capO :
    subtotal readBoth commonCaps WinO.numer WinO.denom inputO ≤ WinO.x := by
  decide +kernel

theorem pooled : Totaled readBoth commonCaps :=
  ⟨capH,capI,capJ,capK,capL,capM,capN,capO⟩

theorem pooled_coverage (m : Measured readBoth) (h : EndPrices)
    (j : JointUpper readBoth commonCaps) : SignedCoverage :=
  common_coverage m h j pooled

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch

-- 2026-12-18, Kasimir. The gross shared-face charge uses
-- both original path factors. The rank discount can be omitted
-- entirely when the two second openings have the same owner.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset PathClip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ} {p z : Pth U}

theorem nominal_range (n d : ℕ) (m r : Fin 79 → ℕ) (i : Fin 80) :
    0 ≤ nominal n d m r i ∧ nominal n d m r i ≤ 1 := by
  cases i using Fin.cases with
  | zero => simp [nominal]
  | succ k =>
    simp only [nominal,Fin.cases_succ]
    exact paidRange (by positivity) (by positivity) (by positivity) (by positivity)

theorem early_range (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (v : Visitors U q) (p : Pth U) (s : Option ℕ) (y : OpenRanks q) :
    0 ≤ earlyFee a v p s (bx v p y) ∧
    earlyFee a v p s (bx v p y) ≤ earlyFee (fun _ => 1) v p s (bx v p y) := by
  have H {A : Type} [Fintype A] (P : A → Prop) : 0 ≤ mass P :=
    umean_nonneg fun _ => by split <;> norm_num
  have B : 0 ≤ bx v p y := H _
  constructor
  · exact umean_nonneg fun x => mul_nonneg (mul_nonneg (ha _).1 (H _)) B
  exact umean_mono fun x => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ha _).2 (H _)) B

theorem equal_le_full (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (v : Visitors U q) (p z : Pth U) :
    equalFee a v p z ≤ equalFee (fun _ => 1) v p z := by
  refine umean_mono fun w => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine umean_mono fun y => ?_
  have X := early_range a ha v p (tailLabel v p w) y
  have Y := early_range a ha v z (tailLabel v p w) y
  exact mul_le_mul X.2 Y.2 Y.1 (X.1.trans X.2)

theorem equal_gross (v : Visitors U q) (h : sameFaces p z) (hp : p.1 ≠ z.1) :
    price v p z = equalFee (fun _ => 1) v p z := by
  have E : own p 0 ≠ own z 0 := fun e => hp (Fin.ext e)
  rw [← price_eq,joinPrice,swap3,equalFee]
  refine umean_congr fun w => ?_
  rw [secondFee,joinPrice,← umean_mul_right]
  refine umean_congr fun y => ?_
  let f := fun (i : Pth U) (x : ℚ) => offer (fun _ => 1) v i (tailLabel v p w) (bx v i y) x
  refine Eq.trans ?_ (congrArg (· * (tailValue v p w)^2) (split_a v E (f p) (f z)))
  rw [joinPrice,← umean_mul_right]
  refine umean_congr fun x => ?_
  rw [same_product h]
  simp only [f,offer]
  ring

theorem gross_factor (v : Visitors U q) (h : sameFaces p z) (hp : p.1 ≠ z.1)
    (e : rootClass p.1 z.1 ≠ 4) :
    price v p z = grossOpen v p * grossOpen v z *
      umean (LastTape q) (fun w => (tailValue v p w)^2) := by
  rw [equal_gross v h hp,equalFee,← umean_mul_left]
  refine umean_congr fun w => ?_
  rw [distinct_fee _ _ _ h e]
  simp only [openPrice,grossOpen,one_mul]

theorem rank_credit (a u w : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (v : Visitors U q) (h : sameFaces p z) (hp : p.1 ≠ z.1)
    (e : rootClass p.1 z.1 ≠ 4)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ openWeight v p i)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ openWeight v z i)
    (b : Fin 79 → ℚ) (hb : ∀ i, b i ≤ suffixWeight v p i) :
    equalFee a v p z + lowerCredit a u w b ≤ price v p z :=
  (compressed_recovery a u w ha v h e hu hw b hb).trans_eq (gross_factor v h hp e).symm

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Compressed first and second rank
-- histograms, combined once with the common suffix bins.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

def keptRanks (v : Visitors U q) (i : Pth U) :=
  convolution (frontFees v i) (rearFees v i)

def keptCredit (a : Fin 80 → ℚ) (v : Visitors U q) (i j : Pth U) :=
  if rootClass i.1 j.1 = 4 then 0
  else lowerCredit a (keptRanks v i) (keptRanks v j) (suffixWeight v i)

theorem kept_range (v : Visitors U q) (i : Pth U) (k : Fin 80) :
    0 ≤ keptRanks v i k ∧ keptRanks v i k ≤ openWeight v i k := by
  refine ⟨?_,convolve_lower v i k⟩
  have H {A : Type} [Fintype A] (P : A → Prop) : 0 ≤ mass P :=
    umean_nonneg fun _ => by split <;> norm_num
  unfold keptRanks convolution
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split
  · unfold frontFees rearFees
    refine mul_nonneg (umean_nonneg fun _ => ?_) (umean_nonneg fun _ => ?_)
    · split <;> first | exact le_rfl | exact H _
    · split <;> first | exact le_rfl | exact H _
  exact le_rfl

theorem suffix_nn (v : Visitors U q) (i : Pth U) (k : Fin 79) :
    0 ≤ suffixWeight v i k := by
  exact umean_nonneg fun _ => by split <;> first | exact le_rfl | exact sq_nonneg _

theorem kept_nn (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (v : Visitors U q) (i j : Pth U) : 0 ≤ keptCredit a v i j := by
  unfold keptCredit
  split
  · exact le_rfl
  exact sum_nonneg fun k _ => mul_nonneg (recovered_nn a _ _ ha
    (fun l => (kept_range v i l).1) (fun l => (kept_range v j l).1) _) (suffix_nn v i k)

theorem kept_paid (a : Fin 80 → ℚ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (v : Visitors U q) {i j : Pth U} (s : sameFaces i j) (l : i.1 ≠ j.1) :
    equalFee a v i j + keptCredit a v i j ≤ price v i j := by
  by_cases e : rootClass i.1 j.1 = 4
  · rw [keptCredit,if_pos e,add_zero]
    exact (equal_le_full a ha v i j).trans_eq (equal_gross v s l).symm
  rw [keptCredit,if_neg e]
  exact rank_credit a _ _ ha v s l e (kept_range v i)
    (kept_range v j) _ (fun _ => le_rfl)

end
end ShrincsGolfCandidate.CodeW.Paired.Line

-- 2026-12-18, Kasimir. Subtract the opening and complementary
-- credits once from the complete ordered-pair bill. This lets a
-- common continuation charge cover several later split points.
namespace ShrincsGolfCandidate.CodeW.Paired.Line
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
attribute [local instance 10] Classical.propDecidable

variable {U q : ℕ}

def keptBill (a : Fin 80 → ℚ) :=
  tally (U:=U) (q:=q) (fun v i j => matchFaces i j * keptCredit a v i j)

theorem net_charge [NeZero U] (hu : Pair54.Lane.Route U) (n d : ℕ)
    (m r : Fin 79 → ℕ) :
    matchedBill (U:=U) (q:=q) (mergedProduct n d m r) +
      keptBill (U:=U) (q:=q) (nominal n d m r) +
      outsideBill (U:=U) (q:=q) price ≤ products U q := by
  rw [matched_nominal hu]
  unfold keptBill outsideBill tally products
  rw [← umean_add,← umean_add]
  refine umean_mono fun v => ?_
  rw [← umean_add,← umean_add]
  refine umean_mono fun i => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = i
  · subst j
    simp [matchFaces,rootPair]
  simp only [if_neg e]
  by_cases h : matchFaces i j = 0
  · simp [h]
  obtain ⟨s,l⟩ := same_of_match h
  have P := kept_paid _ (nominal_range n d m r) v s l
  have X : 0 ≤ matchFaces i j := by unfold matchFaces; split <;> positivity
  rw [← mul_add]
  calc
    _ ≤ matchFaces i j * price v i j + (1-matchFaces i j) * price v i j :=
      add_le_add (mul_le_mul_of_nonneg_left P X) le_rfl
    _ = _ := by ring

end
end ShrincsGolfCandidate.CodeW.Paired.Line

namespace Pair54.Row.Live.Radix.PairedRows
open Flow Fold Stripe Finset ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Rules)
open ShrincsGolfCandidate.CodeW.Paired.Line
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

variable {U q u y p d z : ℕ} [NeZero U] {t : ℚ}

private theorem combine_net {m k u r b g G j J x y z : ℚ}
    (h1 : m+k+u ≤ g) (h2 : r+b ≤ u) (h3 : g ≤ G) (h4 : j ≤ J)
    (h5 : x ≤ k) (h6 : y ≤ b) (h7 : G+J-x-y ≤ z) :
    m+j+r ≤ z := by
  linarith only [h1,h2,h3,h4,h5,h6,h7]

theorem terms_from_net (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    {g : High.Cache.Paired.Face.Laws} (valid : Rules 1 g) (hc : Checked g U q u y)
    (ht : 0 ≤ t) (hd : 0 < d)
    {gross adj merged other : ℚ}
    (credit : Visitors U q → Pth U → Pth U → ℚ)
    (full : products U q ≤ gross) (err : adjustment U p d u y t ≤ adj)
    (first : keptBill (U:=U) (q:=q) (nominal p d (marginal u) (marginal y)) ≥ merged)
    (paid : ∀ v i j, j ≠ i → matchFaces i j = 0 →
      remainingFee p d Clip.err (2^196) (marginal u) (marginal y) t v i j +
        credit v i j ≤ ShrincsGolfCandidate.CodeW.Paired.Line.price v i j)
    (bound : other ≤ outsideBill credit)
    (h : gross + adj - merged - other ≤ (z:ℚ)/2^320) :
    terms U q u y p d z t := by
  refine terms_from_faces hu lq hq valid hc ht hd le_rfl le_rfl ?_
  rw [mergedNominal,remaining,remaining_tape hu,outside_tape]
  exact combine_net (net_charge hu p d (marginal u) (marginal y))
    (outside_le _ credit paid) full err first bound h

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. The final paired stage contributes once for
-- each new ordered pair of leaves at an otherwise identical path.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset PathClip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local instance 10] Classical.propDecidable

variable {U q n d e c : ℕ} {t : ℚ}
abbrev Leaves := Fin 8 × Fin 8

def tail (i : Pth U) : Leaves := (takePath U i).2.2.2 5

def replaceLast (i : Pth U) (a : Leaves) : Pth U :=
  (takePath U).symm ((takePath U i).1, (takePath U i).2.1, (takePath U i).2.2.1,
    Function.update (takePath U i).2.2.2 5 a)

theorem tail_change (i : Pth U) (a : Leaves) : tail (replaceLast i a) = a := by
  simp only [tail,replaceLast,Equiv.apply_symm_apply,Function.update_self]

theorem back (i : Pth U) : replaceLast i (tail i) = i := by
  unfold replaceLast tail
  rw [Function.update_eq_self]
  exact (takePath U).symm_apply_apply i

theorem different (i : Pth U) (a : Leaves) : replaceLast i a = i ↔ a = tail i := by
  constructor
  · intro h
    exact (tail_change i a).symm.trans (congrArg tail h)
  rintro rfl
  exact back i

theorem outside (i : Pth U) (a : Leaves) : matchFaces i (replaceLast i a) = 0 := by
  simp [matchFaces,replaceLast,rootPair]

def gain (t : ℚ) (v : Visitors U q) (i j : Pth U) := price v i j - tapeCell t v i j

def credit (t : ℚ) (v : Visitors U q) (i j : Pth U) : ℚ :=
  if j = i then 0 else if replaceLast i (tail j) = j then gain t v i j else 0

theorem gain_nn (ht : 0 ≤ t) (v : Visitors U q) (i j : Pth U) : 0 ≤ gain t v i j := by
  apply sub_nonneg.mpr
  rw [← price_eq]
  refine umean_mono fun x => ?_
  unfold clipped PathClip.cap
  exact (min_le_left _ _).trans (mul_le_mul (min_le_right _ _) (min_le_right _ _)
    (le_min ht (xp_nn v j x)) (xp_nn v i x))

theorem paid (n e c : ℕ) (hd : 0 < d) (ht : 0 ≤ t) (m r : Fin 79 → ℕ)
    (v : Visitors U q) (i j : Pth U) :
    remainingFee n d e c m r t v i j + credit t v i j ≤ price v i j := by
  have E : remainingFee n d e c m r t v i j ≤ tapeCell t v i j := by
    refine umean_mono fun x => ?_
    have a := remaining_ok n e c hd m r v i x
    have b := remaining_ok n e c hd m r v j x
    exact damp_mono ht (xp_nn v i x) (xp_nn v j x) b.1 a.2 b.2
  have h := gain_nn ht v i j
  have H : credit t v i j ≤ gain t v i j := by unfold credit; split_ifs <;> first | exact h | exact le_rfl
  unfold gain at H
  exact (add_le_add E H).trans_eq (by ring)

theorem bins {κ : Type} [Fintype κ] [DecidableEq κ] (ht : 0 ≤ t)
    (v : Visitors U q) (i j : Pth U) (tag : TapeP q → κ) {z x y : κ → ℚ}
    (hz : ∀ k, z k ≤ bucket tag k (fun w => Xp v i w * Xp v j w))
    (hx : ∀ k, bucket tag k (Xp v i) ≤ x k) (hy : ∀ k, bucket tag k (Xp v j) ≤ y k) :
    ∑ k, saving t (z k) (x k) (y k) ≤ gain t v i j := by
  rw [gain, le_sub_iff_add_le, add_comm]
  exact price_credit ht v i j tag hz hx hy

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Partition the 63 off-diagonal final pairs
-- into 7 changing just the last leaf and 56 changing the previous one.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset PathClip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local instance 10] Classical.propDecidable
variable {U q : ℕ} {t : ℚ}

theorem reindex (i : Pth U) (f : Pth U → ℚ) :
    (∑ j, if j = i then 0 else (1-matchFaces i j) *
      (if j = i then 0 else if replaceLast i (tail j) = j then f j else 0)) =
    ∑ a : Leaves, if a = tail i then 0 else f (replaceLast i a) := by
  let G := fun j : Pth U => if j = i then 0 else (1-matchFaces i j) *
      (if j = i then 0 else if replaceLast i (tail j) = j then f j else 0)
  have own (j : Pth U) : (∑ a : Leaves, if replaceLast i a = j then G j else 0) = G j := by
    rw [sum_eq_single (tail j)]
    · by_cases h : replaceLast i (tail j) = j
      · exact if_pos h
      · simp [G,h]
    · intro a _ ha
      exact if_neg fun h => ha ((tail_change i a).symm.trans (congrArg tail h))
    · simp
  change (∑ j, G j) = _
  have swap : (∑ j, ∑ a : Leaves, if replaceLast i a = j then G j else 0) = ∑ j, G j :=
    sum_congr rfl fun j _ => own j
  rw [← swap,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [sum_ite_eq,mem_univ,if_true]
  unfold G
  rw [tail_change,outside]
  by_cases e : a = tail i
  · simp [e,back]
  · simp [e, different]

def finalSum (t : ℚ) (v : Visitors U q) (i : Pth U) :=
  ∑ b : Fin 8, if b = (tail i).2 then 0 else gain t v i (replaceLast i ((tail i).1,b))

def earlierSum (t : ℚ) (v : Visitors U q) (i : Pth U) :=
  ∑ a : Fin 8, if a = (tail i).1 then 0 else
    ∑ b : Fin 8, gain t v i (replaceLast i (a,b))

theorem leaf_total (t : ℚ) (v : Visitors U q) (i : Pth U) :
    (∑ j, if j = i then 0 else (1-matchFaces i j) * credit t v i j) =
    finalSum t v i + earlierSum t v i := by
  unfold credit
  rw [reindex,Fintype.sum_prod_type,earlierSum]
  rw [← add_sum_erase _ (fun a : Fin 8 => ∑ b : Fin 8,
    if (a,b) = tail i then 0 else gain t v i (replaceLast i (a,b))) (mem_univ (tail i).1)]
  rw [← add_sum_erase _ (fun a : Fin 8 => if a = (tail i).1 then 0 else
    ∑ b : Fin 8, gain t v i (replaceLast i (a,b))) (mem_univ (tail i).1)]
  simp only [if_true,zero_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold finalSum
    refine sum_congr rfl fun b _ => ?_
    by_cases h : b = (tail i).2
    · simp [h]
    · rw [if_neg h,if_neg (show ((tail i).1,b) ≠ tail i from fun e => h (congrArg Prod.snd e))]
  · refine sum_congr rfl fun a ha => ?_
    have h := (mem_erase.mp ha).1
    rw [if_neg h]
    refine sum_congr rfl fun b _ => ?_
    exact if_neg fun e => h (congrArg Prod.fst e)

def avgLeaf (f : Visitors U q → Pth U → ℚ) :=
  umean (Visitors U q) fun v => umean (Pth U) (f v)

theorem split_bill (t : ℚ) :
    outsideBill (U:=U) (q:=q) (credit t) =
    avgLeaf (U:=U) (q:=q) (finalSum t) + avgLeaf (U:=U) (q:=q) (earlierSum t) := by
  unfold outsideBill tally avgLeaf
  rw [← umean_add]
  refine umean_congr fun v => ?_
  rw [← umean_add]
  exact umean_congr (leaf_total t v)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. One-sided clipping with either orientation
-- selected per sample. Unrecorded samples retain the full product.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset PathClip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local instance 10] Classical.propDecidable
variable {U q : ℕ} {t : ℚ}

def diff (t x y : ℚ) := x*y - clipped t x y

theorem diff_nn (ht : 0 ≤ t) {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ diff t x y := by
  apply sub_nonneg.mpr
  unfold clipped PathClip.cap
  exact (min_le_left _ _).trans (mul_le_mul (min_le_right _ _) (min_le_right _ _)
    (le_min ht hy) hx)

theorem swap_diff (t x y : ℚ) : diff t x y = diff t y x := by
  unfold diff clipped PathClip.cap
  rw [mul_comm x y,mul_comm (min t x)]

theorem tape_diff (t : ℚ) (v : Visitors U q) (i j : Pth U) :
    umean (TapeP q) (fun w => diff t (Xp v i w) (Xp v j w)) = gain t v i j := by
  rw [gain,← price_eq]
  unfold joinPrice tapeCell diff umean
  rw [sum_sub_distrib,sub_div]

section
variable {A K : Type} [Fintype K] [DecidableEq K]

def orient (b : Bool) (x y : ℚ) := if b then y else x

theorem oriented (ht : 0 ≤ t) (s : Finset A) (tag : A → K) (p f g : A → ℚ)
    (swap : A → Bool) (hp : ∀ a ∈ s, 0 ≤ p a) (hf : ∀ a ∈ s, 0 ≤ f a)
    (hg : ∀ a ∈ s, 0 ≤ g a) {z x : K → ℚ}
    (hz : ∀ k, z k ≤ PathClip.moment (s.filter fun a => tag a = k) p (fun a => f a * g a))
    (hx : ∀ k, PathClip.moment (s.filter fun a => tag a = k) p
      (fun a => orient (swap a) (f a) (g a)) ≤ x k) :
    ∑ k, max (z k - t*x k) 0 ≤ PathClip.moment s p (fun a => diff t (f a) (g a)) := by
  let l a := orient (swap a) (f a) (g a)
  let r a := orient (swap a) (g a) (f a)
  have hl (a) (ha : a ∈ s) : 0 ≤ l a := by
    unfold l orient; split; exact hg a ha; exact hf a ha
  have hr (a) (ha : a ∈ s) : 0 ≤ r a := by
    unfold r orient; split; exact hf a ha; exact hg a ha
  have wl (a) : l a * r a = f a * g a := by
    unfold l r orient; split <;> first | rfl | exact mul_comm _ _
  have wr (a) : diff t (f a) (g a) = diff t (l a) (r a) := by
    unfold l r orient; split <;> first | rfl | exact swap_diff _ _ _
  let Y k := PathClip.moment (s.filter fun a => tag a = k) p r
  have H := credit_bins ht s tag p l r hp hl hr (j:=z) (x:=x) (y:=Y)
    (by simpa only [wl] using hz) hx (fun _ => le_rfl)
  have E : PathClip.moment s p (fun a => diff t (f a) (g a)) =
      PathClip.moment s p (fun a => l a * r a) - PathClip.paid t s p l r := by
    simp only [wr]
    simp only [PathClip.moment,diff,clipped,mul_sub,sum_sub_distrib,PathClip.paid]
  rw [E,le_sub_iff_add_le,add_comm]
  rw [le_sub_iff_add_le] at H
  refine (add_le_add le_rfl ?_).trans H
  exact sum_le_sum fun k _ => max_le_max
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (min_le_left (x k) (Y k)) ht) _) le_rfl
end

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Exact finite measure on the two disjoint
-- final-stage cases. Alternatives are summed, without a 1/64 factor.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset PathClip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local instance 10] Classical.propDecidable
variable {U q : ℕ} {t : ℚ}

abbrev Sample (U q : ℕ) := Visitors U q × Pth U × Leaves × TapeP q

def prob (s : Sample U q) :=
  scoreWeight (Visitors U q) s.1 * (scoreWeight (Pth U) s.2.1 * scoreWeight (TapeP q) s.2.2.2)

def left (s : Sample U q) := Xp s.1 s.2.1 s.2.2.2
def right (s : Sample U q) := Xp s.1 (replaceLast s.2.1 s.2.2.1) s.2.2.2
def net (t : ℚ) (s : Sample U q) := diff t (left s) (right s)

def keep (earlier : Bool) (i : Pth U) (a : Leaves) : Prop :=
  if earlier then a.1 ≠ (tail i).1 else a.1 = (tail i).1 ∧ a.2 ≠ (tail i).2

def scope (U q : ℕ) (earlier : Bool) : Finset (Sample U q) :=
  univ.filter fun s => keep earlier s.2.1 s.2.2.1

theorem expand (F : Sample U q → ℚ) :
    PathClip.moment univ prob F = avgLeaf (U:=U) (q:=q)
    (fun v i => ∑ a : Leaves, umean (TapeP q) (fun w => F (v,i,a,w))) := by
  unfold avgLeaf
  simp only [← uniform_moment,PathClip.moment,Fintype.sum_prod_type,prob,mul_sum,mul_assoc]

theorem restricted (earlier : Bool) (t : ℚ) :
    PathClip.moment (scope U q earlier) prob (net t) =
    avgLeaf (U:=U) (q:=q) (fun v i => ∑ a : Leaves,
      if keep earlier i a then gain t v i (replaceLast i a) else 0) := by
  let F := fun s : Sample U q => if keep earlier s.2.1 s.2.2.1 then net t s else 0
  have E : PathClip.moment (scope U q earlier) prob (net t) = PathClip.moment univ prob F := by
    simp only [PathClip.moment,scope,sum_filter,F,mul_ite,mul_zero]
  rw [E,expand]
  unfold avgLeaf
  refine umean_congr fun v => umean_congr fun i => sum_congr rfl fun a _ => ?_
  by_cases h : keep earlier i a
  · simp only [F,h,if_true,net,left,right]
    exact tape_diff _ _ _ _
  · simp only [F,h,if_false,umean_const]

theorem final_price (t : ℚ) :
    PathClip.moment (scope U q false) prob (net t) =
    avgLeaf (U:=U) (q:=q) (finalSum t) := by
  rw [restricted]
  unfold avgLeaf
  refine umean_congr fun v => umean_congr fun i => ?_
  dsimp only
  rw [Fintype.sum_prod_type,sum_eq_single (tail i).1]
  · unfold finalSum
    refine sum_congr rfl fun b _ => ?_
    by_cases h : b = (tail i).2 <;> simp [keep,h]
  · intro a _ ha
    simp [keep,ha]
  · simp

theorem earlier_price (t : ℚ) :
    PathClip.moment (scope U q true) prob (net t) =
    avgLeaf (U:=U) (q:=q) (earlierSum t) := by
  rw [restricted]
  unfold avgLeaf
  refine umean_congr fun v => umean_congr fun i => ?_
  dsimp only
  rw [Fintype.sum_prod_type,earlierSum]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a = (tail i).1 <;> simp [keep,h]

theorem bill (t : ℚ) :
    outsideBill (U:=U) (q:=q) (credit t) =
    PathClip.moment (scope U q false) prob (net t) + PathClip.moment (scope U q true) prob (net t) := by
  rw [final_price,earlier_price,split_bill]

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Each certified row has a selected finite
-- domain and an explicit upper allowance for its first moment.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset PathClip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local instance 10] Classical.propDecidable
variable {U q : ℕ} {t : ℚ} {earlier : Bool}

structure Rows (U q : ℕ) (earlier : Bool) where
  domain : Finset (Sample U q)
  inside : domain ⊆ scope U q earlier
  code : Sample U q → Fin 79
  swap : Sample U q → Bool
  second : Fin 79 → ℕ
  first : Fin 79 → ℕ
  err : ℕ
  lower : ∀ k, (second k : ℚ)/2^196 ≤ PathClip.moment (domain.filter fun s => code s = k)
    prob (fun s => left s * right s)
  upper : ∀ k, PathClip.moment (domain.filter fun s => code s = k)
    prob (fun s => orient (swap s) (left s) (right s)) ≤ ((first k : ℚ)+err)/2^196

def Rows.total (a : Rows U q earlier) (t : ℚ) :=
  ∑ k, max ((a.second k : ℚ)/2^196 - t*(((a.first k : ℚ)+a.err)/2^196)) 0

theorem Rows.bound (a : Rows U q earlier) (ht : 0 ≤ t) :
    a.total t ≤ PathClip.moment (scope U q earlier) prob (net t) := by
  have P (s : Sample U q) : 0 ≤ prob s := by unfold prob scoreWeight; positivity
  have L (s : Sample U q) : 0 ≤ left s := xp_nn _ _ _
  have R (s : Sample U q) : 0 ≤ right s := xp_nn _ _ _
  have HM := oriented ht a.domain a.code prob left right a.swap (fun s _ => P s)
    (fun s _ => L s) (fun s _ => R s) a.lower a.upper
  refine HM.trans ?_
  unfold PathClip.moment
  exact sum_le_sum_of_subset_of_nonneg a.inside fun s _ _ =>
    mul_nonneg (P s) (diff_nn ht (L s) (R s))

theorem lower_bill (ht : 0 ≤ t) (f : Rows U q false) (p : Rows U q true) :
    f.total t + p.total t ≤ outsideBill (U:=U) (q:=q) (credit t) := by
  rw [bill]
  exact add_le_add (f.bound ht) (p.bound ht)

theorem final_only (ht : 0 ≤ t) (f : Rows U q false) :
    f.total t ≤ outsideBill (U:=U) (q:=q) (credit t) := by
  rw [bill]
  refine (f.bound ht).trans (le_add_of_nonneg_right ?_)
  apply sum_nonneg
  intro s _
  exact mul_nonneg (by unfold prob scoreWeight; positivity) (diff_nn ht (xp_nn _ _ _) (xp_nn _ _ _))

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. The first twelve rounds have identical
-- inputs, owner states and rank factors under the last-pair change.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable
variable {U q : ℕ}

theorem first_twelve (i : Pth U) (a : Leaves) {r : ℕ} (hr : r < 12) :
    lf (replaceLast i a) r = lf i r := by
  refine Eq.trans (b := lf (replaceLast i (tail i)) r) ?_ (by rw [back])
  interval_cases r <;> rfl

theorem owner_eq (i : Pth U) (a : Leaves) {r : ℕ} (hr : r ≤ 12) :
    own (replaceLast i a) r = own i r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [own,own,first_twelve i a (by omega),ih (by omega)]

theorem same_state (v : Visitors U q) (i : Pth U) (a : Leaves)
    {r : ℕ} (hr : r ≤ 12) :
    Live.state v (replaceLast i a) r = Live.state v i r := by
  unfold Live.state
  rw [owner_eq i a hr]

theorem same_mx (v : Visitors U q) (i : Pth U) (a : Leaves)
    (j : Fin 6) (hj : j ≠ 5) : mx v (replaceLast i a) j = mx v i j := by
  have E := same_state v i a (r:=start j) (by unfold start; omega)
  funext x
  unfold mx testM
  rw [E]
  simp only [replaceLast,Equiv.apply_symm_apply,Function.update_of_ne hj]

def shared (v : Visitors U q) (i : Pth U) (w : TapeP q) :=
  ax v i w.1 * (bx v i w.2.1 * ∏ j ∈ univ.erase (5 : Fin 6), mx v i j (w.2.2.1 j))

def finalFactor (v : Visitors U q) (i : Pth U) (w : TapeP q) :=
  mx v i 5 (w.2.2.1 5) * zx v i w.2.2.2

theorem shared_eq (v : Visitors U q) (i : Pth U) (a : Leaves) (w : TapeP q) :
    shared v (replaceLast i a) w = shared v i w := by
  have A : ax v (replaceLast i a) = ax v i := by
    funext x
    unfold ax testA
    rw [same_state v i a (r:=0) (by decide)]
    simp only [replaceLast,Equiv.apply_symm_apply] <;> rfl
  have B : bx v (replaceLast i a) = bx v i := by
    funext x
    unfold bx testB
    rw [same_state v i a (r:=1) (by decide)]
    simp only [replaceLast,Equiv.apply_symm_apply] <;> rfl
  rw [shared,shared,A,B]
  congr 2
  exact prod_congr rfl fun j hj => congrFun (same_mx v i a j (mem_erase.mp hj).1) _

theorem factor (v : Visitors U q) (i : Pth U) (w : TapeP q) :
    Xp v i w = shared v i w * finalFactor v i w := by
  change ax v i w.1 * (bx v i w.2.1 * ((∏ j, mx v i j (w.2.2.1 j)) * zx v i w.2.2.2)) = _
  rw [← mul_prod_erase _ (fun j => mx v i j (w.2.2.1 j)) (mem_univ (5 : Fin 6)),shared,finalFactor]
  ring

theorem shared_product (v : Visitors U q) (i : Pth U) (a : Leaves) (w : TapeP q) :
    Xp v i w * Xp v (replaceLast i a) w =
      shared v i w ^ 2 * (finalFactor v i w * finalFactor v (replaceLast i a) w) := by
  rw [factor,factor,shared_eq]
  ring

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Use a single denominator for the granted
-- credit. The per-row integer division rounds the savings down.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local instance 10] Classical.propDecidable
variable {U q d n : ℕ} {t : ℚ} {earlier : Bool}

def units (n d e : ℕ) (u v : Fin 79 → ℕ) : ℕ :=
  (∑ k, (d * v k - n * (u k + e))) / d

theorem single {u v e : ℕ} (hd : 0 < d) (ht : t ≤ (n:ℚ)/d) :
    (↑(d*v - n*(u+e)) : ℚ)/d ≤
      max ((v:ℚ)/2^196 - t*(((u:ℚ)+e)/2^196)) 0 * 2^196 := by
  have hd' : 0 < (d:ℚ) := by exact_mod_cast hd
  by_cases h : n*(u+e) ≤ d*v
  · rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_mul,Nat.cast_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have p := mul_le_mul_of_nonneg_right ht (show 0 ≤ (u:ℚ)+e by positivity)
    rw [div_mul_eq_mul_div] at p
    rw [sub_div,mul_div_cancel_left₀ _ (ne_of_gt hd')]
    linarith only [p]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,zero_div]
    exact mul_nonneg (le_max_right _ _) (by positivity)

theorem Rows.refund (a : Rows U q earlier) (hd : 0 < d) (ht : t ≤ (n:ℚ)/d) :
    (units n d a.err a.first a.second : ℚ)/2^196 ≤ a.total t := by
  rw [div_le_iff₀ (by positivity : 0 < (2:ℚ)^196)]
  unfold units Rows.total
  have h := Nat.div_mul_le_self (∑ k, (d * a.second k - n * (a.first k + a.err))) d
  have H : (↑((∑ k, (d * a.second k - n * (a.first k + a.err))) / d) : ℚ) ≤
      (↑(∑ k, (d * a.second k - n * (a.first k + a.err))) : ℚ) / d := by
    rw [le_div_iff₀ (by positivity : 0 < (d:ℚ))]
    exact_mod_cast h
  refine H.trans ?_
  rw [Nat.cast_sum,sum_div,sum_mul]
  exact sum_le_sum fun k _ => single hd ht

theorem saved_bill (f : Rows U q false) (p : Rows U q true)
    (hd : 0 < d) (ht : 0 ≤ t) (h : t ≤ (n:ℚ)/d) :
    (↑(units n d f.err f.first f.second + units n d p.err p.first p.second) : ℚ)/2^196 ≤
      outsideBill (U:=U) (q:=q) (credit t) := by
  rw [Nat.cast_add,add_div]
  exact (add_le_add (f.refund hd h) (p.refund hd h)).trans (lower_bill ht f p)

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Other credits restricted to different
-- roots or first leaves cannot overlap either of the late cases.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Late
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local instance 10] Classical.propDecidable
variable {U q d n e c : ℕ} {t : ℚ}
abbrev Rate (U q : ℕ) := Visitors U q → Pth U → Pth U → ℚ
def plus (t : ℚ) (g : Rate U q) : Rate U q := fun v i j => credit t v i j + g v i j

theorem same_first {i j : Pth U} (h : replaceLast i (tail j) = j) :
    (takePath U i).2.1 = (takePath U j).2.1 := by
  have E := congrArg (fun p => (takePath U p).2.1) h
  simpa only [replaceLast,Equiv.apply_symm_apply] using E

theorem same_root {i j : Pth U} (h : replaceLast i (tail j) = j) : i.1 = j.1 :=
  show (replaceLast i (tail j)).1 = j.1 from congrArg Prod.fst h

theorem joined_paid (hd : 0 < d) (ht : 0 ≤ t) (u w : Fin 79 → ℕ)
    (g : Rate U q) (disjoint : ∀ v i j, i.1 = j.1 → (takePath U i).2.1 = (takePath U j).2.1 → g v i j ≤ 0)
    (paidG : ∀ v i j, j ≠ i → matchFaces i j = 0 →
      remainingFee n d e c u w t v i j + g v i j ≤ price v i j)
    (v : Visitors U q) (i j : Pth U) (hne : j ≠ i) (h : matchFaces i j = 0) :
    remainingFee n d e c u w t v i j + plus t g v i j ≤ price v i j := by
  by_cases a : replaceLast i (tail j) = j
  · rw [plus,← add_assoc]
    exact (add_le_of_nonpos_right (disjoint v i j (same_root a) (same_first a))).trans (paid n e c hd ht u w v i j)
  · simpa only [plus,credit,if_neg hne,if_neg a,zero_add] using paidG v i j hne h

theorem joined_sum (g : Rate U q) (t : ℚ) :
    outsideBill (plus t g) = outsideBill (U:=U) (q:=q) (credit t) + outsideBill g := by
  unfold outsideBill tally
  rw [← umean_add]
  refine umean_congr fun v => ?_
  rw [← umean_add]
  refine umean_congr fun i => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i <;> simp only [plus,h,if_true,if_false,mul_add,add_zero]

theorem joined_lower (f : Rows U q false) (p : Rows U q true)
    (hd : 0 < d) (ht : 0 ≤ t) (h : t ≤ (n:ℚ)/d)
    (g : Rate U q) (z : ℕ) (hg : (z:ℚ)/2^196 ≤ outsideBill g) :
    (↑(units n d f.err f.first f.second + units n d p.err p.first p.second + z) : ℚ)/2^196 ≤
      outsideBill (plus t g) := by
  rw [joined_sum,Nat.cast_add,add_div]
  exact add_le_add (saved_bill f p hd ht h) hg

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Late

-- 2026-12-18, Kasimir. Bound the exact correction on the
-- first moments by integer ceilings before applying the route cap.
namespace Pair54.Row.Live.Radix.PairedRows
open Flow Fold Stripe Finset ShrincsGolfCandidate.CodeW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {p d : ℕ} {t : ℚ}

def rounded (x y : ℕ) := (x+y-1)/y

theorem rounded_le (x : ℕ) (hd : 0 < d) :
    (x:ℚ)/d ≤ (rounded x d : ℚ) := by
  rw [div_le_iff₀ (by positivity : 0 < (d:ℚ))]
  have H := Nat.mod_add_div (x+d-1) d
  have B := Nat.mod_lt (x+d-1) hd
  have E : x ≤ rounded x d * d := by
    rw [mul_comm,rounded]
    omega
  exact_mod_cast E

def deltaUp (p d e u y : ℕ) : ℕ :=
  if y = 0 then 0 else rounded (min (y*d) (p*e) * (u+e)) (y*d)

theorem delta_up (hd : 0 < d) (p e u y : ℕ) :
    PathClip.paidDiff p d e y * ((u:ℚ)+e) ≤ (deltaUp p d e u y : ℚ) := by
  by_cases hz : y = 0
  · simp [PathClip.paidDiff,deltaUp,hz]
  have hy : 0 < y := Nat.pos_of_ne_zero hz
  have hy' : 0 < (y:ℚ)*d := by positivity
  have hn : (y:ℚ) ≠ 0 := by positivity
  rw [deltaUp,if_neg hz, PathClip.paidDiff,if_neg hn]
  refine le_trans ?_ (rounded_le _ (Nat.mul_pos hy hd))
  rw [Nat.cast_mul,Nat.cast_min,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,
    ← div_mul_eq_mul_div (min _ _) _ _, ← min_div_div_right hy'.le, div_self (ne_of_gt hy')]

def reserve (p d u y : ℕ) :=
  ∑ i : Fin 79, deltaUp p d Clip.err (marginal u i) (marginal y i)

def rowReserve (U p d u y : ℕ) :=
  rounded (p * (2*(U/2-1)*reserve p d u y)) d

theorem inflate {B : ℚ} (M R : ℕ) (hd : 0 < d) (ht : 0 ≤ t) (hp : t ≤ (p:ℚ)/d)
    (h : B ≤ (R:ℚ)/2^196) :
    t*(2*M*B) ≤ (rounded (p * (2*M*R)) d : ℚ)/2^196 := by
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ (2:ℚ)*M)) ht) ?_
  refine le_trans (mul_le_mul_of_nonneg_right hp (by positivity)) ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (rounded_le (p*(2*M*R)) hd)
    (by positivity : 0 ≤ (2:ℚ)^196))
  push_cast
  exact le_of_eq (by ring)

theorem adjustment_le (U u y : ℕ) (hd : 0 < d) (ht : 0 ≤ t) (hp : t ≤ (p:ℚ)/d) :
    adjustment U p d u y t ≤ (rowReserve U p d u y : ℚ)/2^196 := by
  have E : (∑ i : Fin 79, PathClip.paidDiff p d Clip.err (marginal y i) * upperFirst u i) ≤
      (reserve p d u y : ℚ)/2^196 := by
    rw [reserve,Nat.cast_sum,sum_div]
    refine sum_le_sum fun i _ => ?_
    rw [upperFirst,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (delta_up hd p Clip.err (marginal u i) (marginal y i)) (by positivity)
  unfold adjustment rowReserve
  exact inflate _ _ hd ht hp E

end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Six integers describe one price row.
-- Checking their size is distinct from supplying the moment witnesses.
namespace Pair54.Row.Live.Radix.PairedRows
open Flow Fold Stripe Finset ShrincsGolfCandidate.CodeW
open High.Cache.Paired.Face (Rules)
open ShrincsGolfCandidate.CodeW.Paired.Line
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
attribute [local instance 10] Classical.propDecidable

structure Bill where
  gross : ℕ
  adj : ℕ
  merged : ℕ
  rejoin : ℕ
  last : ℕ
  penult : ℕ

namespace Bill

variable {U q u y p d z : ℕ} [NeZero U] {t : ℚ}

def scaled (w : ℕ) := (w:ℚ)/2^196

def within (b : Bill) (z : ℕ) :=
  Nat.ble ((b.gross+b.adj)*2^124)
    (z + (b.merged+b.rejoin+b.last+b.penult)*2^124)

theorem fits (b : Bill) (h : b.within z = true) :
    scaled b.gross + scaled b.adj - scaled b.merged -
    scaled (b.last + b.penult + b.rejoin) ≤ (z:ℚ)/2^320 := by
  unfold within at h
  have H : ((b.gross:ℚ)+b.adj)*2^124 ≤
      z + ((b.merged:ℚ)+b.rejoin+b.last+b.penult)*2^124 := by
    exact_mod_cast (Nat.le_of_ble_eq_true h)
  simp only [scaled,Nat.cast_add]
  rw [← add_div, ← sub_div, ← sub_div,
    div_le_div_iff₀ (by positivity) (by positivity),
    show (2:ℚ)^320 = 2^124 * 2^196 by exact pow_add (2:ℚ) 124 196, ← mul_assoc]

  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simp only [sub_mul,add_mul] at H ⊢
  linarith only [H]

structure Parts (b : Bill) (U q u y p d : ℕ) [NeZero U] (t : ℚ) : Prop where
  full : products U q ≤ scaled b.gross
  first : scaled b.merged ≤ keptBill (U:=U) (q:=q) (nominal p d (marginal u) (marginal y))
  other : ∃ g : Late.Rate U q,
    (∀ v i j, i.1 = j.1 → (takePath U i).2.1 = (takePath U j).2.1 → g v i j ≤ 0) ∧
    (∀ v i j, j ≠ i → matchFaces i j = 0 →
      remainingFee p d Clip.err (2^196) (marginal u) (marginal y) t v i j +
        g v i j ≤ ShrincsGolfCandidate.CodeW.Paired.Line.price v i j) ∧
    scaled b.rejoin ≤ outsideBill g
  final : scaled b.last ≤ PathClip.moment (Late.scope U q false) Late.prob (Late.net t)
  earlier : scaled b.penult ≤ PathClip.moment (Late.scope U q true) Late.prob (Late.net t)

theorem covered (b : Bill) (hu : Lane.Route U) (lq : 2 ≤ q) (hq : q ≤ 28)
    {g : High.Cache.Paired.Face.Laws} (valid : Rules 1 g) (hc : Checked g U q u y)
    (ht : 0 ≤ t) (hd : 0 < d) (hp : t ≤ (p:ℚ)/d)
    (a : rowReserve U p d u y ≤ b.adj) (hz : b.within z = true)
    (w : b.Parts U q u y p d t) : terms U q u y p d z t := by
  obtain ⟨G,nonoverlap,paid,lower⟩ := w.other
  have E : adjustment U p d u y t ≤ scaled b.adj :=
    (adjustment_le U u y hd ht hp).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr a) (by positivity))
  have C : scaled (b.last + b.penult + b.rejoin) ≤ outsideBill (Late.plus t G) := by
    rw [Late.joined_sum,Late.bill]
    simpa only [scaled,Nat.cast_add,add_div] using
      add_le_add (add_le_add w.final w.earlier) lower
  exact terms_from_net hu lq hq valid hc ht hd
    (Late.plus t G) w.full E w.first
    (Late.joined_paid hd ht _ _ G nonoverlap paid) C (b.fits hz)

end Bill
end
end Pair54.Row.Live.Radix.PairedRows

-- 2026-12-18, Kasimir. Check all 72 integer charges and
-- rounding allowances before applying the path inequalities.

namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live.Radix.PairedRows
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan (readBoth)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

open Input Routes.Joint KeyW

def ledgerLines : List (List Pair54.Row.Live.Radix.PairedRows.Bill) :=
  [[⟨0xebfba4bd3ca7,0x242444,0x128a871e2e,0,0x1d7ea36e3b,0⟩,
    ⟨0x5807f9b1276a4,0x244f8e,0x7c7352bf84,0,0xa458e13e6e,0⟩,
    ⟨0x1033f53927b0,0x24575a,0x287c129e7a9,0,0x2e4b3f303a8,0⟩,
    ⟨0x3adcc6168a16,0x248c15,0xb047fe42488,0,0xb3480c51387,0⟩,
    ⟨0xc524b24e1a92,0x249fe9,0x29f31c3cfc40,0,0x26a825d74f75,0⟩,
    ⟨0x263cf32055e00,0x24add8,0x8fb242b18039,0,0x79a702319c1b,0⟩,
    ⟨0x6f05e2a651cec,0x24bbf7,0x1c38fd91b2bce,0,0x16310a1e941a4,0⟩,
    ⟨0x130c0e9720a69c,0x249cf4,0x528452f8e06e2,0,0x3cc4a9fcc6bcb,0⟩,
    ⟨0x31d26b0f9e13fc,0x24b38b,0xe2dad20eefca6,0,0x9d8b3aa4bd4a9,0⟩,
    ⟨0x7d0d27442b1cf6,0x24cf0a,0x24f3b477d7a4dc,0,0x1856cd4a93a8ea,0⟩,
    ⟨0x12e7c183b198276,0x24de5d,0x5be3a436809d3a,0,0x39af571841b7eb,0⟩,
    ⟨0x2bfb07baca5a730,0x24bf66,0xdb2aecd6255845,0,0x83af71b8544bcb,0⟩,
    ⟨0x63be2acc2867256,0x24dfff,0x1f78dec72688420,0,0x122a58dc2a90282,0⟩,
    ⟨0xdc3238044f6f53e,0x24c24f,0x45e7e9682fb95f4,0,0x26e2e76c72fcd06,0⟩,
    ⟨0x1da63255d8609817,0x24db32,0x9692166ad87c5f8,0,0x50f412fcf57efc9,0⟩,
    ⟨0x3e7917eb06d9d120,0x24c6ea,0x13b4f310aec6d004,0,0xa444ee67155e4df,0⟩,
    ⟨0x80fad2de20f3bbc6,0x24e0be,0x28364911c294ff05,0,0x1458dd469c2ab427,0⟩,
    ⟨0x105561962b26e485f,0x24ca8c,0x501c38ecf63d28b6,0,0x2773b10dc13443f8,0⟩,
    ⟨0x2087f24016b842ac5,0x24c2fc,0x9c1577dec2d43745,0,0x4af42763eac35266,0⟩,
    ⟨0x3fc71f2399e2153ea,0x249e8a,0x129ddcb6bfd4ac8c2,0,0x8bb8c2c14cb23fa9,0⟩,
    ⟨0x7b389f00f0836ddf3,0x24c3b0,0x22d85e927d5c005bd,0,0xffdc0b5d92f8344a,0⟩,
    ⟨0xead81c64f1a56da5e,0x24b7f4,0x400b70bb9ba037052,0,0x1ccc2176f7ea93b09,0⟩,
    ⟨0x1b9f67c523f16d8ec2,0x249731,0x73b727d2c965ef886,0,0x330c4476d721ab44f,0⟩,
    ⟨0x335ff7f24e1d244b89,0x2489a9,0xcdb984de565797167,0,0x59272bae823c2393d,0⟩],
   [⟨0x32411fd07600,0xd464f9,0x2387dcdd3,0,0x52860010e,0⟩,
    ⟨0x11651ad6d906a,0xd48ecd,0xdce7641a5,0,0x1c1c326b25,0⟩,
    ⟨0x322956d28fb,0xd58aea,0x43e33abd12,0,0x7c7aff4086,0⟩,
    ⟨0xab58a51b3bf,0xd6994b,0x11ab1370e7f,0,0x1db30100a9a,0⟩,
    ⟨0x21f7a9ebf80c,0xd6d05c,0x40e12bef53f,0,0x653c3819068,0⟩,
    ⟨0x648670c0a678,0xd71e3c,0xd7acb2e003c,0,0x13b4f052de72,0⟩,
    ⟨0x117ed4350c178,0xd771c0,0x294e9665c90c,0,0x38fd6d952ff1,0⟩,
    ⟨0x2e4658ef56478,0xd7be88,0x7639d8eaccd5,0,0x9ad2f5940c8e,0⟩,
    ⟨0x7517602cabdca,0xd80275,0x13f2fb748e0c1,0,0x18ea3c2315d7f,0⟩,
    ⟨0x11d00bae5821dd,0xd78ec2,0x333179b58dfdb,0,0x3d38888c08d62,0⟩,
    ⟨0x29e775d8749fe6,0xd7cc71,0x7da1ec46f0890,0,0x905a2a18dc309,0⟩,
    ⟨0x5f9f89889ea0b9,0xd81aa5,0x1284bbf8c2245e,0,0x14813e1366c01a,0⟩,
    ⟨0xd45d6c04c3db7d,0xd7c87e,0x2a24a650cb068d,0,0x2d16265d3025fd,0⟩,
    ⟨0x1cc13fa93b56a26,0xd7f1de,0x5cdbf7ba501809,0,0x6035e74dad4c35,0⟩,
    ⟨0x3ce84abbaf4d174,0xd79be6,0xc6ace8bf50326d,0,0xc7c52a2c0025ce,0⟩,
    ⟨0x7e63157627418f8,0xd72a21,0x19dc48f05ed3083,0,0x194888a269117cb,0⟩,
    ⟨0x10158bf2101e8c4b,0xd7779a,0x3489b4f27870f88,0,0x32078fca6c480cb,0⟩,
    ⟨0x202ee43bceddbdba,0xd70dfe,0x6850007f4d1908d,0,0x60e6e0789064d9f,0⟩,
    ⟨0x3f5f1468228154a4,0xd7728b,0xcabd85d16c3d09c,0,0xb7fed5b313688d1,0⟩,
    ⟨0x7af3b7c6c5c9b7a0,0xd6eebd,0x1824adec0c196769,0,0x156f3862ee610949,0⟩,
    ⟨0xeb488569f9593805,0xd6b165,0x2d279233583df124,0,0x2743d949370235cf,0⟩,
    ⟨0x1bc79c4212ace10f7,0xd634c3,0x52fe268f446e1893,0,0x46c463ffbc01ff2d,0⟩,
    ⟨0x33da0d35e8dccf3cf,0xd68358,0x960f6bd7b4ebd705,0,0x7d9ae816129d25e1,0⟩,
    ⟨0x5fb22b2be93c82007,0xd648af,0x10b2aeb1a7a6f4452,0,0xdbbd995d656444bc,0⟩],
   [⟨0xd72571df78c,0x4b51506,0,0,0xdcc81d5e,0⟩,
    ⟨0x4a29f4f29da0,0x4b97f42,0,0,0x4dc427b2f,0⟩,
    ⟨0x2ec9be8e712,0x4be0e7f,0,0,0x16183c5c11,0⟩,
    ⟨0xa00222c2ebc,0x4c04b57,0,0,0x563d17b2dd,0⟩,
    ⟨0x1f8d64ccd86e,0x4c45b4f,0,0,0x12bc0d0a9b5,0⟩,
    ⟨0x5c9348e9d25e,0x4c66415,0,0,0x3b61e6cbd8e,0⟩,
    ⟨0xff6eaa6cd911,0x4c7903d,0,0,0xae7ee984de7,0⟩,
    ⟨0x29d714b0015fa,0x4c8da42,0,0,0x1e11bb12e357,0⟩,
    ⟨0x68ed93de3b2c6,0x4ca165f,0,0,0x4e7f5852f3cf,0⟩,
    ⟨0xfd33530fc17d9,0x4c8df7a,0,0,0xc3673aefcd9a,0⟩,
    ⟨0x24eaa818921ceb,0x4ca1358,0,0,0x1d270dbc40b6b,0⟩,
    ⟨0x53895e7f96e610,0x4cb5191,0,0,0x4309921529d53,0⟩,
    ⟨0xb810165402874a,0x4c98859,0,0,0x95109d4a6cf65,0⟩,
    ⟨0x18bd62bc53f4709,0x4ca4591,0,0,0x14188f8c3df45e,0⟩,
    ⟨0x340daeaead45d87,0x4c94b7f,0,0,0x2a298d2b250cc3,0⟩,
    ⟨0x6b5eac6c61a4a92,0x4c9927b,0,0,0x563d4f622e76cb,0⟩,
    ⟨0xd975c5830eb0fee,0x4c82822,0,0,0xac50893b74d4bf,0⟩,
    ⟨0x1b112096104eb220,0x4c8c56f,0,0,0x150ec3c9ae9ec39,0⟩,
    ⟨0x35153cd6325cf49e,0x4c74ced,0,0,0x285a6e949de06c9,0⟩,
    ⟨0x66a6ab5a91b263b4,0x4c56705,0,0,0x4be46a1963c5c82,0⟩,
    ⟨0xc3e93d74f0541b65,0x4c6ba94,0,0,0x8c3f3cba372e903,0⟩,
    ⟨0x17155240eff4af91f,0x4c4609d,0,0,0xfef0c9bd87aa8ea,0⟩,
    ⟨0x2b06db1be0e1eb585,0x4c300d6,0,0,0x1c84ed0324fc8dbf,0⟩,
    ⟨0x4f5b4f464c5401790,0x4c18739,0,0,0x324e2dd34f0413e9,0⟩]]

def getBill (k q : ℕ) := (ledgerLines.getD k []).getD (q-5) ⟨0,0,0,0,0,0⟩

noncomputable def testLine (k q : ℕ) : Bool :=
  let U := Sheet.own k
  let w := readBoth U q
  let b := getBill k q
  Nat.ble (rowReserve U (WinH.numer k) (WinH.denom k) w.1 w.2) b.adj &&
    b.within (commonCaps k q)

noncomputable def testRoute (k : ℕ) := (List.range 24).all fun j => testLine k (j+5)

theorem owner16 : testRoute 0 = true := by decide +kernel
theorem owner32 : testRoute 1 = true := by decide +kernel
theorem owner64 : testRoute 2 = true := by decide +kernel

theorem certified (k q : ℕ) (hk : k < 3) (hl : 5 ≤ q) (hq : q ≤ 28) :
    rowReserve (Sheet.own k) (WinH.numer k) (WinH.denom k)
        (readBoth (Sheet.own k) q).1 (readBoth (Sheet.own k) q).2 ≤ (getBill k q).adj ∧
    (getBill k q).within (commonCaps k q) = true := by
  have H : testRoute k = true := by
    interval_cases k
    · exact owner16
    · exact owner32
    · exact owner64
  unfold testRoute at H
  have W := List.all_eq_true.mp H (q-5) (List.mem_range.mpr (by omega))
  change testLine k (q-5+5) = true at W
  rw [Nat.sub_add_cancel hl] at W
  unfold testLine at W
  exact ⟨Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp W).1, (Bool.and_eq_true_iff.mp W).2⟩


def Witnesses : Prop :=
  ∀ k < 3, ∀ [NeZero (Sheet.own k)], ∀ q, 5 ≤ q → q ≤ 28 →
    (getBill k q).Parts (Sheet.own k) q
      (readBoth (Sheet.own k) q).1
      (readBoth (Sheet.own k) q).2
      (WinH.numer k) (WinH.denom k) (threshold WinH.e k)

theorem from_rows (m : Measured readBoth) (w : Witnesses) :
    JointUpper readBoth commonCaps := by
  obtain ⟨g,laws,covers⟩ := m.evidence
  intro k hk inst q hl hq
  have E := WinH.rows k hk
  have B := certified k q hk hl hq
  exact (getBill k q).covered (classes hk) (by omega) hq laws.1
    (covers _ (classes hk) q hl hq) E.2.2.1.1 E.1 E.2.1 B.1 B.2 (w k hk q hl hq)

theorem route_coverage (m : Measured readBoth) (h : EndPrices) (w : Witnesses) :
    SignedCoverage := pooled_coverage m h (from_rows m w)

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch
