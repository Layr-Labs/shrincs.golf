-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.LiftMean
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.Weights
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.ExcursionCrown
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 5100000
set_option maxRecDepth 7200
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Interval
open A156.G2.Thinning A156.G2.Consumer A156.G2.Lift A156.C4Gates
open A156.G2.ClipBridge.Pop.LiftMean
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass
def seed : Nat:=2^112
def num (g : Owner) (q : Nat):=(B1.N-q)*g.slot
def den (s : Nat) (g : Owner) (q : Nat):=(q+1)*(s-g.slot)
def sweep (s : Nat) (g : Owner) (e : Nat) : Nat→ Nat × Nat
 | 0=>(seed,0)
 | q+1 =>
  let w:=sweep s g e q
  (w.1 * num g q / den s g q + e,w.2+w.1)
def coeff (s : Nat) (g : Owner) (e q : Nat):=(sweep s g e q).1
def part (s : Nat) (g : Owner) (e q : Nat):=(sweep s g e q).2
def lo (s : Nat) (g : Owner):=part s g 0 128
def hi (s : Nat) (g : Owner):=part s g 1 128 + coeff s g 1 127
theorem coeff_step (s : Nat) (g : Owner) (e q : Nat) :
  coeff s g e (q+1)=coeff s g e q * num g q / den s g q + e:=by
 rw [coeff,sweep]
 rfl
theorem part_step (s : Nat) (g : Owner) (e q : Nat) :
  part s g e (q+1)=part s g e q + coeff s g e q:=by
 rw [part,sweep]
 rfl
theorem seed_pos : (0 : Rat) < seed:=by decide +kernel
theorem den_pos {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) (q : Nat) : 0 < den s g q:=by
  have h : g.slot < B1.Y2:=by cases g <;> decide +kernel
  exact Nat.mul_pos (Nat.succ_pos _) (by omega)
theorem nn {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) (q : Nat) : 0 ≤ mass s g q:=by
  have p:=window (Nat.lt_of_lt_of_le numeric.1 hs) (Nat.le_trans (fits2 g) hs)
  exact C4.binomPMF_nonneg B1.N p.1 p.2 q
theorem unit {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) :
    total (mass s g) (B1.N+1)=1:=by
  have a:=Nat.lt_of_lt_of_le numeric.1 hs
  have hw:=Nat.le_trans (fits2 g) hs
  have u:=visitsQ_div_eq_sumRange_binomPMF s g.slot B1.N a hw (fun _ ↦ 1)
  have pow:=C4.rat_pow_pos (Rat.natCast_pos.mpr a) B1.N
  simp only [range_eq_total,Rat.mul_one,visitsQ_const,Rat.one_mul,Nat.sub_add_cancel hw] at u
  rw [Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt pow)] at u
  exact u.symm
theorem balance {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) {q : Nat} (h : q ≤ B1.N) :
    mass s g q * (num g q : Rat)=mass s g (q+1) * (den s g q : Rat):=by
  unfold num den
  simp only [Rat.natCast_mul,← Rat.mul_assoc]
  exact pmf_balance B1.N g.slot s q (Nat.lt_of_lt_of_le numeric.1 hs)
    (Nat.le_trans (fits2 g) hs) h
theorem low_step (s : Nat) (g : Owner) (q : Nat) :
  (coeff s g 0 (q+1) : Rat) * (den s g q : Rat) ≤
   (coeff s g 0 q : Rat) * (num g q : Rat):=by
 rw [← Rat.natCast_mul,← Rat.natCast_mul,coeff_step]
 exact Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self _ _)
theorem high_step {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) (q : Nat) :
    (coeff s g 1 q : Rat) * (num g q : Rat) ≤
      (coeff s g 1 (q+1) : Rat) * (den s g q : Rat):=by
  rw [← Rat.natCast_mul,← Rat.natCast_mul,coeff_step]
  rw [Nat.mul_comm _ (den s g q)]
  exact Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_mul_div_succ _ (den_pos hs g q)))
theorem advance {a b l u c d t x y z : Rat}
    (pd : 0 < d) (nt : 0 ≤ t) (nz : 0 ≤ z)
    (h : x*t=y*d) (hl : a*z ≤ c*x) (hu : c*x ≤ b*z)
    (down : l*d ≤ a*t) (up : b*t ≤ u*d) :
    l*z ≤ c*y∧c*y ≤ u*z:=by
  have mid : c*x*t=c*y*d:=by rw [Rat.mul_assoc,h,Rat.mul_assoc]
  constructor
  · apply Rat.le_of_mul_le_mul_right _ pd
    calc
      l*z*d=l*d*z:=by grind
      _ ≤ a*t*z:=Rat.mul_le_mul_of_nonneg_right down nz
      _=a*z*t:=by grind
      _ ≤ c*x*t:=Rat.mul_le_mul_of_nonneg_right hl nt
      _=c*y*d:=mid
  · apply Rat.le_of_mul_le_mul_right _ pd
    calc
      c*y*d=c*x*t:=mid.symm
      _ ≤ b*z*t:=Rat.mul_le_mul_of_nonneg_right hu nt
      _=b*t*z:=by grind
      _ ≤ u*d*z:=Rat.mul_le_mul_of_nonneg_right up nz
      _=u*z*d:=by grind
theorem bounds {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) (q : Nat) (hq : q ≤ B1.N+1) :
    (coeff s g 0 q : Rat)*mass s g 0 ≤ (seed : Rat)*mass s g q ∧
    (seed : Rat)*mass s g q ≤ (coeff s g 1 q : Rat)*mass s g 0:=by
  induction q with
  | zero=>exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ q ih =>
    obtain ⟨l,u⟩:=ih (by omega)
    exact advance (Rat.natCast_pos.mpr (den_pos hs g q)) Rat.natCast_nonneg (nn hs g 0)
      (balance hs g (by omega)) l u (low_step s g q) (high_step hs g q)
theorem prefix_bounds {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) (q : Nat) (hq : q ≤ B1.N+1) :
    (part s g 0 q : Rat)*mass s g 0 ≤ (seed : Rat)*total (mass s g) q ∧
    (seed : Rat)*total (mass s g) q ≤ (part s g 1 q : Rat)*mass s g 0:=by
  induction q with
  | zero =>
    change (0 : Rat)*_ ≤ (seed : Rat)*0∧(seed : Rat)*0 ≤ 0*_
    rw [Rat.zero_mul,Rat.mul_zero]
    exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ q ih =>
    obtain ⟨l,u⟩:=ih (by omega)
    obtain ⟨a,b⟩:=bounds hs g q (by omega)
    rw [total,Rat.mul_add,part_step,part_step,Rat.natCast_add,Rat.natCast_add,
      Rat.add_mul,Rat.add_mul]
    exact ⟨rat_add_le_add l a,rat_add_le_add u b⟩
theorem gap {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) {q : Nat} (h : 127 ≤ q) :
    (1+1) * num g q ≤ den s g q:=by
  have a : (1+1)*(B1.N*g.slot) ≤ 128*(B1.Y2-g.slot):=by cases g <;> decide +kernel
  apply Nat.le_trans _ (Nat.le_trans a _)
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  · exact Nat.mul_le_mul (show 128 ≤ q+1 by omega) (by omega)
theorem ratio_drop {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner)
    {q : Nat} (l : 127 ≤ q) (u : q ≤ B1.N) :
    ((1 : Rat)+1) * mass s g (q+1) ≤ 1 * mass s g q:=by
  have a:=Rat.natCast_le_natCast.mpr (gap hs g l)
  rw [Rat.natCast_mul,Rat.natCast_add,show ((1 : Nat) : Rat)=1 by rfl] at a
  have b:=Rat.mul_le_mul_of_nonneg_left a (nn hs g q)
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (den_pos hs g q))
  rw [Rat.one_mul,Rat.mul_assoc,← balance hs g u,← Rat.mul_assoc,
    Rat.mul_comm _ (mass s g q),Rat.mul_assoc]
  exact b
theorem remainder {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) :
    spanSum (mass s g) 128 (B1.N+1) ≤ mass s g 127:=by
  let m:=B1.N+1-128
  have t : 127+m=B1.N:=by
    unfold m
    have : 127 ≤ B1.N:=by decide
    omega
  have a:=ShortTail.running (mass s g) 1 127 m (fun q l u ↦ ratio_drop hs g l (by omega))
  rw [Rat.one_mul,Rat.one_mul] at a
  exact Rat.le_trans (below_sum (nn hs g _)) a
theorem normalizer {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) :
    (lo s g : Rat)*mass s g 0 ≤ seed∧(seed : Rat) ≤ (hi s g : Rat)*mass s g 0:=by
  have top : 128 ≤ B1.N+1:=by decide
  obtain ⟨l,u⟩:=prefix_bounds hs g 128 top
  have p:=prefix_le_one _ _ _ top (unit hs g) (nn hs g)
  have a:=Rat.mul_le_mul_of_nonneg_left p (Rat.le_of_lt seed_pos)
  rw [Rat.mul_one] at a
  refine ⟨Rat.le_trans l a,?_⟩
  have b:=(bounds hs g 127 (by omega)).2
  have rest:=Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (remainder hs g)
    (Rat.le_of_lt seed_pos)) b
  have z:=rat_add_le_add u rest
  rw [← Rat.mul_add,← Candidate.Scheme.A156.ClipMass.split top,unit hs g,
    Rat.mul_one,← Rat.add_mul,← Rat.natCast_add] at z
  exact z
theorem cancel {x a b t l h m : Rat} (p : 0 < t) (na : 0 ≤ a) (nb : 0 ≤ b)
    (nl : 0 ≤ l) (nh : 0 ≤ h)
    (low : l*x ≤ t) (up : t ≤ h*x) (first : a*x ≤ t*m) (last : t*m ≤ b*x) :
    a ≤ h*m∧l*m ≤ b:=by
  constructor
  · apply Rat.le_of_mul_le_mul_right _ p
    calc
      a*t ≤ a*(h*x):=Rat.mul_le_mul_of_nonneg_left up na
      _=h*(a*x):=by grind
      _ ≤ h*(t*m):=Rat.mul_le_mul_of_nonneg_left first nh
      _=h*m*t:=by grind
  · apply Rat.le_of_mul_le_mul_right _ p
    calc
      l*m*t=l*(t*m):=by grind
      _ ≤ l*(b*x):=Rat.mul_le_mul_of_nonneg_left last nl
      _=b*(l*x):=by grind
      _ ≤ b*t:=Rat.mul_le_mul_of_nonneg_left low nb
theorem atom {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) {q : Nat} (hq : q ≤ B1.N+1) :
    (coeff s g 0 q : Rat) ≤ (hi s g : Rat)*mass s g q ∧
    (lo s g : Rat)*mass s g q ≤ (coeff s g 1 q : Rat) :=
  cancel seed_pos Rat.natCast_nonneg Rat.natCast_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    (normalizer hs g).1 (normalizer hs g).2 (bounds hs g q hq).1 (bounds hs g q hq).2
theorem partial_sum {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) {q : Nat} (hq : q ≤ B1.N+1) :
    (part s g 0 q : Rat) ≤ (hi s g : Rat)*total (mass s g) q ∧
    (lo s g : Rat)*total (mass s g) q ≤ (part s g 1 q : Rat) :=
  cancel seed_pos Rat.natCast_nonneg Rat.natCast_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    (normalizer hs g).1 (normalizer hs g).2 (prefix_bounds hs g q hq).1
    (prefix_bounds hs g q hq).2
def rest (s : Nat) (g : Owner):=1 - total (mass s g) 28
def bottom (s : Nat) (g : Owner):=lo s g - part s g 1 28
def top (s : Nat) (g : Owner):=hi s g - part s g 0 28
theorem sub_lower {l a x : Rat} (h : l*x ≤ a) : l-a ≤ l*(1-x):=by grind
theorem sub_upper {h a x : Rat} (b : a ≤ h*x) : h*(1-x) ≤ h-a:=by grind
theorem leftover {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) :
    (bottom s g : Rat) ≤ (lo s g : Rat)*rest s g ∧
    (hi s g : Rat)*rest s g ≤ (top s g : Rat):=by
  have cut : 28 ≤ B1.N+1:=by decide
  have p:=prefix_le_one _ _ _ cut (unit hs g) (nn hs g)
  obtain ⟨l,u⟩:=partial_sum hs g cut
  have nnl : (0 : Rat) ≤ lo s g:=Rat.natCast_nonneg
  have h:=Rat.mul_le_mul_of_nonneg_left p (show (0 : Rat) ≤ hi s g from Rat.natCast_nonneg)
  rw [Rat.mul_one] at h
  have low:=Rat.natCast_le_natCast.mp (Rat.le_trans l h)
  rw [bottom,top,rest,cast_diff low]
  constructor
  · by_cases e : part s g 1 28 ≤ lo s g
    · rw [cast_diff e]
      exact sub_lower u
    · rw [Nat.sub_eq_zero_of_le (by omega),show ((0 : Nat) : Rat) = 0 by rfl]
      exact Rat.mul_nonneg nnl (by grind)
  exact sub_upper l
def subscale : Nat:=100000000
def capNum : Owner→ Nat
 | .u16=>129984161
 | .u32=>126720281
 | .u64=>122977720
def ratioBound (g : Owner) : Rat:=(capNum g : Rat) / (subscale : Rat)
def uniform : Rat:=129984161 / 100000000
theorem rates (g : Owner) :
  0 < subscale∧ratioBound g ≤ uniform∧0 < lo B1.Y2 g∧0 < hi B1.Y1 g ∧
  0 < hi B1.Y2 g∧0 < lo B1.Y1 g:=by
 cases g <;> decide +kernel
theorem atoms_test (g : Owner) (q : Fin 28) :
  subscale * coeff B1.Y2 g 1 q.val * hi B1.Y1 g ≤
   capNum g * coeff B1.Y1 g 0 q.val * lo B1.Y2 g:=by
 revert q
 cases g <;> decide +kernel
theorem rest_test (g : Owner) :
  subscale * top B1.Y2 g * lo B1.Y1 g ≤
   capNum g * bottom B1.Y1 g * hi B1.Y2 g:=by
 cases g <;> decide +kernel
theorem compare {d a b x y m : Nat} {u v : Rat}
    (pd : 0 < d) (px : 0 < x) (py : 0 < y) (hu : (x : Rat)*u ≤ a)
    (hv : (b : Rat) ≤ (y : Rat)*v) (h : d*a*y ≤ m*b*x) :
    u ≤ (m : Rat)/(d : Rat)*v:=by
  have p:=Rat.natCast_pos.mpr pd
  have xp:=Rat.natCast_pos.mpr px
  have yp:=Rat.natCast_pos.mpr py
  have c:=Rat.natCast_le_natCast.mpr h
  simp only [Rat.natCast_mul] at c
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.mul_assoc,Rat.mul_comm v,← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt p)]
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos xp yp)
  calc
    u*(d : Rat)*((x : Rat)*y)=(d : Rat)*(x*u)*y:=by grind
    _ ≤ (d : Rat)*a*y:=Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hu (Rat.le_of_lt p)) (Rat.le_of_lt yp)
    _ ≤ (m : Rat)*b*x:=c
    _ ≤ (m : Rat)*(y*v)*x:=Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hv Rat.natCast_nonneg) (Rat.le_of_lt xp)
    _=_:=by grind
theorem pointwise (g : Owner) {q : Nat} (h : q < 28) :
    mass B1.Y2 g q ≤ ratioBound g * mass B1.Y1 g q:=by
  have a : q ≤ B1.N+1:=Nat.le_trans (Nat.le_of_lt h) (by decide)
  obtain ⟨pd,_,px,py,_⟩:=rates g
  exact compare pd px py (atom (Nat.le_refl _) g a).2 (atom numeric.2.1 g a).1
    (atoms_test g ⟨q,h⟩)
theorem capped_tail (g : Owner) :
  rest B1.Y2 g ≤ ratioBound g * rest B1.Y1 g:=by
 obtain ⟨pd,_,_,_,px,py⟩:=rates g
 exact compare pd px py (leftover (Nat.le_refl _) g).2 (leftover numeric.2.1 g).1 (rest_test g)
theorem linear {p : Rat} {f b : Nat→ Rat} (n : Nat)
    (e : ∀ q,q < n→ f q ≤ p * b q) : total f n ≤ p * total b n:=by
  induction n with
  | zero=>rw [total,total,Rat.mul_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [total,total,Rat.mul_add]
    exact rat_add_le_add (ih (fun q h ↦ e q (by omega))) (e n (Nat.lt_succ_self _))
theorem plateau_eq {s : Nat} (hs : B1.Y2 ≤ s) (g : Owner) {f : Nat→ Rat}
    (h : ∀ q,28 ≤ q→ f q=f 28) :
    average s g.slot B1.N f =
      total (fun q ↦ mass s g q * f q) 28 + rest s g * f 28:=by
  rw [average,visitsQ_div_eq_sumRange_binomPMF _ _ _ (Nat.lt_of_lt_of_le numeric.1 hs)
    (Nat.le_trans (fits2 g) hs),range_eq_total]
  exact plateau (mass s g) f (by decide) (unit hs g) h
theorem capped (g : Owner) {f : Nat→ Rat} (positive : NonnegQ f)
    (h : ∀ q,28 ≤ q→ f q=f 28) :
    average B1.Y2 g.slot B1.N f ≤ ratioBound g * average B1.Y1 g.slot B1.N f:=by
  rw [plateau_eq (Nat.le_refl _) g h,plateau_eq numeric.2.1 g h,Rat.mul_add]
  apply rat_add_le_add
  · apply linear
    intro q hq
    rw [← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right (pointwise g hq) (positive q)
  rw [← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right (capped_tail g) (positive 28)
open A156.Deletion.Excess
theorem capped_row (g : Owner) :
  billAt B1.Y2 g (cappedRow g) ≤ ratioBound g * exactMean B1.Y1 g:=by
 have h : cappedRow g=directCapMean 28 (canonical g):=funext (split_mean g 28)
 have b:=capped g (directCapMean_nonneg 28 (canonical g))
  (fun _ w ↦ directCapMean_plateau 28 (canonical g) w)
 rw [← cap_at_first,billAt,billAt,h,← Rat.mul_assoc (ratioBound g),
  Rat.mul_comm (ratioBound g),Rat.mul_assoc]
 exact Rat.mul_le_mul_of_nonneg_left b (factor_nn g)
theorem by_owner (g : Owner) :
  cost B1.Y2 g ≤ ratioBound g * exactMean B1.Y1 g + infl 46 * exactTail B1.Y1 g:=by
 rw [separate,← tail_at_first]
 exact rat_add_le_add (capped_row g) (shift_bill g (nonneg 28 (canonical g))
  (degree (by decide) _))
theorem total_by_owner :
  second ≤ full (fun g ↦ ratioBound g * exactMean B1.Y1 g) +
   infl 46 * full (exactTail B1.Y1):=by
 rw [SharedRows.Variable.full_scale,← Weights.full_add]
 exact full_mono by_owner
theorem uniform_row :
  full (fun g ↦ ratioBound g * exactMean B1.Y1 g) ≤ uniform * full (exactMean B1.Y1):=by
 rw [SharedRows.Variable.full_scale]
 apply full_mono
 intro g
 exact Rat.mul_le_mul_of_nonneg_right (rates g).2.1
  (dominant rising_mean _ (Nat.le_refl _) g).1
theorem bound {m t : Rat} (a : Grid exactMean m) (b : Grid exactTail t) :
    second ≤ uniform*m + infl 46*t:=by
  apply Rat.le_trans total_by_owner
  exact rat_add_le_add (Rat.le_trans uniform_row
    (Rat.mul_le_mul_of_nonneg_left a (by decide +kernel)))
    (Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt (power_cancel 46).1))
def ceiling : Rat:=763/1000
theorem numerical :
  uniform * Frozen.capMean + infl 46 * Frozen.loss < ceiling ∧
   ceiling < A156.Deletion.Excess.ceiling:=by decide +kernel
theorem means (a : Grid exactMean Frozen.capMean) (b : Grid exactTail Frozen.loss) :
  LiftMean.Direct B1.Y1 base∧LiftMean.Direct B1.Y2 ceiling :=
 pair (pair_grid a b) (Rat.le_trans (bound a b) (Rat.le_of_lt numerical.1))
open A156.G2.ClipBridge.Pop.Weights
open A156.G2.ClipBridge.Pop.SharedRows
open A156.G2.ClipBridge.Pop.SharedRows.Variable
open A156.Deletion.Excess.Boundary
theorem from_counts {limit : Owner→ Nat} (a : meanTotal SharedRows.means ≤ meanAllowance)
    (b : FitsRows limit) : LiftMean.Direct B1.Y1 base∧LiftMean.Direct B1.Y2 ceiling:=by
  rw [means_eq] at a
  exact means (mean_grid _ Weights.mean_rows a) (Boundary.tail_grid b)
theorem upgrade {limit : Owner→ Nat} (l : Low) (h : FitsRows limit) :
    DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss ∧
      LiftMean.Direct B1.Y1 base∧LiftMean.Direct B1.Y2 ceiling :=
  ⟨(full_clip l h).1,from_counts l.1 h⟩
theorem needed {d a b x y m : Nat} {u v : Rat}
    (pd : 0 < d) (hu : (a : Rat) ≤ (x : Rat)*u) (hv : (y : Rat)*v ≤ b)
    (h : u ≤ (m : Rat)/(d : Rat)*v) : d*a*y ≤ m*b*x:=by
  have p:=Rat.natCast_pos.mpr pd
  have bnd:=Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p)
  rw [Rat.mul_assoc,Rat.mul_comm v,← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt p)] at bnd
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_mul]
  calc
    (d : Rat)*a*y ≤ (d : Rat)*(x*u)*y:=Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hu (Rat.le_of_lt p)) Rat.natCast_nonneg
    _=u*d*((x : Rat)*y):=by grind
    _ ≤ (m : Rat)*v*((x : Rat)*y):=Rat.mul_le_mul_of_nonneg_right bnd
      (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
    _=(m : Rat)*(y*v)*x:=by grind
    _ ≤ (m : Rat)*b*x:=Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left hv Rat.natCast_nonneg) Rat.natCast_nonneg
end A156.G2.ClipBridge.Pop.Interval
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Interval
open A156.G2.Consumer A156.G2.Thinning A156.C4Gates
open A156.G2.ClipBridge.Pop.Weights
open A156.G2.ClipBridge.Pop.SharedRows A156.G2.ClipBridge.Pop.SharedRows.Variable
open A156.Deletion.Excess.Boundary
def Outcome :=
 DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss ∧
  LiftMean.Direct B1.Y1 LiftMean.base∧LiftMean.Direct B1.Y2 (763/1000)
theorem supplied (m p : Table) (hm : First.Remaining localMean m)
  (hp : First.Remaining localPrice p)
  (bm : meanTotal (First.supply First.raw m) ≤ meanAllowance)
  (bp : marginTotal (First.supply First.charged p) ≤ marginAllowance)
  {limit : C4.Owner→ Nat} (h : FitsRows limit) : Outcome:=by
 have a :=
  Candidate.Scheme.Evo.Racdf4bb4fb7a37f192c5bbee36c73018ea39b93b40305f66fc13a7143f14940a
 have b:=a.2 m p hm hp bm bp
 have c:=A156.Deletion.Excess.Boundary.tail_grid h
 exact ⟨clip_from_grid ⟨b.1,b.2,c⟩,means b.1 c⟩
theorem via_previous (l : Low) (p : Best at74) : Outcome:=by
 have a:=LiftMean.downstream.1 at74 l p
 have z:=previous (fun _ ↦ by unfold at74; decide) p
 exact ⟨a.1,from_counts l.1 z⟩
theorem checked_bounds :
  (Low→ EnoughBudget at46 common from46→ Outcome) ∧
  (Low→ Best at74→ Outcome) ∧
  (∀ (m p : Table),First.Remaining localMean m→ First.Remaining localPrice p→
   meanTotal (First.supply First.raw m) ≤ meanAllowance→
   marginTotal (First.supply First.charged p) ≤ marginAllowance→
   FitsRows at74→ Outcome) ∧
  (meanTotal SharedRows.means ≤ meanAllowance→ FitsRows at74→
   LiftMean.Direct B1.Y1 LiftMean.base∧LiftMean.Direct B1.Y2 (763/1000)) :=
 ⟨fun l h ↦ upgrade l (just46 h),via_previous,fun m p hm hp bm bp h ↦
  supplied m p hm hp bm bp h,from_counts⟩
end A156.G2.ClipBridge.Pop.Interval
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop.Interval.Original
open A156.G2.Thinning A156.G2.Consumer A156.C4Gates
open A156.G2.ClipBridge.Pop.Weights
open A156.G2.ClipBridge.Pop.SharedRows A156.G2.ClipBridge.Pop.SharedRows.Variable
open A156.Deletion.Excess.Boundary
def Fields:=DirectMeanBoundAtFullN frozenBooks B1.Y1 (Frozen.capMean + Frozen.loss) ∧
 DirectMeanBoundAtFullN frozenBooks B1.Y2 (763/1000)
def Required:=DirectClipInputsAtFullN frozenBooks B1.Y1 Frozen.loss∧Fields
theorem export_fields (h : Outcome) : Required :=
 ⟨h.1,(LiftMean.Original.fields _ _).mp h.2.1,(LiftMean.Original.fields _ _).mp h.2.2⟩
theorem fixed_46 (m : meanTotal SharedRows.means ≤ meanAllowance)
  (p : marginTotal charges ≤ marginAllowance) (h : EnoughBudget at46 common from46) :
  Required :=
 export_fields (checked_bounds.1 ⟨m,p⟩ h)
theorem comparison :
  763/1000 < A156.Deletion.Excess.ceiling ∧
  A156.Deletion.Excess.ceiling < 1119/1000 ∧
  (1119/1000 : Rat) < Thin46.muWeak601 ∧
  Thin46.muWeak601 ≤ Repricing.coarseWeak:=by decide +kernel
end A156.G2.ClipBridge.Pop.Interval.Original
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
abbrev Digit:=Fin 4
abbrev Word:=Digit→ Nat
abbrev Book (n : Nat):=Fin n→ Word
def ordinary : Book 52:=fun x d =>
 if h : d.val < 3 then frozenBooks.triples x ⟨d.val,h⟩ else 0
def terminal : Book 78:=frozenBooks.terminal
inductive Role
 | active (pattern : Fin 8)
 | side (d : Fin 3)
 deriving DecidableEq
def idle : Role := .active 0
def footprint (last : Bool) (m : Fin 8) :=
 if last && m.val.testBit 2 then m.val + 8 else m.val
def covers (last : Bool) (r : Role) (d : Digit) : Prop :=
 match r with
 | .active m=>(footprint last m).testBit d.val
 | .side _=>False
def additional (r : Role) (x y : Word) : Prop :=
 match r with
 | .active _=>True
 | .side d=>x d.castSucc ≤ y d.castSucc
variable {q n : Nat}
def hit (last : Bool) (u : Fin q→ Role) (x : Word) (H : Fin q→ Word) (d : Digit) :=
 ∃ i,covers last (u i) d∧x d ≤ H i d
def checks (last : Bool) (u : Fin q→ Role) (Y N : List Digit)
  (x : Word) (H : Fin q→ Word) :=
 (∀ i,additional (u i) x (H i)) ∧
  (∀ d ∈ Y,hit last u x H d) ∧ ∀ d ∈ N,¬hit last u x H d
def shape : List Digit→ Nat
 | []=>0
 | d::l=>2^d.val ||| shape l
theorem shape_bit (l : List Digit) (i : Digit) :
  (shape l).testBit i.val=true ↔ i ∈ l:=by
 induction l with
 | nil=>simp [shape]
 | cons a l h =>
  rw [shape,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
   h,List.mem_cons,Fin.val_inj,eq_comm]
end
end A156.G2.ClipBridge.Pop.Brush
end
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
variable {q n : Nat} {A : Type}
def slots:=List.finRange 4
def below (m : Nat) (x y : Word) := ∀ d : Digit,m.testBit d.val→ y d < x d
def permitted (last : Bool) (x : Word) (l : List Digit) (r : Role) (y : Word) :=
 additional r x y ∧ ∀ d ∈ l,covers last r d→ y d < x d
theorem active (last : Bool) (x y : Word) (l : List Digit) (m : Fin 8) :
  permitted last x l (.active m) y ↔ below (footprint last m &&& shape l) x y:=by
 simp only [permitted,covers,additional,true_and,below,Nat.testBit_and,Bool.and_eq_true,
  shape_bit]
 grind
theorem quiet (last : Bool) (x y : Word) (l : List Digit) :
  permitted last x l idle y:=by
 rw [idle,active]
 have e : footprint last 0=0:=by cases last <;> rfl
 simp [e,below]
theorem side (last : Bool) (x y : Word) (l : List Digit) (d : Fin 3) :
   permitted last x l (.side d) y ↔ ¬below (2^d.val) x y:=by
 simp only [permitted,covers,additional,below,Nat.testBit_two_pow,decide_eq_true_eq]
 constructor
 · exact fun h b=>Nat.not_lt_of_ge h.1 (b d.castSucc rfl)
 · intro h
   refine ⟨Nat.le_of_not_lt fun g=>h ?_,by simp⟩
   rintro i a
   have v : i=d.castSucc:=Fin.ext a.symm
   rw [v]
   exact g
theorem no_hit (last : Bool) (u : Fin q→ Role) (x : Word) (H : Fin q→ Word)
  (l : List Digit) :
  checks last u [] l x H ↔ ∀ i,permitted last x l (u i) (H i):=by
 simp only [checks,permitted,hit]
 grind
end
end A156.G2.ClipBridge.Pop.Brush
end
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
variable {n : Nat} {A : Type}
def under (m : Nat) (x y : Word) :=
 slots.all fun d => !(m.testBit d.val) || decide (y d < x d)
theorem under_iff (m : Nat) (x y : Word) : under m x y ↔ below m x y:=by
 simp only [under,slots,List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,
  decide_eq_true_eq,below]
 grind
def total (l : List A) (f : A→ Nat):=(l.map f).sum
def count (l : List A) (f : A→ Bool):=total l (fun x=>if f x then 1 else 0)
def column (R : Book n) (t : Fin n) (m : Nat) :=
 count (List.finRange n) (fun i=>under m (R t) (R i))
theorem cast_sum (l : List A) (f : A→ Nat) :
  (total l f : Rat)=ratSum (l.map fun i=>(f i : Rat)):=by
 induction l with
 | nil=>rfl
 | cons a l ih =>
  simp only [total,List.map_cons,List.sum_cons,Rat.natCast_add,C4.ratSum] at ih ⊢
  rw [ih]
theorem averaged (hn : 0 < n) (f : Fin n→ Rat) (c : Fin n→ Nat)
  (D : Rat) (h : ∀ i,D*f i=(c i : Rat)) :
  (n : Rat) * D * (uniform n hn).run f=(total (List.finRange n) c : Rat):=by
 have e : (n : Rat) * (uniform n hn).run f=ratSum ((List.finRange n).map f):=by
  simp only [uniform,← Rat.mul_assoc,
   Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hn)),Rat.one_mul]
 rw [Rat.mul_comm _ D,Rat.mul_assoc,e,← C4.ratSum_map_mul_left,cast_sum]
 simp only [h]
theorem column_prob (hn : 0 < n) (R : Book n) (t : Fin n) (m : Nat) :
  (n : Rat) * (uniform n hn).prob (fun i=>below m (R t) (R i)) =
   (column R t m : Rat):=by
 have h (i : Fin n) : 1 * ind (below m (R t) (R i)) =
   ((if under m (R t) (R i) then 1 else 0 : Nat) : Rat):=by
  simp only [under_iff,ind,Rat.one_mul]
  split <;> rfl
 have e:=averaged hn _ _ _ h
 rw [Rat.mul_one] at e
 exact e
end
end A156.G2.ClipBridge.Pop.Brush
end
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
variable {n : Nat} {A : Type}
theorem less {D f : Rat} {x y : Nat} (h : D=(x : Rat)) (a : D=f + (y : Rat))
    (b : 0 ≤ f) : f=((x-y : Nat) : Rat):=by
  have v : y ≤ x:=by
    apply Rat.natCast_le_natCast.mp
    grind
  have e : ((x-y : Nat) : Rat) + (y : Rat)=(x : Rat):=by
    rw [← Rat.natCast_add,Nat.sub_add_cancel v]
  grind
theorem dual (mu : Mean A) (P : A→ Prop) :
  1=mu.prob (fun x => ¬P x) + mu.prob P:=by
 rw [Mean.prob,Mean.prob,← Mean.add,← mu.const 1]
 apply Mean.cong
 intro x
 by_cases w : P x <;> simp [w,ind,Rat.zero_add,Rat.add_zero]
theorem against (hn : 0 < n) (R : Book n) (t : Fin n) (m : Nat) :
  (n : Rat) * (uniform n hn).prob (fun i => ¬below m (R t) (R i)) =
   ((n-column R t m : Nat) : Rat):=by
 apply less (D:=(n : Rat)) rfl _ (Rat.mul_nonneg Rat.natCast_nonneg (Mean.nonneg _ _))
 rw [← column_prob hn,← Rat.mul_add,← dual,Rat.mul_one]
def load : Role→ Nat
 | .active p=>if p.val=0 then 0 else 1
 | .side _=>1
def portion (last : Bool) (n : Nat) (row : Nat→ Nat) (E : Nat) : Role→ Nat
 | .active p=>if p.val=0 then 1 else row (footprint last p &&& E)
 | .side d=>n - row (2^d.val)
theorem single (hn : 0 < n) (R : Book n) (t : Fin n) (last : Bool) (r : Role)
   (l : List Digit) :
   ((n^load r : Nat) : Rat) *
       (uniform n hn).prob (fun i=>permitted last (R t) l r (R i)) =
     (portion last n (column R t) (shape l) r : Rat):=by
 cases r with
 | active p =>
   by_cases z : p.val=0
   · have b : p=0:=Fin.ext z
     subst p
     have k (i : Fin n) : permitted last (R t) l (.active 0) (R i):=quiet _ _ _ _
     simp [load,portion,Mean.prob,k,ind,Mean.const]
   · simp only [active,portion,z,if_false,load,Nat.pow_one]
     exact column_prob hn _ _ _
 | side d =>
   simp only [load,Nat.pow_one,side,portion]
   exact against hn _ _ _
end
end A156.G2.ClipBridge.Pop.Brush
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
abbrev Profile:=Role→ Nat
def tags : List Role :=
 [.active 1,.active 2,.active 3,.active 4,.active 5,.active 6,.active 7,
  .side 0,.side 1,.side 2]
def weight (w : Profile):=total tags w
def value (f w : Profile) : List Role→ Nat
 | []=>1
 | r::l=>f r ^ w r * value f w l
def bump (w : Profile) (r : Role) : Profile :=
 fun t=>if t=r then w t + 1 else w t
def records : (q : Nat)→ (Fin q→ Role)→ Profile
 | 0,_=>fun _=>0
 | q+1,u=>bump (records q (fun i=>u i.succ)) (u 0)
theorem known (r : Role) : r ∈ tags∨r=idle:=by
 cases r with
 | active m =>
  have a : ∀ j : Fin 8,Role.active j ∈ tags∨Role.active j=idle:=by decide +kernel
  exact a m
 | side d =>
  have a : ∀ i : Fin 3,Role.side i ∈ tags:=by decide +kernel
  exact Or.inl (a d)
theorem simple : tags.Nodup:=by decide +kernel
theorem missed {r : Role} (l : List Role) (h : r ∉ l) (w : Profile) :
    total l (bump w r)=total l w ∧ ∀ f,value f (bump w r) l=value f w l:=by
  induction l with
  | nil=>exact ⟨rfl,fun _=>rfl⟩
  | cons a l ih =>
    have ne : a ≠ r:=by simp at h; exact Ne.symm h.1
    obtain ⟨u,v⟩:=ih (by simp at h; exact h.2)
    have e : bump w r a=w a:=by simp [bump,ne]
    unfold total at *
    simp only [List.map_cons,List.sum_cons,value,e,u,v,forall_const,and_self]
theorem found {r : Role} (l : List Role) (h : r ∈ l) (v : l.Nodup) (w : Profile) :
    total l (bump w r)=1+total l w ∧
    ∀ f,value f (bump w r) l=f r * value f w l:=by
  induction l with
  | nil=>simp at h
  | cons a l ih =>
    obtain ⟨b,c⟩:=List.nodup_cons.mp v
    rcases List.mem_cons.mp h with e|e
    · subst r
      obtain ⟨y,z⟩:=missed l b w
      have d : bump w a a=w a+1:=by simp [bump]
      unfold total at *
      simp only [List.map_cons,List.sum_cons,value,d,y,z,Nat.pow_succ',Nat.mul_assoc]
      simp [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
    · have ne : a ≠ r:=fun u=>b (u.symm ▸ e)
      have d : bump w r a=w a:=by simp [bump,ne]
      obtain ⟨y,z⟩:=ih e c
      unfold total at *
      simp only [List.map_cons,List.sum_cons,value,d,y,z,Nat.add_left_comm,
        Nat.mul_left_comm]
      simp
end
end A156.G2.ClipBridge.Pop.Brush
end
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
variable {q n : Nat}
theorem advance (r : Role) (w f : Profile) (k : f idle=1) :
   weight (bump w r)=load r + weight w ∧
     value f (bump w r) tags=f r * value f w tags:=by
 rcases known r with h|h
 · have e : load r=1:=by
     have d : r ≠ idle:=fun z=>(by decide +kernel : idle ∉ tags) (z ▸ h)
     cases r with
     | side=>rfl
     | active p =>
       have u : p.val ≠ 0:=fun z=>d (congrArg Role.active (Fin.ext z))
       simp [load,u]
   rw [e]
   exact ⟨(found tags h simple w).1,(found tags h simple w).2 f⟩
 · subst r
   have a:=missed tags (by decide +kernel : idle ∉ tags) w
   rw [show load idle=0 from rfl,k,Nat.zero_add,Nat.one_mul]
   exact ⟨a.1,a.2 f⟩
theorem all_zero (f : Profile) (l : List Role) : value f (fun _=>0) l=1:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>rw [value,Nat.pow_zero,Nat.one_mul,ih]
theorem aggregate (u : Fin q→ Role) (f : Profile) (k : f idle=1) (F : Role→ Rat)
  (h : ∀ r,((n^load r : Nat) : Rat) * F r=(f r : Rat)) :
  ((n^weight (records q u) : Nat) : Rat) * product q (fun i=>F (u i)) =
   (value f (records q u) tags : Rat):=by
 induction q with
 | zero =>
  rw [records,all_zero,show weight (fun _=>0)=0 by rfl,product,Nat.pow_zero,Rat.mul_one]
 | succ q ih =>
  let t:=fun i : Fin q=>u i.succ
  obtain ⟨a,b⟩:=advance (u 0) (records q t) f k
  rw [show records (q+1) u=bump (records q t) (u 0) from rfl,a,b,
   Nat.pow_add,Rat.natCast_mul,Rat.natCast_mul,product,← h,← ih t]
  rw [Rat.mul_assoc,← Rat.mul_assoc (((n^weight (records q t)) : Nat) : Rat),
   Rat.mul_comm (((n^weight (records q t)) : Nat) : Rat),Rat.mul_assoc,Rat.mul_assoc]
end
end A156.G2.ClipBridge.Pop.Brush
end
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
variable {n q : Nat}
def oneRow (last : Bool) (n : Nat) (w : Profile) (mask : Nat) (row : Nat→ Nat) :=
 value (portion last n row mask) w tags
theorem oneRow_eq (hn : 0 < n) (R : Book n) (t : Fin n) (last : Bool)
  (u : Fin q→ Role) (l : List Digit) :
  ((n^weight (records q u) : Nat) : Rat) *
    ((uniform n hn).iid q).prob (fun y=>checks last u [] l (R t) (fun i=>R (y i))) =
   (oneRow last n (records q u) (shape l) (column R t) : Rat):=by
 have e : (fun y : Fin q→ Fin n=>checks last u [] l (R t) (fun i=>R (y i))) =
   fun y => ∀ i,permitted last (R t) l (u i) (R (y i)) :=
  funext fun _=>propext (no_hit _ _ _ _ _)
 rw [e,each (uniform n hn) q (fun i v=>permitted last (R t) l (u i) (R v))]
 exact aggregate u (portion last n (column R t) (shape l)) rfl _
  (fun r=>single hn R t last r l)
def chance (hn : 0 < n) (R : Book n) (last : Bool) (u : Fin q→ Role)
  (Y N : List Digit) :=
 (uniform n hn).run fun t =>
  ((uniform n hn).iid q).prob (fun y=>checks last u Y N (R t) (fun i=>R (y i)))
def first (R : Book n) (last : Bool) (w : Profile) (E : List Digit) :=
 total (List.finRange n) (fun t=>oneRow last n w (shape E) (column R t))
theorem first_eq (hn : 0 < n) (R : Book n) (last : Bool)
  (u : Fin q→ Role) (l : List Digit) :
  ((n^(weight (records q u)+1) : Nat) : Rat) * chance hn R last u [] l =
   (first R last (records q u) l : Rat):=by
 rw [Nat.pow_succ',Rat.natCast_mul]
 exact averaged hn _ _ _ (fun t=>oneRow_eq hn R t last u l)
end
end A156.G2.ClipBridge.Pop.Brush
end
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
variable {n q : Nat} {A : Type}
theorem rearrange (F : List Digit→ List Digit→ A→ Prop)
   (d : Digit) (L E : List Digit) (h : ∀ a,F L E a ↔
     F (d::L) E a∨F L (d::E) a)
   (z : ∀ a,F (d::L) E a→ ¬F L (d::E) a) (mu : Mean A) :
   mu.prob (F L E)=mu.prob (F (d::L) E) + mu.prob (F L (d::E)):=by
 simp only [Mean.prob,← Mean.add]
 apply Mean.cong
 intro a
 rw [h]
 by_cases k : F (d::L) E a
 · simp [ind,k,z a k,Rat.add_zero]
 · simp [ind,k,Rat.zero_add]
theorem cut (hn : 0 < n) (R : Book n) (last : Bool) (u : Fin q→ Role)
   (d : Digit) (L E : List Digit) :
   chance hn R last u L E=chance hn R last u (d::L) E +
     chance hn R last u L (d::E):=by
 simp only [chance,← Mean.add]
 apply Mean.cong
 intro x
 let F:=fun a b (y : Fin q→ Fin n)=>checks last u a b (R x) (fun i=>R (y i))
 apply rearrange F
 · intro y
   simp only [F,checks,List.forall_mem_cons]
   grind
 · intro y
   simp only [F,checks,List.forall_mem_cons]
   grind
def subtract (f : List Digit→ Nat) : List Digit→ List Digit→ Nat
 | [],e=>f e
 | d::l,e=>subtract f l e - subtract f l (d::e)
def tally (R : Book n) (last : Bool) (w : Profile):=subtract (first R last w)
theorem chance_nn (hn : 0 < n) (R : Book n) (last : Bool) (u : Fin q→ Role)
  (L E : List Digit) : 0 ≤ chance hn R last u L E:=by
 rw [← (uniform n hn).const 0]
 exact Mean.mono _ fun _=>Mean.nonneg _ _
theorem fraction (hn : 0 < n) (R : Book n) (last : Bool) (u : Fin q→ Role)
  (L E : List Digit) :
  ((n^(weight (records q u)+1) : Nat) : Rat) * chance hn R last u L E =
   (tally R last (records q u) L E : Rat):=by
 unfold tally
 induction L generalizing E with
 | nil=>exact first_eq hn R last u E
 | cons d l ih =>
  rw [subtract]
  apply less (D:=((n^(weight (records q u)+1) : Nat) : Rat)*chance hn R last u l E)
   (ih E) _ (Rat.mul_nonneg Rat.natCast_nonneg (chance_nn _ _ _ _ _ _))
  rw [cut hn R last u d l E,Rat.mul_add,ih (d::E)]
end
end A156.G2.ClipBridge.Pop.Brush
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
def polynomial (a b c d : Bool) :=
 (if a then 257 else 1) * (if b then 65537 else 1) *
  (if c then 4294967297 else 1) * (if d then 0x10000000000000001 else 1)
def sample (x y : Word) :=
 polynomial (decide (y 0 < x 0)) (decide (y 1 < x 1))
  (decide (y 2 < x 2)) (decide (y 3 < x 3))
def digit (x m : Nat):=x / 256^m % 256
def matchFour (m : Nat) (a b c d : Bool) :=
 (!(m.testBit 0) || a) && (!(m.testBit 1) || b) &&
  (!(m.testBit 2) || c) && (!(m.testBit 3) || d)
theorem bits : ∀ (a b c d : Bool) (m : Fin 16),
  digit (polynomial a b c d) m.val=if matchFour m.val a b c d then 1 else 0:=by
 decide +kernel
theorem match_iff (x y : Word) (m : Nat) : under m x y =
  matchFour m (decide (y 0 < x 0)) (decide (y 1 < x 1))
   (decide (y 2 < x 2)) (decide (y 3 < x 3)):=by
 have h : slots=[0,1,2,3]:=by decide
 rw [under,h,matchFour]
 simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]
 rfl
theorem entry (x y : Word) (m : Nat) (h : m < 16) :
  digit (sample x y) m=if under m x y then 1 else 0:=by
 rw [match_iff]
 exact bits _ _ _ _ ⟨m,h⟩
end
end A156.G2.ClipBridge.Pop.Brush
end
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
def collect : Nat→ (Nat→ Nat)→ Nat
 | 0,_=>0
 | l+1,f=>f 0 + 256*collect l (fun i=>f (i+1))
theorem poly_eq : ∀ a b c d : Bool,polynomial a b c d =
  collect 16 (fun m=>if matchFour m a b c d then 1 else 0):=by
 decide +kernel
theorem encode_sample (x y : Word) : sample x y =
  collect 16 (fun m=>if under m x y then 1 else 0):=by
 simp only [match_iff]
 exact poly_eq _ _ _ _
theorem collect_add (l : Nat) (f g : Nat→ Nat) :
  collect l (fun m=>f m + g m)=collect l f + collect l g:=by
 induction l generalizing f g with
 | zero=>rfl
 | succ l ih =>
  rw [collect,collect,collect,ih (fun m=>f (m+1)) (fun m=>g (m+1))]
  omega
theorem collect_zero (l : Nat) : collect l (fun _=>0)=0:=by
 induction l with
 | zero=>rfl
 | succ l ih=>simp [collect,ih]
theorem decode {l : Nat} (f : Nat→ Nat) (h : ∀ m,f m < 256) (i : Nat) (v : i < l) :
    digit (collect l f) i=f i:=by
  unfold digit
  induction l generalizing f i with
  | zero=>omega
  | succ l ih =>
    cases i with
    | zero=>rw [collect,Nat.pow_zero,Nat.div_one,Sampling.takeLow (h 0)]
    | succ i =>
      rw [collect,Nat.pow_succ',← Nat.div_div_eq_div_mul,Sampling.takeHigh (h 0)]
      exact ih (fun m=>f (m+1)) (fun _=>h _) i (by omega)
end
end A156.G2.ClipBridge.Pop.Brush
end
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
variable {n : Nat}
def row (R : Book n) (x : Fin n) :=
 total (List.finRange n) fun y=>sample (R x) (R y)
def sheet (R : Book n):=(List.finRange n).map (row R)
theorem row_collect (R : Book n) (x : Fin n) :
  row R x=collect 16 (column R x):=by
 have a (l : List (Fin n)) :
   total l (fun y=>sample (R x) (R y)) =
    collect 16 (fun m=>count l (fun y=>under m (R x) (R y))):=by
  induction l with
  | nil=>exact (collect_zero 16).symm
  | cons y l ih =>
   unfold count total at *
   simp only [List.map_cons,List.sum_cons]
   rw [ih,encode_sample]
   exact (collect_add 16 (fun m=>if under m (R x) (R y) then 1 else 0)
    (fun m=>(l.map (fun v=>if under m (R x) (R v) then 1 else 0)).sum)).symm
 exact a (List.finRange n)
theorem row_limit (R : Book n) (x : Fin n) (m : Nat) : column R x m ≤ n:=by
 have a (l : List (Fin n)) :
   count l (fun y=>under m (R x) (R y)) ≤ l.length:=by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons y l ih =>
   unfold count total at *
   rw [List.map_cons,List.sum_cons,List.length_cons]
   split <;> omega
 have h:=a (List.finRange n)
 rw [List.length_finRange] at h
 exact h
theorem column_eq (R : Book n) (h : n < 256) (x : Fin n) (m : Nat) (s : m < 16) :
  digit (row R x) m=column R x m:=by
 rw [row_collect,decode _ (fun i=>Nat.lt_of_le_of_lt (row_limit R x i) h) m s]
end
end A156.G2.ClipBridge.Pop.Brush
end
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
variable {n : Nat}
def sumColumn (s : List Nat) (last : Bool) (n : Nat) (w : Profile) (m : Nat) :=
 total s fun t=>oneRow last n w m (digit t)
def lookup (s : List Nat) (last : Bool) (n : Nat) (w : Profile) :=
 subtract (fun e=>sumColumn s last n w (shape e))
theorem below_limit (last : Bool) (p : Fin 8) : footprint last p < 16:=by
 unfold footprint
 split <;> omega
theorem portions (R : Book n) (hn : n < 256) (x : Fin n) (last : Bool) (m : Nat) :
  portion last n (digit (row R x)) m=portion last n (column R x) m:=by
 funext r
 cases r with
 | active p =>
  have t:=Nat.lt_of_le_of_lt (Nat.and_le_left (m:=m)) (below_limit last p)
  rw [portion,portion,column_eq R hn x _ t]
 | side d =>
  have t : 2^d.val < 16 :=
   Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) (show d.val ≤ 2 by omega)) (by decide)
  rw [portion,portion,column_eq R hn x _ t]
theorem lookup_eq (R : Book n) (hn : n < 256) (last : Bool) (w : Profile)
  (s : List Nat) (h : sheet R=s) :
  tally R last w=lookup s last n w:=by
 subst s
 unfold lookup tally
 apply congrArg subtract
 funext e
 simp only [first,sumColumn,total,sheet,List.map_map,Function.comp_def,oneRow,portions R hn]
end
end A156.G2.ClipBridge.Pop.Brush
end
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
def word52 : List Nat:=[
  0x7003200080034,0xd002f00110034,
  4785259289313332,5348187768356916,
  5348161998946356,4785181981081652,
  0xd0011002f0034,0x7000800320034,
  7911329761332,0x6062f00080834,
  0xb052b01110834,0xe042602190834,
  0xf032003200834,0xe021904260834,
  0xb0111052b0834,0x60008062f0834,
  120719412,0xd2f00001134,
  0x50b2b01081134,0x9092603111134,
  0xb072005191134,0xb051907201134,
  0x9031109261134,0x501080b2b1134,
  221188404,18876381272372,
  0x40e2602081934,0x70b2005111934,
  0x8081908191934,0x705110b201934,
  0x402080e261934,288037172,
  21053929693236,861055094366260,
  0x50b1907112034,0x507110b192034,
  847758078517300,321265716,
  21028159890996,578450558035508,
  854393701344820,567382596199988,
  320874036,18799071865652,
  293642703481652,287007080262452,
  286862132,0xd1100002f34,
  6631530704692,219230004,
  7730941145652,117977652]
theorem check52 : sheet ordinary=word52:=by
 decide +kernel
end
end A156.G2.ClipBridge.Pop.Brush
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
def flatRange0 : List (Fin 78) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
def flatPage0 : List Nat :=
  [0x4d0000004e, 0x7004b0009004e, 0xd00480012004e, 0x120044001b004e,
   0x16003f0024004e, 0x190039002d004e, 0x1b00320036004e, 0x1c002a003f004e,
   0x1b00210047004e, 0x74b0000094e, 0x606480109094e, 0xb05440212094e,
   0xf043f031b094e, 0x1203390424094e, 0x140232052d094e, 0x15012a0636094e,
   0x150021073f094e, 0x1400190847094e, 0xd480000124e, 0x50b440209124e]
theorem flatCheckPage0 : flatRange0.map (row terminal) = flatPage0 := by decide +kernel
def flatRange1 : List (Fin 78) := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
def flatPage1 : List Nat :=
  [0x9093f0412124e, 0xc0739061b124e, 0xe05320824124e, 0xf032a0a2d124e,
   0xf01210c36124e, 0xf00190e3f124e, 0xe00121047124e, 0x124400001b4e,
   0x40f3f03091b4e, 0x70c3906121b4e, 0x90932091b1b4e, 0xa062a0c241b4e,
   0xa03210f2d1b4e, 0xa011912361b4e, 0xa0012153f1b4e, 0x9000c18471b4e,
   0x163f0000244e, 0x312390409244e, 0x50e320812244e, 0x60a2a0c1b244e]
theorem flatCheckPage1 : flatRange1.map (row terminal) = flatPage1 := by decide +kernel
def flatRange2 : List (Fin 78) := [40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]
def flatPage2 : List Nat :=
  [0x606211024244e, 0x60319142d244e, 0x601121836244e, 0x6000c1c3f244e,
   0x500072047244e, 0x193900002d4e, 0x2143205092d4e, 0x30f2a0a122d4e,
   0x30a210f1b2d4e, 0x3061914242d4e, 0x30312192d2d4e, 0x3010c1e362d4e,
   0x30007233f2d4e, 0x2000328472d4e, 0x1b320000364e, 0x1152a0609364e,
   0x10f210c12364e, 0x10a19121b364e, 0x106121824364e, 0x1030c1e2d364e]
theorem flatCheckPage2 : flatRange2.map (row terminal) = flatPage2 := by decide +kernel
def flatRange3 : List (Fin 78) := [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77]
def flatPage3 : List Nat :=
  [0x101072436364e, 0x100032a3f364e, 0x3047364e, 0x1c2a00003f4e,
   0x152107093f4e, 0xf190e123f4e, 0xa12151b3f4e, 0x60c1c243f4e,
   0x307232d3f4e, 0x1032a363f4e, 0x313f3f4e, 0x1b210000474e,
   0x14190809474e, 0xe121012474e, 0x90c181b474e, 0x5072024474e,
   0x203282d474e, 0x3036474e]
theorem flatCheckPage3 : flatRange3.map (row terminal) = flatPage3 := by decide +kernel
def word178 := flatPage0 ++ flatPage1 ++ flatPage2 ++ flatPage3
theorem ranges : List.finRange 78 = flatRange0 ++ flatRange1 ++ flatRange2 ++ flatRange3 := by decide +kernel
theorem check178 : sheet terminal = word178 := by
  simp only [sheet, ranges, List.map_append, flatCheckPage0, flatCheckPage1, flatCheckPage2, flatCheckPage3, word178]
end
end A156.G2.ClipBridge.Pop.Brush
end
section
namespace A156.G2.ClipBridge.Pop.Brush
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.C4Gates
open A156.C4 (ratSum)
open A156.G2.Lift (mean_comm_ratSum mean_comm_uniform)
def cost (last : Bool) (w : Profile) (L E : List Digit) :=
 if last then lookup word178 true 78 w L E else lookup word52 false 52 w L E
def size (last : Bool):=if last then 78 else 52
def tested {q : Nat} (last : Bool) (u : Fin q→ Role) (L E : List Digit) :=
  if last then chance (by decide : 0 < 78) terminal true u L E
  else chance (by decide : 0 < 52) ordinary false u L E
theorem result :
   ∀ (q : Nat) (last : Bool) (u : Fin q→ Role) (L E : List Digit),
     (((size last)^(weight (records q u)+1) : Nat) : Rat) * tested last u L E =
       (cost last (records q u) L E : Rat) :=
 fun _ last u L E=>by
   cases last
   · change ((52^(_+1) : Nat) : Rat) * chance _ ordinary false u L E =
       (lookup word52 false 52 _ L E : Rat)
     rw [fraction,lookup_eq ordinary (by decide) false _ _ check52]
   · change ((78^(_+1) : Nat) : Rat) * chance _ terminal true u L E =
       (lookup word178 true 78 _ L E : Rat)
     rw [fraction,lookup_eq terminal (by decide) true _ _ check178]
end
end A156.G2.ClipBridge.Pop.Brush
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
structure Counts where
 a : Nat
 b : Nat
 c : Nat
def Counts.valid (w : Counts) : Prop :=
 w.a ≤ 3∧w.b ≤ 3∧w.c ≤ 3 ∧
  (w.b=0∨w.a ≤ w.b)∧(w.c=0∨w.b ≤ w.c)
def overlap (w : Counts):=if w.b=0 then min w.a w.c else 0
def mask (w : Counts) (last : Bool) :=
 (if w.a=0 then 0 else 1) + (if w.b=0 then 0 else 2) +
  (if w.c=0 then 0 else if last then 12 else 4)
def choose (m : Nat):=slots.filter fun d=>m.testBit d.val
def legal (last : Bool) (w : Counts) (r e s : Nat) : Prop :=
 w.valid∧r ≤ overlap w∧e < (if last then 4 else 8) ∧
  (e &&& mask w last)=e∧s &&& e=s
def roles (w : Counts) (r s : Nat) : Role→ Nat
 | .side i=>(s.testBit i.val).toNat
 | .active p =>
  match p.val with
  | 1=>if w.b=0 then w.a-r else 0
  | 2=>if w.c=0 then w.b-w.a else 0
  | 3=>if w.c=0 then w.a - (w.a-w.b) else 0
  | 4=>w.c-w.b-r
  | 5=>r
  | 6=>if w.c=0 then 0 else w.b-w.a
  | 7=>if w.b=0∨w.c=0 then 0 else w.a
  | _=>0
def signsA (last : Bool) (w : Counts) (e : Nat):=choose (mask w last ^^^ e)
def signsB (e : Nat):=choose e
def secondary (s : Nat) :=
 (s.testBit 0).toNat + (s.testBit 1).toNat + (s.testBit 2).toNat
end
end A156.G2.ClipBridge.Pop.Stencil
end
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
def active (w : Brush.Profile) (m : Fin 8):=w (.active m)
abbrev widths (w : Brush.Profile) : Counts :=
 ⟨active w 1 + active w 3 + active w 5 + active w 7,
  active w 2 + active w 3 + active w 6 + active w 7,
  active w 4 + active w 5 + active w 6 + active w 7⟩
def ordered (w : Brush.Profile) : Prop :=
 ((widths w).b=0∨active w 1=0∧active w 5=0) ∧
 ((widths w).c=0∨active w 2=0∧active w 3=0)
def extra (w : Brush.Profile) (s : Nat) : Prop :=
 ∀ i,w (.side i)=(s.testBit i.val).toNat
theorem in_order (w : Brush.Profile) (a : ordered w) :
  ((widths w).b=0∨(widths w).a ≤ (widths w).b) ∧
  ((widths w).c=0∨(widths w).b ≤ (widths w).c) ∧
  active w 5 ≤ overlap (widths w):=by
 simp only [overlap,ordered] at a ⊢
 refine ⟨by omega,by omega,?_⟩
 split <;> omega
theorem explained (w : Brush.Profile) (a : ordered w) (s : Nat) (i : Fin 8) (h : i ≠ 0) :
  active w i=roles (widths w) (active w 5) s (.active i):=by
 have v : i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7:=by omega
 rcases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp only [ordered,roles,
   show (1 : Fin 8).val=1 from rfl,show (2 : Fin 8).val=2 from rfl,
   show (3 : Fin 8).val=3 from rfl,show (4 : Fin 8).val=4 from rfl,
   show (5 : Fin 8).val=5 from rfl,show (6 : Fin 8).val=6 from rfl,
   show (7 : Fin 8).val=7 from rfl] at a ⊢ <;>
  first | (split <;> omega) | omega
end
end A156.G2.ClipBridge.Pop.Stencil
end
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
def agrees (w v : Brush.Profile) := ∀ r,r ≠ idle→ w r=v r
theorem same (w : Brush.Profile) (s : Nat) (a : ordered w) (h : extra w s) :
  agrees w (roles (widths w) (active w 5) s):=by
 intro r k
 cases r with
 | side i=>exact h i
 | active i=>exact explained w a s i (fun l=>k (congrArg Role.active l))
variable {w v : Brush.Profile}
theorem same_weight (h : agrees w v) : Brush.weight w=Brush.weight v:=by
 unfold Brush.weight Brush.total
 have z : tags.map w=tags.map v :=
  List.map_congr_left fun {r} t=>h r (fun a=>(by decide +kernel : idle ∉ tags) (a ▸ t))
 rw [z]
theorem same_value (h : agrees w v) (f : Brush.Profile) :
  value f w tags=value f v tags:=by
 have s (l : List Role) (z : idle ∉ l) : value f w l=value f v l:=by
  induction l with
  | nil=>rfl
  | cons r l ih =>
   simp only [List.mem_cons,not_or] at z
   rw [value,value,h _ (Ne.symm z.1),ih z.2]
 exact s _ (by decide +kernel)
theorem same_entry (h : agrees w v) (last : Bool) (Y N : List Digit) :
   cost last w Y N=cost last v Y N:=by
 have a (s : List Nat) (n : Nat) (m : Nat) :
     sumColumn s last n w m=sumColumn s last n v m:=by
   simp only [sumColumn,oneRow,same_value h]
 have z (s : List Nat) (n : Nat) : lookup s last n w=lookup s last n v:=by
   simp only [lookup,a]
 cases last
 · exact congrFun (congrFun (z word52 52) Y) N
 · exact congrFun (congrFun (z word178 78) Y) N
theorem multiplicity (q : Nat) (last : Bool) (u : Fin q→ Role) (Y N : List Digit)
  (h : agrees (records q u) w) :
  (((size last)^(Brush.weight w+1) : Nat) : Rat) * tested last u Y N =
   (cost last w Y N : Rat):=by
 rw [← same_weight h,Brush.result,← same_entry h]
end
end A156.G2.ClipBridge.Pop.Stencil
end
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
def scaleFor (last : Bool) (w : Counts) (r s : Nat) :=
 size last ^ (Brush.weight (roles w r s)+1)
def realCost (last : Bool) (w : Counts) (r e s : Nat) :=
 cost last (roles w r s) (signsA last w e) (signsB e)
def Claims (last : Bool) (w : Counts) (r e s t : Nat) :=
 realCost last w r e s * 3^secondary s * 2^64 ≤ t * scaleFor last w r s
def check (last : Bool) (w : Counts) (r e s t : Nat) :=
 decide (realCost last w r e s * 3^secondary s * 2^64 ≤ t * scaleFor last w r s)
theorem confirmed (last : Bool) (w : Counts) (r e s t : Nat) :
  check last w r e s t ↔ Claims last w r e s t:=by
 simp [check,Claims]
def fee (s t : Nat) :=
 (t : Rat) * (((3^secondary s * 2^64 : Nat) : Rat))⁻¹
theorem read {last : Bool} {w : Counts} {r e s t : Nat} {q : Nat} {u : Fin q→ Role}
    (h : agrees (records q u) (roles w r s)) (v : Claims last w r e s t) :
    tested last u (signsA last w e) (signsB e) ≤ fee s t:=by
  have a : 0 < size last:=by cases last <;> decide
  have z : 0 < scaleFor last w r s:=Nat.pow_pos a
  have b : 0 < 3^secondary s * 2^64 :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos 64)
  unfold Claims at v
  rw [Nat.mul_assoc] at v
  have k:=Rat.natCast_le_natCast.mpr v
  rw [Rat.natCast_mul (realCost _ _ _ _ _),Rat.natCast_mul t] at k
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr z)
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr b)
  rw [scaleFor,multiplicity _ _ _ _ _ h,fee,Rat.mul_assoc _ ((t : Rat) * _),
    Rat.mul_assoc (t : Rat),Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr b)),
    Rat.mul_one,Rat.mul_comm _ (t : Rat)]
  exact k
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
def term (k x : Nat):=if k=0 then 1 else x^k
def term10 (last : Bool) (n : Nat) (w : Brush.Profile) (e x : Nat) :=
 (term (w (.active 1)) (digit x (footprint last 1 &&& e))) *
 (term (w (.active 2)) (digit x (footprint last 2 &&& e))) *
 (term (w (.active 3)) (digit x (footprint last 3 &&& e))) *
 (term (w (.active 4)) (digit x (footprint last 4 &&& e))) *
 (term (w (.active 5)) (digit x (footprint last 5 &&& e))) *
 (term (w (.active 6)) (digit x (footprint last 6 &&& e))) *
 (term (w (.active 7)) (digit x (footprint last 7 &&& e))) *
 (term (w (.side 0)) (n-digit x 1)) *
 (term (w (.side 1)) (n-digit x 2)) *
 (term (w (.side 2)) (n-digit x 4))
def accum (last : Bool) (n : Nat) (w : Brush.Profile) (e : Nat) : List Nat→ Nat
 | []=>0
 | x::l=>term10 last n w e x + accum last n w e l
def entry (last : Bool) (w : Brush.Profile) (L N : List Digit) :=
 subtract (fun a =>
  accum last (size last) w (shape a) (if last then word178 else word52)) L N
def quicker (last : Bool) (w : Counts) (r e s t : Nat) :=
 decide (entry last (roles w r s) (signsA last w e) (signsB e) *
  3^secondary s * 2^64 ≤ t * scaleFor last w r s)
theorem term_eq (k x : Nat) : term k x=x^k:=by
 unfold term
 split
 · subst k
   rfl
 · rfl
theorem terms (last : Bool) (n : Nat) (w : Brush.Profile) (e x : Nat) :
  term10 last n w e x=oneRow last n w e (digit x):=by
 simp only [term10,term_eq,oneRow,tags,value,portion,Nat.mul_assoc,Nat.mul_one]
 rfl
theorem collected (last : Bool) (n : Nat) (w : Brush.Profile) (e : Nat) (s : List Nat) :
  accum last n w e s=sumColumn s last n w e:=by
 induction s with
 | nil=>rfl
 | cons x l ih =>
  rw [accum,terms,ih]
  simp only [sumColumn,Brush.total,List.map_cons,List.sum_cons]
theorem entry_eq (last : Bool) (w : Brush.Profile) (L N : List Digit) :
  entry last w L N=cost last w L N:=by
 simp only [entry,collected]
 cases last <;> rfl
theorem verified (last : Bool) (w : Counts) (r e s t : Nat) :
  quicker last w r e s t ↔ Claims last w r e s t:=by
 rw [quicker,entry_eq]
 exact confirmed _ _ _ _ _ _
end
end A156.G2.ClipBridge.Pop.Stencil
end
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
def src0 : Nat→ Nat
 | 0=>0x10000000000000000
 | 1=>0xec060f25deacafb890792ef5657dba52
 | 2=>0x9060f25deacafb76b7cf86d10a9a8246
 | 3=>0x694d133e803a8322cb597660bfe2be70
 | 4=>0x1d80c1e4bbd595f70000000000000000090792ef5657dba52
 | 5=>0x1344bc1f034eb4dc94ec4ec4ec4ec4ec8a7627627627627643cc7f3e1b442a6a1
 | 8=>0x120c1e4bbd595f6ec0000000000000000b7cf86d10a9a8246
 | 9=>0xbb337548cf040648e1bf724f0095261cbf8c68deca8422f658095261a55870cc
 | 10=>0x3b3387a424f6eb9907fb56cf2d53c79c83fdab6796a9e3ce75d0b11d3f459060
 | 12=>0xd29a267d007506440000000000000000cb597660bfe2be70
 | 13=>0x85c9b3ae62743658a9504d4c9becd190ca93a23a460fa22266251ba23e8285ee
 | 14=>0x27efaf7abf744010c3b184810906a8e488eca15fef13ccc686e325b0c858d80d
 | 15=>0xeca536ba4871a50cc1276def3d1a45866093b6f79e8d22c9854d8a902ee555a
 | 16=>0x90792ef5657dba52 +
   (0x76030792ef5657dc <<< 260)
 | 17=>0xa762762762762764461966e3af5dccf7 +
   (0x70a53f6064a19f7c53b13b13b13b13b2 <<< 260)
 | 18=>0x70dfb927804a930e5ce09e9d32a6c549 +
   (0x3dce5657541653525fc6346f6542117b <<< 260)
 | 19=>0x54a826a64df668c86918d06ab0109a4d +
   (0x2b2324e119e5d3526549d11d2307d111 <<< 260)
 | 20=>0x14ec4ec4ec4ec4ec800000000000000003cc7f3e1b442a6a1 +
   (0x9a25e0f81a75a6e4000000000000000053b13b13b13b13b2 <<< 260)
 | 21=>0x1344bc1f034eb4dc8df6e94731fcf86d46fb74a398fe7c36a04ec4ec4ec4ec4ed +
   (0x9a25e0f81a75a6e44d12f07c0d3ad37237dba51cc7f3e1b5 <<< 260)
 | 32=>0xb7cf86d10a9a8246 +
   (0x4830792ef5657dbb <<< 260)
 | 33=>0xbf8c68deca8422f65ce09e9d32a6c549 +
   (0x3dce565754165352386fdc93c0254987 <<< 260)
 | 34=>0x83fdab6796a9e3ce79e9e814f46a7f5a +
   (0x1a4cc43f60ddc04241fed5b3cb54f1e7 <<< 260)
 | 35=>0x61d8c24084835472893ea220d0dc69b4 +
   (0x107affac9f66aac6447650aff789e663 <<< 260)
 | 36=>0x17f18d1bd950845ec000000000000000058095261a55870cc +
   (0x5d99baa4678203240000000000000000386fdc93c0254987 <<< 260)
 | 37=>0x1344bc1f034eb4dc90fc279e1efeb7df887e13cf0f7f5befc1418b3e9295d914e +
   (0x5d99baa4678203242eccdd5233c1019228af3ff88ae51553 <<< 260)
 | 40=>0x107fb56cf2d53c79c000000000000000075d0b11d3f459060 +
   (0x1d99c3d2127b75cc000000000000000041fed5b3cb54f1e7 <<< 260)
 | 41=>0xbb337548cf040648c8f8e4625852f6cca00b2fa86003ba8e25cb19490f43b319 +
   (0x1d99c3d2127b75cc2eccdd5233c10192323e39189614bdb3 <<< 260)
 | 42=>0x3b3387a424f6eb98ef34c8e28511984c779a64714288cc263a037ee49e012a4d +
   (0x1d99c3d2127b75cc0ecce1e9093dbae63bcd3238a1446613 <<< 260)
 | 48=>0xcb597660bfe2be70 +
   (0x34a6899f401d4191 <<< 260)
 | 49=>0xca93a23a460fa2226918d06ab0109a4d +
   (0x2b2324e119e5d3522a54135326fb3464 <<< 260)
 | 50=>0x88eca15fef13ccc6893ea220d0dc69b4 +
   (0x107affac9f66aac630ec61204241aa39 <<< 260)
 | 51=>0x66093b6f79e8d22c9a096713c0e8debc +
   (0x7bee732b392a62e33049db7bcf46916 <<< 260)
 | 52=>0x1952744748c1f4444000000000000000066251ba23e8285ee +
   (0x42e4d9d7313a1b2c00000000000000002a54135326fb3464 <<< 260)
 | 53=>0x1344bc1f034eb4dc9257b131e60641a1492bd898f30320d0a1cc656daa6697f6a +
   (0x42e4d9d7313a1b2c21726ceb989d0d9620019d070dd92737 <<< 260)
 | 56=>0x111d942bfde27998c000000000000000086e325b0c858d80d +
   (0x13f7d7bd5fba2008000000000000000030ec61204241aa39 <<< 260)
 | 57=>0xbb337548cf040648d2d6d0530926c8bcaae77c469840089c316f678d7c38d3c0 +
   (0x13f7d7bd5fba200821726ceb989d0d962699ead4291f9d0c <<< 260)
 | 58=>0x3b3387a424f6eb98f912b4d335e56a3c7c895a699af2b51e489e787bfadf7d7f +
   (0x13f7d7bd5fba200809fbebdeafdd10042d3238a1446612e1 <<< 260)
 | 60=>0xcc1276def3d1a45800000000000000009854d8a902ee555a +
   (0x76529b5d2438d28000000000000000033049db7bcf46916 <<< 260)
 | 61=>0x85c9b3ae62743658a2c89dae8f496fa4b5c3c8e4d07c56aa3d72f4369ab02a06 +
   (0x76529b5d2438d2821726ceb989d0d9628b2276ba3d25be9 <<< 260)
 | 62=>0x27efaf7abf744010bd29d4e2fc6346f881785061f35c9e145798b07809400650 +
   (0x76529b5d2438d2809fbebdeafdd10042f4a7538bf18d1be <<< 260)
 | 63=>0xeca536ba4871a50c58ac740e72e426c62c563a07397213666f226d8c922c4bf +
   (0x76529b5d2438d2803b294dae921c6943162b1d039cb909b <<< 260)
 | _=>0
def src1 : Nat→ Nat
 | 0=>0x10000000000000000
 | 1=>0xfa73c58815dabd1c8e4e6ebf898270c5
 | 2=>0x8fe735fe3b078a1ab80c6500e27c3af4
 | 3=>0x6658bdd191ed9b18ccd3a11737093275
 | 4=>0x1f4e78b102bb57a3800000000000000008e4e6ebf898270c5
 | 5=>0x1d6d29e73e52562c91b654f53716d9f308db2a7a9b8b6cf984bbd595f6e947320
 | 8=>0x11fce6bfc760f14340000000000000000b80c6500e27c3af4
 | 9=>0x1161397fd7d833fd0abcd3b0f45e8c184b4eedf88b679ed28635b1ffbb8084064
 | 10=>0x86dafc13bb2c8cf0dc60edf29878cdc06e3076f94c3c66e080f429843c5e0785
 | 12=>0xccb17ba323db36300000000000000000ccd3a11737093275
 | 13=>0xc7692f9ca5a942f07c2b28a0f5144d54c89979a0ec706c606f43a4974c3d5d71
 | 14=>0x5c0f62e39d597d609ee61294469791fc79018176cc65b8009052e05bd0d65675
 | 15=>0x3afe6aeec66f62f0af32462bc0a384b857992315e051c25ca1070f8c46e05148
 | 16=>0x8a2eca4f1b191408
 | 17=>0xc13e2f271cdbd6d63e5d4748159407f6
 | 18=>0x759d01f47a2adaba569eace44b1da241
 | 19=>0x548df29b3100650e6409749964647b1d
 | 20=>0x1827c5e4e39b7adac00000000000000002f2b417903df02dd
 | 21=>0x1d6d29e73e52562c8af8c33d6eea9fe5457c619eb7754ff2a0348348348348349
 | 32=>0xb443c17525f6faf5
 | 33=>0xd4eb8c52c62ee940566537e5fd057504
 | 34=>0x86b2620f68287f8275ca3ae8019f595a
 | 35=>0x608457d146dba4b286a1566ce486e839
 | 36=>0x1a9d718a58c5dd28000000000000000004f3a95be90ed9a37
 | 37=>0x1d6d29e73e52562c8d7a2bf58e5e73ca06bd15fac72f39e501951e5e85773cb0f
 | 40=>0x10d64c41ed050ff04000000000000000070ea906d71e2bb35
 | 41=>0x1161397fd7d833fd099639331a02aac549011bef691ff982628e1b0f228e2ef22
 | 42=>0x86dafc13bb2c8cf0c9f74614f2bab88c64fba30a795d5c463e6cbee835340d12
 | 48=>0xc89d1f54dd641b0f
 | 49=>0xdf74e349dbfdc9f8634fbee8c60f0073
 | 50=>0x8a98c2751856bd228603e55eec3dda95
 | 51=>0x6409f32c589052c4985147c3dd06305d
 | 52=>0x1bee9c693b7fb93f000000000000000005f1c86daa50d6616
 | 53=>0x1d6d29e73e52562c8e9807267731c8d8c74c03933b98e46c624bc6a40c84642b3
 | 56=>0x1153184ea30ad7a4400000000000000008350be1a5138bc7e
 | 57=>0x1161397fd7d833fd0a13053fd0087279899effd4a7c9cfa0636d071db64eb9c30
 | 58=>0x86dafc13bb2c8cf0d1c406e0531733d068e20370298b99e84edfbc623c72ef8b
 | 60=>0xc813e658b120a5880000000000000000969825beb11bf1ae
 | 61=>0xc7692f9ca5a942f0778d93568259bcacad9a9762b293793c413922050476f6ec
 | 62=>0x5c0f62e39d597d609a487d49d3dd015473b30deda9b4eb0a5cbe9ec7dc417c29
 | 63=>0x3afe6aeec66f62f0aa94b0e14de8f410554a5870a6f47a086bf2f9865da1b4aa
 | _=>0
def code (w : Counts):=w.a + 4*w.b + 16*w.c
def unpack (m : Nat) : Counts:=⟨m%4,m/4%4,m/16⟩
def offer (last : Bool) (w : Counts) (e : Nat) :=
 ((if last then src1 else src0) (code w) >>> (65*e)) % (2^65)
theorem unpack_code {w : Counts} (v : w.valid) : unpack (code w)=w∧code w < 64:=by
  rcases w with ⟨a,b,c⟩
  simp only [Counts.valid,code,unpack,Counts.mk.injEq] at v ⊢
  omega
end
end A156.G2.ClipBridge.Pop.Stencil
end
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
def fits (w : Counts) :=
 decide ((w.b=0∨w.a ≤ w.b)∧(w.c=0∨w.b ≤ w.c))
def tests (last : Bool) (i : Nat) :=
 let w:=unpack (i/8)
 let e:=i%8
 if fits w && decide (e < (if last then 4 else 8)) && (e &&& mask w last == e) then
  (List.range (overlap w+1)).all fun r =>
   (List.range (e+1)).all fun s =>
    if s &&& e=s then quicker last w r e s (offer last w e) else true
 else true
theorem choose_test {last : Bool} {w : Counts} {r e s : Nat} (a : legal last w r e s)
    (h : tests last (8*code w+e)) : Claims last w r e s (offer last w e):=by
  obtain ⟨v,hr,he,hm,hs⟩:=a
  have small : e < 8:=by split at he <;> omega
  have f : fits w:=decide_eq_true v.2.2.2
  have z : s ≤ e:=hs ▸ Nat.and_le_right
  have u : (8*code w+e)/8=code w:=by omega
  have y : (8*code w+e)%8=e:=by omega
  simp only [tests,u,y,(unpack_code v).1,f,decide_eq_true he,hm,beq_self_eq_true,
    Bool.and_self,if_true,List.all_eq_true,List.mem_range] at h
  have k:=h r (by omega) s (by omega)
  rw [if_pos hs] at k
  exact (verified _ _ _ _ _ _).mp k
def interval (last : Bool) (start count : Nat) :=
 (List.range' start count).all (tests last)
theorem linked (last : Bool) (start a b : Nat)
  (p : interval last start a) (q : interval last (start+a) b) :
  interval last start (a+b):=by
 rw [interval,← List.range'_append,Nat.one_mul,List.all_append]
 rw [Bool.and_eq_true]
 exact ⟨p,q⟩
end
end A156.G2.ClipBridge.Pop.Stencil
end
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
def restrained (last : Bool) (p : Brush.Profile) (e s : Nat) : Prop :=
 ordered p∧extra p s∧(widths p).a ≤ 3∧(widths p).b ≤ 3∧(widths p).c ≤ 3 ∧
 e < (if last then 4 else 8)∧e &&& mask (widths p) last=e∧s &&& e=s
theorem lawful {last : Bool} {p : Brush.Profile} {e s : Nat} (a : restrained last p e s) :
    legal last (widths p) (active p 5) e s:=by
  obtain ⟨h,k,y⟩:=in_order p a.1
  rcases a with ⟨_,_,l,m,n,r,t,u⟩
  exact ⟨⟨l,m,n,h,k⟩,y,r,t,u⟩
theorem use_interval {last : Bool} {w : Counts} {r e s : Nat} (b : interval last 0 512)
    (a : legal last w r e s) : Claims last w r e s (offer last w e):=by
  apply choose_test a
  apply List.all_eq_true.mp b
  have h:=(unpack_code a.1).2
  have k:=a.2.2.1
  rw [List.mem_range']
  exact ⟨8*code w+e,by split at k <;> omega,by omega⟩
theorem bound {q : Nat} {last : Bool} {u : Fin q→ Role} {e s : Nat}
    (b : interval last 0 512) (a : restrained last (records q u) e s) :
    tested last u (signsA last (widths (records q u)) e) (signsB e) ≤
      fee s (offer last (widths (records q u)) e) :=
  read (same _ s a.1 a.2.1) (use_interval b (lawful a))
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece0000 : interval false 0 132:=by decide +kernel
theorem piece0001 : interval false 132 37:=by decide +kernel
theorem through0001 : interval false 0 169 :=
 linked false 0 132 37 piece0000 piece0001
theorem piece0002 : interval false 169 107:=by decide +kernel
theorem through0002 : interval false 0 276 :=
 linked false 0 169 107 through0001 piece0002
theorem piece0003 : interval false 276 24:=by decide +kernel
theorem through0003 : interval false 0 300 :=
 linked false 0 276 24 through0002 piece0003
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece0010 : interval false 300 37:=by decide +kernel
theorem through0010 : interval false 0 337 :=
 linked false 0 300 37 through0003 piece0010
theorem piece0011 : interval false 337 67:=by decide +kernel
theorem through0011 : interval false 0 404 :=
 linked false 0 337 67 through0010 piece0011
theorem piece0012 : interval false 404 22:=by decide +kernel
theorem through0012 : interval false 0 426 :=
 linked false 0 404 22 through0011 piece0012
theorem piece0013 : interval false 426 37:=by decide +kernel
theorem through0013 : interval false 0 463 :=
 linked false 0 426 37 through0012 piece0013
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece0020 : interval false 463 29:=by decide +kernel
theorem through0020 : interval false 0 492 :=
 linked false 0 463 29 through0013 piece0020
theorem piece0021 : interval false 492 15:=by decide +kernel
theorem through0021 : interval false 0 507 :=
 linked false 0 492 15 through0020 piece0021
theorem piece0022 : interval false 507 5:=by decide +kernel
theorem through0022 : interval false 0 512 :=
 linked false 0 507 5 through0021 piece0022
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece1000 : interval true 0 66:=by decide +kernel
theorem piece1001 : interval true 66 30:=by decide +kernel
theorem through1001 : interval true 0 96 :=
 linked true 0 66 30 piece1000 piece1001
theorem piece1002 : interval true 96 19:=by decide +kernel
theorem through1002 : interval true 0 115 :=
 linked true 0 96 19 through1001 piece1002
theorem piece1003 : interval true 115 21:=by decide +kernel
theorem through1003 : interval true 0 136 :=
 linked true 0 115 21 through1002 piece1003
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece1010 : interval true 136 8:=by decide +kernel
theorem through1010 : interval true 0 144 :=
 linked true 0 136 8 through1003 piece1010
theorem piece1011 : interval true 144 8:=by decide +kernel
theorem through1011 : interval true 0 152 :=
 linked true 0 144 8 through1010 piece1011
theorem piece1012 : interval true 152 8:=by decide +kernel
theorem through1012 : interval true 0 160 :=
 linked true 0 152 8 through1011 piece1012
theorem piece1013 : interval true 160 9:=by decide +kernel
theorem through1013 : interval true 0 169 :=
 linked true 0 160 9 through1012 piece1013
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece1020 : interval true 169 2:=by decide +kernel
theorem through1020 : interval true 0 171 :=
 linked true 0 169 2 through1013 piece1020
theorem piece1021 : interval true 171 93:=by decide +kernel
theorem through1021 : interval true 0 264 :=
 linked true 0 171 93 through1020 piece1021
theorem piece1022 : interval true 264 8:=by decide +kernel
theorem through1022 : interval true 0 272 :=
 linked true 0 264 8 through1021 piece1022
theorem piece1023 : interval true 272 1:=by decide +kernel
theorem through1023 : interval true 0 273 :=
 linked true 0 272 1 through1022 piece1023
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece1030 : interval true 273 7:=by decide +kernel
theorem through1030 : interval true 0 280 :=
 linked true 0 273 7 through1023 piece1030
theorem piece1031 : interval true 280 1:=by decide +kernel
theorem through1031 : interval true 0 281 :=
 linked true 0 280 1 through1030 piece1031
theorem piece1032 : interval true 281 9:=by decide +kernel
theorem through1032 : interval true 0 290 :=
 linked true 0 281 9 through1031 piece1032
theorem piece1033 : interval true 290 7:=by decide +kernel
theorem through1033 : interval true 0 297 :=
 linked true 0 290 7 through1032 piece1033
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece1040 : interval true 297 2:=by decide +kernel
theorem through1040 : interval true 0 299 :=
 linked true 0 297 2 through1033 piece1040
theorem piece1041 : interval true 299 29:=by decide +kernel
theorem through1041 : interval true 0 328 :=
 linked true 0 299 29 through1040 piece1041
theorem piece1042 : interval true 328 2:=by decide +kernel
theorem through1042 : interval true 0 330 :=
 linked true 0 328 2 through1041 piece1042
theorem piece1043 : interval true 330 6:=by decide +kernel
theorem through1043 : interval true 0 336 :=
 linked true 0 330 6 through1042 piece1043
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece1050 : interval true 336 2:=by decide +kernel
theorem through1050 : interval true 0 338 :=
 linked true 0 336 2 through1043 piece1050
theorem piece1051 : interval true 338 46:=by decide +kernel
theorem through1051 : interval true 0 384 :=
 linked true 0 338 46 through1050 piece1051
theorem piece1052 : interval true 384 9:=by decide +kernel
theorem through1052 : interval true 0 393 :=
 linked true 0 384 9 through1051 piece1052
theorem piece1053 : interval true 393 7:=by decide +kernel
theorem through1053 : interval true 0 400 :=
 linked true 0 393 7 through1052 piece1053
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece1060 : interval true 400 1:=by decide +kernel
theorem through1060 : interval true 0 401 :=
 linked true 0 400 1 through1053 piece1060
theorem piece1061 : interval true 401 7:=by decide +kernel
theorem through1061 : interval true 0 408 :=
 linked true 0 401 7 through1060 piece1061
theorem piece1062 : interval true 408 1:=by decide +kernel
theorem through1062 : interval true 0 409 :=
 linked true 0 408 1 through1061 piece1062
theorem piece1063 : interval true 409 7:=by decide +kernel
theorem through1063 : interval true 0 416 :=
 linked true 0 409 7 through1062 piece1063
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece1070 : interval true 416 9:=by decide +kernel
theorem through1070 : interval true 0 425 :=
 linked true 0 416 9 through1063 piece1070
theorem piece1071 : interval true 425 2:=by decide +kernel
theorem through1071 : interval true 0 427 :=
 linked true 0 425 2 through1070 piece1071
theorem piece1072 : interval true 427 29:=by decide +kernel
theorem through1072 : interval true 0 456 :=
 linked true 0 427 29 through1071 piece1072
theorem piece1073 : interval true 456 2:=by decide +kernel
theorem through1073 : interval true 0 458 :=
 linked true 0 456 2 through1072 piece1073
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece1080 : interval true 458 6:=by decide +kernel
theorem through1080 : interval true 0 464 :=
 linked true 0 458 6 through1073 piece1080
theorem piece1081 : interval true 464 2:=by decide +kernel
theorem through1081 : interval true 0 466 :=
 linked true 0 464 2 through1080 piece1081
theorem piece1082 : interval true 466 14:=by decide +kernel
theorem through1082 : interval true 0 480 :=
 linked true 0 466 14 through1081 piece1082
theorem piece1083 : interval true 480 9:=by decide +kernel
theorem through1083 : interval true 0 489 :=
 linked true 0 480 9 through1082 piece1083
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece1090 : interval true 489 2:=by decide +kernel
theorem through1090 : interval true 0 491 :=
 linked true 0 489 2 through1083 piece1090
theorem piece1091 : interval true 491 6:=by decide +kernel
theorem through1091 : interval true 0 497 :=
 linked true 0 491 6 through1090 piece1091
theorem piece1092 : interval true 497 2:=by decide +kernel
theorem through1092 : interval true 0 499 :=
 linked true 0 497 2 through1091 piece1092
theorem piece1093 : interval true 499 6:=by decide +kernel
theorem through1093 : interval true 0 505 :=
 linked true 0 499 6 through1092 piece1093
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem piece1100 : interval true 505 2:=by decide +kernel
theorem through1100 : interval true 0 507 :=
 linked true 0 505 2 through1093 piece1100
theorem piece1101 : interval true 507 5:=by decide +kernel
theorem through1101 : interval true 0 512 :=
 linked true 0 507 5 through1100 piece1101
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Stencil
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Brush
theorem certified (last : Bool) : interval last 0 512:=by
 cases last
 · exact through0022
 · exact through1101
theorem result :
  ∀ (q : Nat) (last : Bool) (u : Fin q→ Role) (e s : Nat),
   restrained last (records q u) e s→
   tested last u (signsA last (widths (records q u)) e) (signsB e) ≤
    fee s (offer last (widths (records q u)) e) :=
 fun _ last _ _ _ h=>bound (certified last) h
end
end A156.G2.ClipBridge.Pop.Stencil
end
end
section
section
namespace A156.G2.ClipBridge.Pop.Loom
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Brush
open A156.Three (fin_flat flat_iid fin_exchange iid_exchange flat_reindex)
variable {q n m : Nat}
def unpack (hn : 0 < n) (w : Fin q→ Fin (n^m)) : Fin m→ Fin q→ Fin n :=
 fun j i=>Sampling.digit hn (w i) j
def pack (x : Fin m→ Fin q→ Fin n) :=
 fun i=>Sampling.rank m (fun j=>x j i)
theorem inverse (hn : 0 < n) (w : Fin q→ Fin (n^m)) :
  pack (unpack hn w)=w:=by
 funext i
 exact Sampling.rank_digits hn _ _
theorem forward (hn : 0 < n) (x : Fin m→ Fin q→ Fin n) :
  unpack hn (pack x)=x:=by
 funext j i
 exact congrFun (Sampling.digits_rank hn m (fun l=>x l i)) j
theorem columns (hn : 0 < n) (f : Fin m→ (Fin q→ Fin n)→ Prop) :
  ((uniform (n^m) (Nat.pow_pos hn)).iid q).prob (fun w => ∀ j,f j (unpack hn w j)) =
   product m (fun j=>((uniform n hn).iid q).prob (f j)):=by
 rw [← each]
 exact flat_reindex (flat_iid (fin_flat _) _)
  (flat_iid (flat_iid (fin_flat hn) q) m)
  (iid_exchange (iid_exchange (fin_exchange hn) q) m)
  (unpack hn) (fun x y h=>(inverse hn x).symm.trans
   ((congrArg pack h).trans (inverse hn y)))
  (fun x=>⟨pack x,forward hn x⟩) (fun x=>ind (∀ j,f j (x j)))
end
end A156.G2.ClipBridge.Pop.Loom
end
section
namespace A156.G2.ClipBridge.Pop.Loom
noncomputable section
open scoped Classical
open A156.Tail
open A156.G2.ClipBridge.Pop.Excursion
open A156.G2.ClipBridge.Pop.Brush
open A156.Three (fin_flat flat_iid fin_exchange iid_exchange flat_reindex)
abbrev Hue:=Fin (52^12) × Fin 78
def law : Mean Hue:=joint (uniform (52^12) (by decide)) (uniform 78 (by decide))
variable {q n : Nat}
def normal (w : Fin q→ Hue):=unpack (by decide : 0 < 52) (fun i=>(w i).1)
def finalPart (w : Fin q→ Hue):=fun i=>(w i).2
theorem separate (F : Fin 12→ (Fin q→ Fin 52)→ Prop) (G : (Fin q→ Fin 78)→ Prop) :
   (law.iid q).prob (fun w=>(∀ j,F j (normal w j))∧G (finalPart w)) =
     product 12 (fun j => ((uniform 52 (by decide)).iid q).prob (F j)) *
       ((uniform 78 (by decide)).iid q).prob G:=by
 let a:=uniform (52^12) (by decide)
 let b:=uniform 78 (by decide)
 rw [Mean.prob,show law=mix a b Prod.mk from rfl,
   batch a b (flip_uniform _) Prod.mk]
 have h (x : Fin q→ Fin (52^12)) (y : Fin q→ Fin 78) :
     normal (applyAt Prod.mk x y)=unpack (by decide : 0 < 52) x ∧
     finalPart (applyAt Prod.mk x y)=y:=⟨rfl,rfl⟩
 simp only [(h _ _).1,(h _ _).2,ind_and,Mean.scale,Mean.right]
 exact congrArg (fun r=>r * (b.iid q).prob G)
   (columns (by decide : 0 < 52) F)
def event (R : Book n) (last : Bool) (u : Fin q→ Role) (Y N : List Digit)
  (w : Fin (q+1)→ Fin n) :=
 checks last u Y N (R (w 0)) (fun i=>R (w i.succ))
theorem one (hn : 0 < n) (R : Book n) (last : Bool) (u : Fin q→ Role)
  (Y N : List Digit) :
  ((uniform n hn).iid (q+1)).prob (event R last u Y N) =
   chance hn R last u Y N:=by
 simp only [chance,Mean.prob,Mean.iid,Mean.bind,Mean.point,event,
  Fin.cases_zero,Fin.cases_succ]
end
end A156.G2.ClipBridge.Pop.Loom
end
end

