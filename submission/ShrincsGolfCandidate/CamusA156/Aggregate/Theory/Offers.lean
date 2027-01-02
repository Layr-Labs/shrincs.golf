import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingEnvelope
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingPayment
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GrowthRates
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Falling

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_fbc3a77d81a3cdbe
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_06c729b1d916a1af
open ShrincsGolfCandidate.M_8aa3fc03c80e7213
open ShrincsGolfCandidate.M_2a1f8d09c5435983
open ShrincsGolfCandidate.M_35c8e49272fde6d5
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

noncomputable section
namespace AggregateOffers
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Line Hit)
open AggregateRing AggregateMoment
open AggregateDual (mono_sum sum_left)
open AggregateModel (first_nn linear_first)

/-- One offer is uniform over the entire sampling interval. -/
structure Offer where
  key : Int
  role : Nat
  pin : Nat
  main : Rat → Rat
  deep : Rat → Rat

noncomputable def Sound (a : Offer) := Positive a.main ∧ Positive a.deep
noncomputable def Supports (x : Rat) (f : Line) (a : Offer) :=
  f.key = a.key ∧ f.role = a.role ∧ f.pinBound = a.pin ∧
    amount Q192 f.amount ≤ a.main x ∧ amount Q192 f.deep ≤ a.deep x

/-- A list of offers may include both sides of a branch. Each charged
line must consume a distinct offer in the given order. -/
inductive Funds (x : Rat) : List Line → List Offer → Prop
 | nil : Funds x [] []
 | skip {fs os o} : Funds x fs os → Funds x fs (o::os)
 | charge {fs os f o} : Supports x f o → Funds x fs os → Funds x (f::fs) (o::os)

abbrev Tariff := Bool → Nat → Tag → List Hit → List Offer
noncomputable def Proper (F : Tariff) : Prop := ∀ inc i t hs, ∀ a ∈ F inc i t hs, Sound a
noncomputable def Sufficient (b : Band) (w : Kind) (j : Nat) (F : Tariff) : Prop :=
  ∀ q ∈ b.indices, ∀ t ∈ tags, ∀ r ∈ Word.verified w,
    Funds (b.atPoint q) (fees j (max 5 q) t r) (F r.inc r.i t r.hits)

abbrev Curve := Rat → Field
noncomputable def Poly (v : Rat → Price) := ∀ k, Positive (fun x => v x k)
noncomputable def Good (Z : Curve) := ∀ d t n, Poly (fun x => Z x d t n)
noncomputable def Nonneg (d : Price) := ∀ k, 0 ≤ d k

theorem Poly.nn {f : Rat → Price} (h : Poly f) {x : Rat} (hx : 0 ≤ x) : Nonneg (f x) :=
  fun k => (h k).nn hx

theorem Poly.blank : Poly (fun _ => Price.blank) := fun _ => .const 0 Rat.le_refl

theorem Poly.plus {f g : Rat → Price} (h : Poly f) (k : Poly g) :
    Poly (fun x => (f x).plus (g x)) :=
  fun i => (h i).add (k i)

theorem Poly.scale {f : Rat → Price} {a : Rat → Rat} (h : Poly f) (ha : Positive a) :
    Poly (fun x => (f x).scale (a x)) := fun i => ha.mul (h i)

theorem Poly.sum {α : Type} {xs : List α} {f : α → Rat → Price}
    (h : ∀ i ∈ xs, Poly (f i)) : Poly (fun x => Price.sum xs (fun i => f i x)) :=
  fun k => Positive.sum (fun i hi => h i hi k)

noncomputable def lift (q : Nat) (D : Field) : Field :=
  fun d t i => (D d t i).scale (combinations q i:Rat)

theorem sum_scale {α : Type} (xs : List α) (f : α → Price) (a : Rat) :
    (Price.sum xs f).scale a = Price.sum xs (fun i => (f i).scale a) := by
  funext i
  unfold Price.sum Price.scale
  rw [sum_left]

theorem scale_plus (d e : Price) (a : Rat) :
    (d.plus e).scale a = (d.scale a).plus (e.scale a) := by
  funext i
  exact Rat.mul_add .. 

noncomputable def action (j f k role pin : Nat) (w a : Rat) (d : Price) :=
  pull w (w*invTilt (if role = 1 then k+pin else k)) a (w*firstWeight j f 1) d role

theorem positive_pull {w t a b : Rat → Rat} {d : Rat → Price} (hw : Positive w)
    (ht : Positive t) (ha : Positive a) (hb : Positive b) (hd : Poly d) (k : Nat) :
    Poly (fun x => pull (w x) (t x) (a x) (b x) (d x) k) := by
  have f := hb.mul (hd .first)
  have fresh := (hw.mul (hd .fresh)).add f
  have repair := hw.mul (hd .repaired)
  have paid := repair.add f
  have deep := (repair.add (ha.mul (hd .broad))).add f
  have mixed := (hw.mul ((hd .repaired).add (hd .broad))).add f
  have z := Positive.const 0 Rat.le_refl
  intro i
  match k with
  | 0 =>
    cases i
    · exact fresh
    · exact paid
    · exact hw.mul (hd .broad)
    · exact ht.mul (hd .compact)
    · exact ht.mul (hd .clean)
    · exact z
  | 1 =>
    cases i
    · exact paid
    · exact paid
    · exact hw.mul (hd .broad)
    · exact ht.mul (hd .compact)
    · exact ht.mul (hd .compact)
    · exact z
  | 2 =>
    cases i
    · exact deep
    · exact mixed
    all_goals exact z
  | _ + 3 =>
    cases i
    · exact mixed
    · exact mixed
    all_goals exact z

theorem positive_action (j f k role pin : Nat) {w a : Rat → Rat} {d : Rat → Price}
    (hw : Positive w) (ha : Positive a) (hd : Poly d) :
    Poly (fun x => action j f k role pin (w x) (a x) (d x)) :=
  positive_pull hw (hw.mul (.const _ (inv_bound _).nonneg)) ha
    (hw.mul (.const _ (first_nn ..))) hd role

theorem rates_mono {w t a b w' t' a' b' : Rat} {d : Price} (hd : Nonneg d)
    (hw : w ≤ w') (ht : t ≤ t') (ha : a ≤ a') (hb : b ≤ b') (k : Nat) :
    (pull w t a b d k).Above (pull w' t' a' b' d k) := by
  have f := Rat.mul_le_mul_of_nonneg_right hb (hd .first)
  have fresh := rat_add_le_add_ws (Rat.mul_le_mul_of_nonneg_right hw (hd .fresh)) f
  have repaired := Rat.mul_le_mul_of_nonneg_right hw (hd .repaired)
  have paid := rat_add_le_add_ws repaired f
  have broad := Rat.mul_le_mul_of_nonneg_right hw (hd .broad)
  have deep := rat_add_le_add_ws (rat_add_le_add_ws repaired
    (Rat.mul_le_mul_of_nonneg_right ha (hd .broad))) f
  have mixed := rat_add_le_add_ws (Rat.mul_le_mul_of_nonneg_right hw
    (Rat.add_nonneg (hd .repaired) (hd .broad))) f
  have pin := Rat.mul_le_mul_of_nonneg_right ht (hd .compact)
  have clean := Rat.mul_le_mul_of_nonneg_right ht (hd .clean)
  intro i
  match k with
  | 0 =>
    cases i
    · exact fresh
    · exact paid
    · exact broad
    · exact pin
    · exact clean
    · exact Rat.le_refl
  | 1 =>
    cases i
    · exact paid
    · exact paid
    · exact broad
    · exact pin
    · exact pin
    · exact Rat.le_refl
  | 2 =>
    cases i
    · exact deep
    · exact mixed
    all_goals exact Rat.le_refl
  | _ + 3 =>
    cases i
    · exact mixed
    · exact mixed
    all_goals exact Rat.le_refl

theorem action_mono (j f k role pin : Nat) {w w' a a' : Rat} {d : Price}
    (hd : Nonneg d) (hw : w ≤ w') (ha : a ≤ a') :
    (action j f k role pin w a d).Above (action j f k role pin w' a' d) :=
  rates_mono hd hw (Rat.mul_le_mul_of_nonneg_right hw (inv_bound _).nonneg) ha
    (Rat.mul_le_mul_of_nonneg_right hw (first_nn ..)) role
end AggregateOffers
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

noncomputable section
namespace AggregateOffers
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Line Hit)
open AggregateRing AggregateMoment
open AggregateModel (first_nn linear_first point_nn verified_i)

theorem pull0 (w t a b : Rat) (d : Price) :
    pull w t a b d 0 = prices (w*d .fresh + b*d .first) (w*d .repaired + b*d .first)
      (w*d .broad) (t*d .compact) (t*d .clean) 0 := rfl
theorem pull1 (w t a b : Rat) (d : Price) :
    pull w t a b d 1 = prices (w*d .repaired + b*d .first) (w*d .repaired + b*d .first)
      (w*d .broad) (t*d .compact) (t*d .compact) 0 := rfl
theorem pull2 (w t a b : Rat) (d : Price) :
    pull w t a b d 2 = prices (w*d .repaired+a*d .broad+b*d .first)
      (w*(d .repaired+d .broad)+b*d .first) 0 0 0 0 := rfl
theorem pull3 (w t a b : Rat) (d : Price) (k : Nat) :
    pull w t a b d (k+3) = prices (w*(d .repaired+d .broad)+b*d .first)
      (w*(d .repaired+d .broad)+b*d .first) 0 0 0 0 := rfl

theorem scale_in (w t a b z : Rat) (d : Price) (k : Nat) :
    pull w t a b (d.scale z) k = pull (z*w) (z*t) (z*a) (z*b) d k := by
  match k with
  | 0 | 1 | 2 | _ + 3 =>
    simp only [pull0,pull1,pull2,pull3]
    unfold Price.scale
    congr 1 <;> grind

theorem scale_out (w t a b z : Rat) (d : Price) (k : Nat) :
    (pull w t a b d k).scale z = pull (z*w) (z*t) (z*a) (z*b) d k := by
  funext i
  match k with
  | 0 | 1 | 2 | _ + 3 =>
    unfold Price.scale
    cases i <;> simp only [pull0,pull1,pull2,pull3,prices] <;> grind

theorem action_scale (j f k role pin : Nat) (w a z : Rat) (d : Price) :
    (action j f k role pin w a d).scale z = action j f k role pin (z*w) (z*a) d := by
  unfold action
  rw [scale_out,Rat.mul_assoc,Rat.mul_assoc]

theorem pull_exact (j q : Nat) (s : Basis) (t : Tag) (r : Profile) (f : Line) (d : Price) (z : Rat) :
    pullLine j q s t r f (d.scale z) =
    let c := z * dot (released s q t r f) (s.coeff q r)
    action j r.first r.k f.role f.pinBound (c*amount Q192 f.amount) (c*amount Q192 f.deep) d := by
  unfold pullLine action
  dsimp only
  rw [scale_in,linear_first]
  unfold pinDegree
  simp only [Rat.mul_assoc]

noncomputable def quote (b : Band) (w : Kind) (j : Nat) (D : Field) (r : Profile)
    (t : Tag) (a : Offer) (x : Rat) : Price :=
  let y := AggregateFalling.rate b w r t a.key x
  action j r.first r.k a.role a.pin (y*a.main x) (y*a.deep x)
    (D r.inc (target t r.k a.key) r.n)

theorem quote_positive {Z : Curve} (h : Good Z) (b : Band) (w : Kind) (j : Nat)
    {r : Profile} (hr : r ∈ Word.verified w) (t : Tag) {a : Offer} (ha : Sound a) :
    Poly (fun x => quote b w j (Z x) r t a x) := by
  have k := AggregateFalling.rate_pos (verified_i w hr) b w t a.key
  exact positive_action _ _ _ _ _ (k.mul ha.1) (k.mul ha.2) (h _ _ _)

theorem pays_line {Z : Curve} (h : Good Z) (b : Band) (w : Kind) (j q : Nat)
    {r : Profile} (hr : r ∈ Word.verified w) (t : Tag) (f : Line) (a : Offer)
    (ha : Supports (b.atPoint q) f a) :
    (pullLine j (max 5 q) (basis w) t r f
      (lift (max 5 q) (Z (b.atPoint q)) r.inc (target t r.k f.key) r.n)).Above
    ((quote b w j (Z (b.atPoint q)) r t a (b.atPoint q)).scale (combinations (max 5 q) r.i:Rat)) := by
  obtain ⟨hk,hr',hp,hu,hd⟩ := ha
  unfold lift quote
  dsimp only
  rw [pull_exact,action_scale,← hk,← hr',← hp]
  dsimp only
  have cmp := AggregateFalling.covers (verified_i w hr) b w q t f
  have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a:=combinations (max 5 q) r.i))
    ((AggregateFalling.rate_pos (verified_i w hr) b w t f.key).nn (point_nn b q))
  have main := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right cmp (factor_bound f.amount).nonneg)
    (Rat.mul_le_mul_of_nonneg_left hu nn)
  have deep := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right cmp (factor_bound f.deep).nonneg)
    (Rat.mul_le_mul_of_nonneg_left hd nn)
  rw [Rat.mul_assoc (combinations (max 5 q) r.i:Rat)] at main deep
  exact action_mono j r.first r.k f.role f.pinBound
    ((h r.inc (target t r.k f.key) r.n).nn (point_nn b q)) main deep
end AggregateOffers
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 15000

noncomputable section
namespace AggregateOffers
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Line Hit)
open AggregateRing AggregateMoment
open AggregateDual (accept nn_sum)
open AggregateModel (point_nn)

theorem consume {x : Rat} {fs : List Line} {os : List Offer}
    (h : Funds x fs os) (f : Line → Price) (g : Offer → Price)
    (hn : ∀ a ∈ os, Nonneg (g a))
    (hc : ∀ l a, Supports x l a → (f l).Above (g a)) :
    (Price.sum fs f).Above (Price.sum os g) := by
  induction h with
  | nil => exact .refl _
  | @skip ls as a _ ih =>
    intro k
    have h := ih (fun o ho => hn o (List.mem_cons_of_mem _ ho)) k
    have hd := hn a List.mem_cons_self k
    change Price.sum ls f k ≤ g a k + Price.sum as g k
    exact Rat.le_trans h (by have h' := rat_add_le_add_ws hd (Rat.le_refl (a:=Price.sum as g k)); rwa [Rat.zero_add] at h')
  | @charge ls as l a h _ ih =>
    exact (hc l a h).plus (ih (fun o ho => hn o (List.mem_cons_of_mem _ ho)))

theorem blank_scale (k : Rat) : Price.blank.scale k = Price.blank := by
  funext i
  exact Rat.mul_zero _

noncomputable def priceRow (b : Band) (w : Kind) (j : Nat) (F : Tariff) (D : Field) (r : Profile) (t : Tag) (x : Rat) :=
  if j ≠ 0 ∨ r.inc = false then Price.sum (F r.inc r.i t r.hits) fun a =>
    quote b w j D r t a x
  else Price.blank

theorem row_good {Z : Curve} (h : Good Z) (b : Band) (w : Kind) (j : Nat)
    {F : Tariff} (hp : Proper F) {r : Profile} (hr : r ∈ Word.verified w)
    (t : Tag) : Poly (fun x => priceRow b w j F (Z x) r t x) := by
  unfold priceRow
  split
  · exact Poly.sum (f:=fun a x => quote b w j (Z x) r t a x)
      (fun a ha => quote_positive h b w j hr t (hp _ _ _ _ a ha))
  exact Poly.blank

theorem row_le {Z : Curve} (h : Good Z) {b : Band} {w : Kind} {j q : Nat}
    {F : Tariff} (hp : Proper F) (hc : Sufficient b w j F) (hq : q ∈ b.indices)
    {r : Profile} (hr : r ∈ Word.verified w) {t : Tag} (ht : t ∈ tags) :
    (takeRow w j (max 5 q) (lift (max 5 q) (Z (b.atPoint q))) r t).Above
      ((priceRow b w j F (Z (b.atPoint q)) r t (b.atPoint q)).scale
        (combinations (max 5 q) r.i:Rat)) := by
  have nn := point_nn b q
  by_cases hu : accept j (max 5 q) r
  · have hu' : j ≠ 0 ∨ r.inc = false := by
      unfold accept at hu
      simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true'] at hu
      exact hu.2
    unfold takeRow priceRow
    rw [if_pos hu,if_pos hu',sum_scale]
    refine consume (hc q hq _ ht _ hr) _ _ ?_ (pays_line h b w j q hr t)
    intro a ha k
    exact Rat.mul_nonneg Rat.natCast_nonneg ((quote_positive h b w j hr t
      (hp _ _ _ _ a ha)).nn nn k)
  unfold takeRow
  rw [if_neg hu]
  have hd := (row_good h b w j hp hr t).nn nn
  exact fun k => Rat.mul_nonneg Rat.natCast_nonneg (hd k)

noncomputable def ordinary (b : Band) (w : Kind) (j : Nat) (F : Tariff) (D : Field) (x : Rat) : Field :=
  fun debt t i => Price.sum (Word.verified w) fun r =>
    if debt = r.debt then if i = r.i then priceRow b w j F D r t x else Price.blank
    else Price.blank

theorem ordinary_good {Z : Curve} (h : Good Z) (b : Band) (w : Kind) (j : Nat)
    {F : Tariff} (hp : Proper F) : Good (fun x => ordinary b w j F (Z x) x) := by
  intro debt t i
  unfold ordinary
  refine Poly.sum (f:=fun r x => if debt = r.debt then
    if i = r.i then priceRow b w j F (Z x) r t x else Price.blank else Price.blank) ?_
  intro r hr
  split
  · split
    · exact row_good h _ _ _ hp hr t
    exact Poly.blank
  exact Poly.blank

theorem ordinary_le {Z : Curve} (h : Good Z) {b : Band} {w : Kind} {j q : Nat}
    {F : Tariff} (hp : Proper F) (hc : Sufficient b w j F) (hq : q ∈ b.indices) :
    Above (max 5 q)
      (ordinaryBack w j (max 5 q) (Word.verified w) (lift (max 5 q) (Z (b.atPoint q))))
      (lift (max 5 q) (ordinary b w j F (Z (b.atPoint q)) (b.atPoint q))) := by
  intro debt t ht i _
  unfold ordinaryBack
  rw [lift,ordinary,sum_scale]
  apply Price.Above.sum
  intro r hr
  split
  · split
    · next hi => rw [hi]; exact row_le h hp hc hq hr ht
    rw [blank_scale]
    exact .refl _
  rw [blank_scale]
  exact .refl _
end AggregateOffers
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 15000

noncomputable section
namespace AggregateOffers
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateRates
open AggregateDual (sum_left active)
open AggregateModel (point_nn penalty DebtFits sum_longer)

/-- The overflow kernel grows across a band with exponent at least 7-i.
Take the endpoint of this band for its normalizing constant. -/
noncomputable def ceiling (b : Band) := max 5 (b.start + b.len - 1)
theorem ceiling_pos (b : Band) : 0 < ceiling b := by unfold ceiling; omega
theorem to_ceiling {b : Band} {q : Nat} (hq : q ∈ b.indices) : max 5 q ≤ ceiling b := by
  have := (Band.limits hq).2
  unfold ceiling
  omega

noncomputable def stretch (b : Band) (i : Nat) (x : Rat) :=
  available b 0 x ^ (7-i) * amount (ceiling b ^ (7-i)) 1

theorem stretch_pos (b : Band) (i : Nat) : Positive (stretch b i) :=
  ((available_pos b 0).pow (7-i)).mul (.const _ (amt_nn _ (Nat.pow_pos (ceiling_pos b))))

theorem stretch_exact {b : Band} {q : Nat} (hq : q ∈ b.indices) (i : Nat) :
    stretch b i (b.atPoint q) = amount (ceiling b ^ (7-i)) (max 5 q ^ (7-i)) := by
  have hs : b.shift ≤ max 5 q := by have := (Band.limits hq).1; unfold Band.shift; omega
  unfold stretch available
  rw [move_point,Nat.sub_zero,← Rat.natCast_add,Nat.add_sub_of_le hs,
    ← Rat.natCast_pow,AggregateBasis.put_cast,Nat.mul_one]

noncomputable def restart (d : Rat) (D : Field) (n : Nat) :=
  (D false [] n).restart + d * (D true [] n).restart

theorem restarted {f : Rat → Price} (h : Poly f) :
    Positive (fun x => (f x).restart) :=
  ((h .repaired).add (h .broad)).add (h .first)

theorem restart_pos {Z : Curve} (h : Good Z) {P : Rat → Rat} (hp : Positive P)
    (n : Nat) : Positive (fun x => restart (P x) (Z x) n) :=
  (restarted (h false [] n)).add (hp.mul (restarted (h true [] n)))

theorem reset_exact (j q : Nat) (D : Field) (n : Nat) :
    reset j q (lift q D) n = (combinations q n:Rat) * restart (penalty j q) D n := by
  unfold reset lift restart penalty
  dsimp only
  unfold Price.restart Price.scale
  split <;> grind

theorem reset_le {Z : Curve} (h : Good Z) {b : Band} {j q : Nat}
    {P : Rat → Rat} (hp : DebtFits b j P) (hq : q ∈ b.indices) (n : Nat) :
    reset j (max 5 q) (lift (max 5 q) (Z (b.atPoint q))) n ≤ (combinations (max 5 q) n:Rat) *
      restart (P (b.atPoint q)) (Z (b.atPoint q)) n := by
  rw [reset_exact,restart,restart]
  exact Rat.mul_le_mul_of_nonneg_left
    (rat_add_le_add_ws Rat.le_refl (Rat.mul_le_mul_of_nonneg_right (hp.2 q hq)
      ((restarted (h true [] n)).nn (point_nn b q)))) Rat.natCast_nonneg

noncomputable def coeff (b : Band) (w : Kind) (i n : Nat) :=
  AggregateGrowth.upper w (ceiling b) n i

noncomputable def highSum (b : Band) (w : Kind) (P : Rat → Rat) (D : Field) (i : Nat) (x : Rat) :=
  stretch b i x * collect (active (ceiling b)) fun n => coeff b w i n * restart (P x) D n

noncomputable def high (b : Band) (w : Kind) (P : Rat → Rat) (D : Field) (x : Rat) : Field :=
  fun debt _ i => if debt ∨ ceiling b < i then Price.blank else
    let p := highSum b w P D i x
    prices p p 0 0 0 0

theorem coeff_nn {b : Band} (w : Kind) {i : Nat} (hi : i ≤ ceiling b) (n : Nat) :
    0 ≤ coeff b w i n := AggregateGrowth.upper_nn w hi n

theorem high_good {Z : Curve} (h : Good Z) (b : Band) (w : Kind)
    {P : Rat → Rat} (hp : Positive P) : Good (fun x => high b w P (Z x) x) := by
  intro debt _ i
  simp only [high]
  split
  · exact Poly.blank
  next hd =>
    have hi : i ≤ ceiling b := Nat.le_of_not_gt (fun h => hd (Or.inr h))
    have v : Positive (fun x => highSum b w P (Z x) i x) :=
      (stretch_pos b i).mul (Positive.sum
        (f:=fun n x => coeff b w i n * restart (P x) (Z x) n)
        (fun n _ => (Positive.const _ (coeff_nn w hi n)).mul (restart_pos h hp n)))
    intro k
    cases k <;> first | exact v | exact Positive.const 0 Rat.le_refl

theorem high_sum_le {Z : Curve} (h : Good Z) {b : Band} {j q i : Nat} (w : Kind)
    {P : Rat → Rat} (hp : DebtFits b j P) (hq : q ∈ b.indices)
    (hi : i ≤ max 5 q) :
    collect (active (max 5 q)) (fun n => overflow w (max 5 q) n i *
      reset j (max 5 q) (lift (max 5 q) (Z (b.atPoint q))) n) ≤
      (combinations (max 5 q) i:Rat) * highSum b w P (Z (b.atPoint q)) i (b.atPoint q) := by
  have hk := to_ceiling hq
  have nn := point_nn b q
  have hd (n : Nat) := (restart_pos h hp.1 n).nn nn
  rw [highSum,← sum_left,← sum_left]
  apply sum_longer hk
  · intro n hn
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (reset_le h hp hq n)
      (overflow_bound ..).nonneg) ?_
    have hu := AggregateGrowth.overflow_le w hk (by omega) hn hi
    rw [← stretch_exact hq i] at hu
    have perm (a c d r : Rat) : a*(c*(d*r)) = a*(d*c)*r := by grind
    rw [← Rat.mul_assoc,Rat.mul_comm (overflow _ _ _ _),perm]
    exact Rat.mul_le_mul_of_nonneg_right hu (hd n)
  exact fun n => Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.mul_nonneg ((stretch_pos b i).nn nn) (Rat.mul_nonneg (coeff_nn w (Nat.le_trans hi hk) n) (hd n)))

theorem high_le {Z : Curve} (h : Good Z) {b : Band} {j q : Nat} (w : Kind)
    {P : Rat → Rat} (hp : DebtFits b j P) (hq : q ∈ b.indices) :
    Above (max 5 q)
      (highBack w j (max 5 q) (lift (max 5 q) (Z (b.atPoint q))))
      (lift (max 5 q) (high b w P (Z (b.atPoint q)) (b.atPoint q))) := by
  intro debt t _ i hi
  have hn := Nat.not_lt_of_le (Nat.le_trans hi (to_ceiling hq))
  cases debt with
  | true =>
    unfold highBack
    simp only [lift,high,true_or,if_true,blank_scale]
    exact .refl _
  | false =>
    unfold highBack
    simp only [lift,high,Bool.false_eq_true,if_false,false_or,if_neg hn]
    have hu := high_sum_le h w hp hq hi
    have hz : (0:Rat) ≤ (combinations (max 5 q) i:Rat) * 0 := by
      rw [Rat.mul_zero] <;> exact Rat.le_refl
    intro k
    cases k <;> first | exact hu | exact hz
end AggregateOffers
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000

noncomputable section
namespace AggregateOffers
open A156.C4 A156.RowsClosed.Calendar8
open AggregateRing AggregateMoment
open AggregateModel (DebtFits)

structure Inputs where
  panel : Owner → Curve
  tariff : Nat → Tariff
  prior : Nat → Rat → Rat

/-- Keep the quadrature and the rounded transition certificates in their
original units. All three owners share the same conversion within a band. -/
noncomputable def bandNumerator (b : Band) : Nat :=
  match b.start with
  | 0 => 1224
  | 10 => 1189
  | 17 => 1155
  | 28 => 1135
  | 40 => 1119
  | 54 => 1104
  | _ => 1095

noncomputable def multiplier (b : Band) : Rat := amount 1000 (bandNumerator b)

theorem multiplier_nn (b : Band) : 0 ≤ multiplier b := amt_nn _ (by decide)

noncomputable def rated (p : Approx) : Approx :=
  fun b u x => (p b u x).scale (multiplier b)

theorem linear_pull (j q : Nat) (s : Basis) (t : Tag) (r : Profile)
    (f : A156.RowsClosed.WindowSound4.Line) (p : Price) (z : Rat) :
    pullLine j q s t r f (p.scale z) = (pullLine j q s t r f p).scale z := by
  unfold pullLine
  dsimp only
  rw [scale_in,scale_out]

theorem linear_take (w : Kind) (j q : Nat) (D : Field) (r : Profile) (t : Tag) (z : Rat) :
    takeRow w j q (scale z D) r t = (takeRow w j q D r t).scale z := by
  unfold takeRow
  split
  · simp only [scale,linear_pull,sum_scale]
  · exact (blank_scale z).symm

theorem linear_ordinary (w : Kind) (j q : Nat) (rs : List Profile) (D : Field) (z : Rat)
    (d : Bool) (t : Tag) (n : Nat) :
    ordinaryBack w j q rs (scale z D) d t n = (ordinaryBack w j q rs D d t n).scale z := by
  unfold ordinaryBack
  rw [sum_scale]
  congr 1
  funext r
  split <;> [split; skip] <;> first | exact linear_take .. | exact (blank_scale z).symm

theorem linear_reset (j q : Nat) (D : Field) (n : Nat) (z : Rat) :
    AggregateRing.reset j q (scale z D) n = z * AggregateRing.reset j q D n := by
  simp only [AggregateRing.reset,scale,Price.restart,Price.scale]
  split <;> grind

theorem linear_high (w : Kind) (j q : Nat) (D : Field) (z : Rat)
    (d : Bool) (t : Tag) (n : Nat) :
    highBack w j q (scale z D) d t n = (highBack w j q D d t n).scale z := by
  unfold highBack
  split
  · exact (blank_scale z).symm
  have swap (a b : Rat) : a * (z * b) = z * (a * b) := by
    rw [← Rat.mul_assoc,Rat.mul_comm a z,Rat.mul_assoc]
  simp only [linear_reset,swap,AggregateDual.sum_left]
  funext k
  cases k <;> simp only [prices,Price.scale,Rat.mul_zero]

theorem linear_back (c : Catalog) (u q j : Nat) (D : Field) (z : Rat) :
    back c u q j (scale z D) = scale z (back c u q j D) := by
  funext d t n
  unfold back
  dsimp only [AggregateRing.plus]
  exact (congrArg₂ Price.plus (linear_high ..) (linear_ordinary ..)).trans (scale_plus ..).symm

noncomputable def Tracks (b : Band) (A : Nat → Field) (Z : Curve) : Prop :=
  Good Z ∧ ∀ q ∈ b.indices, Above (max 5 q) (A (max 5 q))
    (scale (multiplier b) (lift (max 5 q) (Z (b.atPoint q))))

structure Valid (b : Band) (c : RootFee) (e : Inputs) : Prop where
  terminal : ∀ u, Tracks b (fun q => untinted (width u) q c) (e.panel u)
  proper : ∀ j ∈ dates, Proper (e.tariff j)
  fees : ∀ u : Owner, ∀ j ∈ dates, Sufficient b (kind (width u) j) j (e.tariff j)
  resets : ∀ j ∈ dates, DebtFits b j (e.prior j)

noncomputable def advance (b : Band) (e : Inputs) (u : Owner) (x : Rat) (j : Nat) (D : Field) : Field :=
  let w := kind (width u) j
  plus (high b w (e.prior j) D x) (ordinary b w j (e.tariff j) D x)

noncomputable def sweep (b : Band) (e : Inputs) (u : Owner) (x : Rat) : Field :=
  dates.foldr (advance b e u x) (e.panel u x)

noncomputable def model (E : Band → Inputs) : Approx :=
  fun b u x => sweep b (E b) u x false [0,0,0,0] 0

theorem Tracks.step {b : Band} {c : RootFee} {e : Inputs}
    (he : Valid b c e) (u : Owner) {j : Nat} (hj : j ∈ dates)
    {A : Nat → Field} {Z : Curve} (h : Tracks b A Z) :
    Tracks b (fun q => back Word.verified (width u) q j (A q))
      (fun x => advance b e u x j (Z x)) := by
  constructor
  · intro debt t i
    exact (high_good h.1 b (kind (width u) j) (he.resets _ hj).1 debt t i).plus
      (ordinary_good h.1 b _ j (he.proper _ hj) debt t i)
  intro q hq debt t ht i hi
  refine (back_mono (h.2 q hq) Word.verified (width u) j debt t ht i hi).trans ?_
  rw [linear_back]
  apply Price.Above.scale _ (multiplier_nn b)
  unfold lift advance plus
  dsimp only
  rw [scale_plus]
  exact (high_le h.1 _ (he.resets _ hj) hq debt t ht i hi).plus
    (ordinary_le h.1 (he.proper _ hj) (he.fees u _ hj) hq debt t ht i hi)

theorem track {b : Band} {c : RootFee} {e : Inputs} (he : Valid b c e) (u : Owner) :
    Tracks b (fun q => dates.foldr (back Word.verified (width u) q) (untinted (width u) q c))
      (sweep b e u) := by
  suffices ∀ js : List Nat, (∀ j ∈ js, j ∈ dates) →
      Tracks b (fun q => js.foldr (back Word.verified (width u) q) (untinted (width u) q c))
        (fun x => js.foldr (advance b e u x) (e.panel u x)) from this dates (fun _ h => h)
  intro js
  induction js with
  | nil => exact fun _ => he.terminal u
  | cons j js ih =>
    intro hj
    exact (ih (fun i hi => hj i (List.mem_cons_of_mem _ hi))).step he u (hj _ (List.mem_cons_self ..))

theorem covers {ds : List Plan} {E : Band → Inputs} {c : RootFee}
    (he : ∀ d ∈ ds, Valid d.band c (E d.band)) :
    Covers ds (singleOwner Word.verified c) (rated (model E)) := by
  intro d hd u
  have h := track (he d hd) u
  have hp := h.1 false [0,0,0,0] 0
  have hs := hp.scale (Positive.const _ (multiplier_nn d.band))
  refine ⟨hs .fresh,hs .clean,?_⟩
  intro q hq
  have hh := h.2 q hq false [0,0,0,0] (by decide +kernel) 0 (Nat.zero_le _)
  have hc : (combinations (max 5 q) 0:Rat) = 1 := by
    simp only [combinations,falling,natFact,Nat.div_one]
    rfl
  intro k
  have hk := hh k
  unfold scale lift Price.scale at hk
  rw [hc,Rat.one_mul] at hk
  exact hk

theorem sufficient {ds : List Plan} {t : Tier} (ok : ∀ d ∈ ds, Plan.valid d t)
    (split : ds.flatMap (fun d => d.band.indices) = List.range 80)
    {E : Band → Inputs} {c : RootFee} (he : ∀ d ∈ ds, Valid d.band c (E d.band))
    (bill : payment ds t (rated (model E)) ≤ t.alloc) :
    estimate Word.verified c t ≤ t.alloc :=
  Rat.le_trans (paid ok split (covers he)) bill
end AggregateOffers
end

end ShrincsGolfCandidate.M_fbc3a77d81a3cdbe
