import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_2a1f8d09c5435983
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateRates
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound1 A156.RowsClosed.WindowSound4
open AggregateBasis AggregateMoment

noncomputable def hot (d : Nat) (late : Bool) (t : Tag) :=
  if late then 0 else if t.length < 4 then d else min d (costly t 2)

noncomputable def numerator (p : Pair) (d m s : Nat) :=
  (d+m)^s * ((d-m)*p.base + 2*m*p.extra)

theorem erase_den (a b : Nat) (hb : 0 < b) : (b:Rat) * amount b a = (a:Rat) := by
  rw [Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hb))

theorem dot_plain (a b d : Nat) (hd : 0 < d) (p : Pair) :
    (d:Rat) * dot ⟨a,b,d⟩ p = amount p.den (a*p.base+b*p.extra) := by
  change (d:Rat)*(amount d a * amount p.den p.base + amount d b * amount p.den p.extra) = _
  rw [Rat.mul_add,← Rat.mul_assoc,← Rat.mul_assoc _ (amount d b),erase_den a d hd,
    erase_den b d hd,put_cast,put_cast,amt_add]

theorem dot_unit (a b : Nat) (p : Pair) :
    dot ⟨a,b,1⟩ p = amount p.den (a*p.base+b*p.extra) := by
  have h := dot_plain a b 1 (by decide) p
  change 1 * _ = _ at h
  rwa [Rat.one_mul] at h

theorem exact_hot {s d : Nat} (hd : s+1 ≤ d) (late : Bool) (t : Tag) (p : Pair) :
    ((d^(s+1) : Nat):Rat) * dot (exposure d (s+1) late t) p =
    amount p.den (numerator p d (hot d late t) s) := by
  have pd := Nat.pow_pos (by omega : 0 < d) (n:=s+1)
  unfold hot exposure
  simp only [Nat.succ_ne_zero, if_false, if_neg (by omega : ¬ d < s+1)]
  split
  · rw [dot_unit,put_cast]
    simp only [numerator,Nat.one_mul,Nat.zero_mul,Nat.add_zero,Nat.sub_zero,Nat.mul_zero,Nat.pow_succ,
      Nat.mul_assoc]
  split
  · rw [dot_unit,put_cast]
    simp only [numerator,Nat.zero_mul,Nat.zero_add,Nat.sub_self]
    congr 1
    rw [← Nat.two_mul,Nat.mul_pow,Nat.pow_succ,Nat.pow_succ]
    ac_rfl
  rw [dot_plain _ _ _ pd,numerator,Nat.mul_add]
  congr 1
  rw [show s+1-1 = s by omega]
  ac_rfl

/-- A positive polynomial in the available and exposed counts. The excess
is truncated at zero, so no sign assumption on a stored row is needed. -/
noncomputable def polynomial (p : Pair) (r : Nat) (D M : Rat) :=
  if r = 0 then amount p.den p.base else
  amount (natFact r * p.den) 1 * ((D+M)^(r-1) *
    (D * (p.base:Rat) + M * ((2*p.extra-p.base:Nat):Rat)))

theorem poly_pos (p : Pair) (hp : 0 < p.den) (r : Nat) {d m : Rat → Rat}
    (hd : Positive d) (hm : Positive m) :
    Positive (fun z => polynomial p r (d z) (m z)) := by
  by_cases h : r = 0
  · simp only [polynomial,if_pos h]
    exact .const _ (amt_nn _ hp)
  simp only [polynomial,if_neg h]
  exact (Positive.const _ (amt_nn _ (Nat.mul_pos (natFact_pos _) hp))).mul
    (((hd.add hm).pow _).mul ((hd.mul (.const _ Rat.natCast_nonneg)).add
      (hm.mul (.const _ Rat.natCast_nonneg))))

theorem poly_mono (p : Pair) (hp : 0 < p.den) (r : Nat) {d m x y : Rat}
    (hd : 0 ≤ d) (hm : 0 ≤ m) (h : d ≤ x) (k : m ≤ y) :
    polynomial p r d m ≤ polynomial p r x y := by
  unfold polynomial
  split
  · exact Rat.le_refl
  apply Rat.mul_le_mul_of_nonneg_left _ (amt_nn _ (Nat.mul_pos (natFact_pos _) hp))
  exact rat_mul_le_mul_both (rat_pow_nonneg (Rat.add_nonneg hd hm) _)
    (rat_pow_le_pow_of_le (Rat.add_nonneg hd hm) (rat_add_le_add_ws h k) _)
    (Rat.add_nonneg (Rat.mul_nonneg hd Rat.natCast_nonneg) (Rat.mul_nonneg hm Rat.natCast_nonneg))
    (rat_add_le_add_ws (Rat.mul_le_mul_of_nonneg_right h Rat.natCast_nonneg)
      (Rat.mul_le_mul_of_nonneg_right k Rat.natCast_nonneg))

theorem excess_le (p : Pair) (d m : Nat) (hm : m ≤ d) :
    (d-m)*p.base + 2*m*p.extra ≤ d*p.base + m*(2*p.extra-p.base) := by
  have he : (d-m)*p.base + m*p.base = d*p.base := by rw [← Nat.add_mul,Nat.sub_add_cancel hm]
  have ht := Nat.mul_le_mul_left m (show 2*p.extra ≤ p.base + (2*p.extra-p.base) by omega)
  rw [Nat.mul_add,show m*(2*p.extra) = 2*m*p.extra by ac_rfl] at ht
  omega

theorem numerator_le (p : Pair) (hp : 0 < p.den) (d m s : Nat) (hm : m ≤ d) :
    amount (natFact (s+1)*p.den) (numerator p d m s) ≤ polynomial p (s+1) d m := by
  have h := amount_mono (Nat.mul_pos (natFact_pos (s+1)) hp)
    (Nat.mul_le_mul_left ((d+m)^s) (excess_le p d m hm))
  refine Rat.le_trans h ?_
  unfold polynomial
  rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,Rat.mul_comm (amount _ _)]
  simp only [← Rat.natCast_add,← Rat.natCast_mul,← Rat.natCast_pow]
  rw [put_cast,Nat.mul_one] <;> exact Rat.le_refl

theorem hot_le (d : Nat) (late : Bool) (t : Tag) : hot d late t ≤ d := by
  unfold hot
  split <;> first | omega | skip
  split <;> omega

theorem poly_nn (p : Pair) (hp : 0 < p.den) (r : Nat) {d m : Rat}
    (hd : 0 ≤ d) (hm : 0 ≤ m) : 0 ≤ polynomial p r d m :=
  (poly_pos p hp r (.const _ hd) (.const _ hm)).nn (x:=0) Rat.le_refl

theorem exposure_den (d s : Nat) (h : s ≤ d) (late : Bool) (t : Tag) :
    0 < (exposure d s late t).den := by
  unfold exposure
  split
  · exact Nat.zero_lt_succ _
  split
  · exact Nat.zero_lt_succ _
  split
  · exact Nat.zero_lt_succ _
  split
  · exact Nat.zero_lt_succ _
  exact Nat.pow_pos (by omega)

theorem weigh (s d : Nat) (p : Pair) (hd : s ≤ d) (hp : 0 < p.den)
    (late : Bool) (t : Tag) :
    (combinations d s:Rat) * dot (exposure d s late t) p ≤
    amount (natFact s) 1 * (((d^s:Nat):Rat) * dot (exposure d s late t) p) := by
  have fv := natFact_pos s
  let v := dot (exposure d s late t) p
  have hv : 0 ≤ v := (dot_bound (exposure_den d s hd late t) hp).nonneg
  have hn : combinations d s * natFact s ≤ d^s := by
    rw [combinations_eq]
    exact natChoose_mul_fact_le_pow _ _
  have h := Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hn) hv) (amt_nn 1 fv)
  rw [Rat.natCast_mul] at h
  have he : (natFact s:Rat) * amount (natFact s) 1 = 1 := erase_den _ _ fv
  have close : amount (natFact s) 1 * ((combinations d s:Rat) * (natFact s:Rat) * v) =
      (combinations d s:Rat) * v := by
    calc
      _ = ((combinations d s:Rat)*v) * ((natFact s:Rat)*amount (natFact s) 1) := by grind
      _ = _ := by rw [he,Rat.mul_one]
  rwa [close] at h

theorem bound (p : Pair) (hp : 0 < p.den) (r d : Nat) (late : Bool) (t : Tag) :
    (combinations d r:Rat) * dot (exposure d r late t) p ≤
      polynomial p r d (hot d late t) := by
  by_cases h : r ≤ d
  · cases r with
    | zero =>
      have he : combinations d 0 = 1 := by simp only [combinations,falling,natFact,Nat.div_one]
      have hu : exposure d 0 late t = ⟨1,0,1⟩ := by simp [exposure]
      rw [he,hu,dot_unit,Nat.one_mul,Nat.zero_mul,Nat.add_zero,
        show ((1:Nat):Rat) = 1 by rfl,Rat.one_mul,polynomial,if_pos rfl] <;> exact Rat.le_refl
    | succ s =>
      refine Rat.le_trans (weigh _ _ _ h hp late t) ?_
      rw [exact_hot h,amt_mul _ _ (natFact_pos _) hp,Nat.one_mul]
      exact numerator_le p hp _ _ _ (hot_le ..)
  rw [combinations_zero (Nat.lt_of_not_le h),show ((0:Nat):Rat) = 0 by rfl,Rat.zero_mul]
  exact poly_nn p hp r Rat.natCast_nonneg Rat.natCast_nonneg
end AggregateRates
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateRates
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Line)
open AggregateBasis AggregateMoment

/-- Shift the degree to the left endpoint of the band. Truncating the
constant term at zero costs a little only near the lower endpoint. -/
noncomputable def available (b : Band) (used : Nat) (z : Rat) : Rat :=
  ((b.shift-used:Nat):Rat) + amount 100 b.scale * z

theorem available_pos (b : Band) (used : Nat) : Positive (available b used) :=
  (Positive.const _ Rat.natCast_nonneg).add
    ((Positive.const _ (amt_nn _ (by decide : 0 < 100))).mul Positive.parameter)

theorem move_point (b : Band) (q : Nat) :
    amount 100 b.scale * b.atPoint q = ((max 5 q-b.shift:Nat):Rat) := by
  unfold Band.atPoint Band.tick
  rw [show (max 5 q-b.shift)*100 = 100*(max 5 q-b.shift) by omega,
    ← put_cast,← Rat.mul_assoc,Rat.mul_comm (amount _ _),erase_den _ _ (by decide)]
  exact erase_den _ _ b.scale_pos

theorem available_le (b : Band) (q used : Nat) :
    ((max 5 q-used:Nat):Rat) ≤ available b used (b.atPoint q) := by
  unfold available
  rw [move_point,← Rat.natCast_add]
  exact Rat.natCast_le_natCast.mpr (by omega)

noncomputable def stageHot (b : Band) (i : Nat) (t : Tag) (late clear : Bool) (x : Rat) :=
  if late then 0 else if clear ∨ t.length < 4 then available b (i+firstTwo t) x
  else (costly t 2:Rat)

theorem stageHot_pos (b : Band) (i : Nat) (t : Tag) (late clear : Bool) :
    Positive (stageHot b i t late clear) := by
  unfold stageHot
  by_cases h : late = true
  · simp only [if_pos h]
    exact .const _ Rat.le_refl
  simp only [if_neg h]
  by_cases k : clear ∨ t.length < 4
  · simp only [if_pos k]
    exact available_pos ..
  simp only [if_neg k]
  exact .const _ Rat.natCast_nonneg

theorem first_pay (t : Tag) (key : Int) : firstTwo (pay t key) = firstTwo t := by
  unfold pay firstTwo
  split
  · rw [List.take_take,Nat.min_self]
  rfl

theorem hot_fits (b : Band) (q i : Nat) (t : Tag) (late clear : Bool) (key : Int)
    (hc : key = -1 → clear = true) :
    (hot (avail (max 5 q) i (pay t key)) late (pay t key):Rat) ≤
      stageHot b i t late clear (b.atPoint q) := by
  unfold stageHot
  split
  · next h => simp only [hot,h,if_true,show ((0:Nat):Rat) = 0 by rfl]; exact Rat.le_refl
  split
  · refine Rat.le_trans (Rat.natCast_le_natCast.mpr (hot_le ..)) ?_
    unfold avail
    rw [first_pay,Nat.sub_sub]
    exact available_le ..
  next h0 h =>
    have hc' : key ≠ -1 := fun he => h (.inl (hc he))
    have ht : ¬ t.length < 4 := fun he => h (.inr he)
    unfold pay
    simp only [hot,if_neg hc',if_neg h0,if_neg ht]
    exact Rat.natCast_le_natCast.mpr (Nat.min_le_right ..)

noncomputable def rate (b : Band) (w : Kind) (r : Profile) (t : Tag) (clear : Bool) (z : Rat) :=
  polynomial (fixed (basis w) r) (r.n+r.k-r.i) (available b (r.i+firstTwo t) z)
    (stageHot b r.i t (basis w).late clear z)

theorem fixed_pos {r : Profile} (hi : r.i ≤ r.n+r.k) (w : Kind) :
    0 < (fixed (basis w) r).den :=
  Nat.mul_pos (combinations_positive hi) (Basis.coeff_pos (basis_good w) 0 r)

theorem rate_pos {r : Profile} (hi : r.i ≤ r.n+r.k) (b : Band) (w : Kind)
    (t : Tag) (clear : Bool) : Positive (rate b w r t clear) :=
  poly_pos _ (fixed_pos hi w) _ (available_pos ..) (stageHot_pos ..)

theorem covers {r : Profile} (hi : r.i ≤ r.n+r.k) (b : Band) (w : Kind) (q : Nat)
    (t : Tag) (clear : Bool) (f : Line) (hc : f.key = -1 → clear = true) :
    (combinations (max 5 q) r.n:Rat) *
        dot (released (basis w) (max 5 q) t r f) ((basis w).coeff (max 5 q) r) ≤
      (combinations (max 5 q) r.i:Rat) * rate b w r t clear (b.atPoint q) := by
  unfold released
  rw [dot_exact (basis_good w) _ _ _ hi]
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  refine Rat.le_trans (bound _ (fixed_pos hi w) _ _ _ _) ?_
  apply poly_mono _ (fixed_pos hi w) _ Rat.natCast_nonneg Rat.natCast_nonneg _
    (hot_fits b _ _ _ _ _ _ hc)
  unfold avail
  rw [first_pay,Nat.sub_sub]
  exact available_le ..
end AggregateRates
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateModel
open A156.RowsClosed.Window A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Line Hit)
open AggregateDual AggregateMoment AggregateRates

abbrev Curve := Rat → Field
noncomputable def Nonneg (p : Price) : Prop := Price.blank.Above p
noncomputable def Poly (f : Rat → Price) : Prop :=
  Positive (fun x => (f x).live) ∧ Positive (fun x => (f x).paid) ∧ Positive (fun x => (f x).first)
noncomputable def Good (Z : Curve) : Prop := ∀ b t i, Poly (fun z => Z z b t i)

theorem Poly.nn {f : Rat → Price} (h : Poly f) {x : Rat} (hx : 0 ≤ x) : Nonneg (f x) :=
  ⟨h.1.nn hx,h.2.1.nn hx,h.2.2.nn hx⟩

theorem Poly.blank : Poly (fun _ => Price.blank) :=
  ⟨.const 0 Rat.le_refl,.const 0 Rat.le_refl,.const 0 Rat.le_refl⟩

theorem Poly.plus {f g : Rat → Price} (h : Poly f) (k : Poly g) :
    Poly (fun x => (f x).plus (g x)) :=
  ⟨h.1.add k.1,h.2.1.add k.2.1,h.2.2.add k.2.2⟩

theorem Poly.scale {f : Rat → Price} {a : Rat → Rat} (h : Poly f) (ha : Positive a) :
    Poly (fun x => (f x).scale (a x)) :=
  ⟨ha.mul h.1,ha.mul h.2.1,ha.mul h.2.2⟩

theorem Poly.sum {A : Type} {xs : List A} {f : A → Rat → Price}
    (h : ∀ a ∈ xs, Poly (f a)) : Poly (fun z => Price.sum xs (fun a => f a z)) :=
  ⟨Positive.sum (fun a ha => (h a ha).1),Positive.sum (fun a ha => (h a ha).2.1),
   Positive.sum (fun a ha => (h a ha).2.2)⟩

theorem scale_le {d : Price} (hd : Nonneg d) {k l : Rat} (h : k ≤ l) :
    (d.scale k).Above (d.scale l) :=
  ⟨Rat.mul_le_mul_of_nonneg_right h hd.1,Rat.mul_le_mul_of_nonneg_right h hd.2.1,
    Rat.mul_le_mul_of_nonneg_right h hd.2.2⟩

theorem scale_scale (d : Price) (k l : Rat) : (d.scale k).scale l = d.scale (l*k) := by
  simp only [Price.scale,Rat.mul_assoc]

theorem blank_scale (k : Rat) : Price.blank.scale k = Price.blank := by
  simp only [Price.blank,Price.scale,Rat.mul_zero]

theorem sum_scale {A : Type} (xs : List A) (f : A → Price) (k : Rat) :
    (Price.sum xs f).scale k = Price.sum xs (fun i => (f i).scale k) := by
  unfold Price.sum
  simp only [Price.scale,sum_left]

theorem scale_plus (d e : Price) (k : Rat) :
    (d.plus e).scale k = (d.scale k).plus (e.scale k) := by
  unfold Price.plus
  simp only [Price.scale,Rat.mul_add]

noncomputable def lift (q : Nat) (D : Field) : Field :=
  fun b t i => (D b t i).scale (combinations q i:Rat)

theorem point_nn (b : Band) (q : Nat) : 0 ≤ b.atPoint q :=
  amt_nn _ b.scale_pos

theorem linear_first (j f : Nat) (w : Rat) :
    firstWeight j f w = w * firstWeight j f 1 := by
  unfold firstWeight
  split
  · split
    · exact (Rat.mul_one _).symm
    rw [Rat.div_def,Rat.div_def,Rat.one_mul]
  exact (Rat.mul_zero _).symm

theorem first_nn (j f : Nat) : 0 ≤ firstWeight j f 1 := by
  unfold firstWeight
  split
  · split <;> decide +kernel
  exact Rat.le_refl

noncomputable def unitPrice (j first : Nat) (keep : Bool) (d : Price) : Price :=
  let a := d.first * firstWeight j first 1
  ⟨(if keep then d.live else d.paid)+a,d.paid+a,0⟩

theorem Poly.unitPrice {f : Rat → Price} (h : Poly f) (j first : Nat) (keep : Bool) :
    Poly (fun x => AggregateModel.unitPrice j first keep (f x)) := by
  have ha := h.2.2.mul (.const _ (first_nn j first))
  cases keep
  · exact ⟨h.2.1.add ha,h.2.1.add ha,.const _ Rat.le_refl⟩
  exact ⟨h.1.add ha,h.2.1.add ha,.const _ Rat.le_refl⟩

theorem pull_scale (j q : Nat) (s : Basis) (t : Tag) (r : Profile) (f : Line)
    (k : Rat) (d : Price) :
    pullLine j q s t r f (d.scale k) =
      (unitPrice j r.first (decide (f.role = 0)) d).scale
        ((k * dot (released s q t r f) (s.coeff q r)) * amount Q192 f.amount) := by
  unfold pullLine
  simp only [Price.scale,linear_first j r.first
    (dot (released s q t r f) (s.coeff q r) * amount Q192 f.amount),
    unitPrice,decide_eq_true_eq]
  split <;> congr 1 <;> grind

theorem verified_i (w : Kind) {r : Profile} (h : r ∈ Word.verified w) : r.i ≤ r.n+r.k := by
  rw [Word.verified_eq] at h
  obtain ⟨a,_,hi,_,ha,_⟩ := Word.catalog_spec h
  rw [← ha]
  exact hi

end AggregateModel
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateModel
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound4
open AggregateDual AggregateRates

/-! The five linear destinations. A refund of type -2 and the two large
multi-hit keys still lead to the empty tag. Enlarge only their exposure
column, not the rest of the row. -/
noncomputable def slots : List Hit → List Nat
  | [] => [4]
  | [_] => [0,1,2,3]
  | _::_::_ => [0]

noncomputable def route (key : Int) : Nat :=
  if key = 0 then 4 else if 0 < key ∧ key < 4 then key.toNat else 0

noncomputable def dest (t : Tag) (k a : Nat) : Tag :=
  if a = 0 then [] else update t (k + if a = 4 then 0 else a)

theorem nd_slots (h : List Hit) : (slots h).Nodup := by
  match h with
  | [] | [_] | _::_::_ => simp only [slots]; decide +kernel

theorem target_eq (t : Tag) (k : Nat) (key : Int) :
    target t k key = dest t k (route key) := by
  unfold target dest route
  by_cases h : key < 0
  · rw [if_pos h,if_neg (by omega : ¬ key = 0),
      if_neg (by omega : ¬ (0 < key ∧ key < 4)),if_pos rfl]
  rw [if_neg h]
  by_cases h0 : key = 0
  · subst key
    rfl
  rw [if_neg h0]
  by_cases hh : 0 < key ∧ key < 4
  · rw [if_pos hh,if_neg (by omega : ¬ key.toNat = 0),if_neg (by omega : ¬ key.toNat = 4)]
  rw [if_neg hh,if_pos rfl]
  unfold update
  rw [if_pos (by omega : k+key.toNat ≥ 4)]

theorem clear_of (f : Line) (h : f.key = -1) : decide (route f.key = 0) = true := by
  rw [h]
  decide +kernel

noncomputable def Appropriate (hs : List Hit) (f : Line) : Prop :=
  route f.key ∈ slots hs ∧ decide (f.role = 0) = decide (route f.key = 4)

theorem single_ok (h : Hit) (b : SingletonBill) {f : Line} (hf : f ∈ b.lines) :
    Appropriate [h] f := by
  obtain ⟨hf,_⟩ := List.mem_filter.mp hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨by change 1 ∈ [0,1,2,3]; decide,rfl⟩
  · exact ⟨by change 2 ∈ [0,1,2,3]; decide,rfl⟩
  · exact ⟨by change 3 ∈ [0,1,2,3]; decide,rfl⟩
  cases he : b.keep <;> exact ⟨by change 0 ∈ [0,1,2,3]; decide,rfl⟩

theorem single_fees_ok (x : Hit) (e q h m mode r : Nat) (fine : Bool) {f : Line}
    (hf : f ∈ singleFees e q h m mode r fine) : Appropriate [x] f := by
  unfold singleFees at hf
  dsimp only at hf
  split at hf
  · obtain rfl := List.mem_singleton.mp hf
    exact ⟨by change 0 ∈ [0,1,2,3]; decide,rfl⟩
  exact single_ok x _ hf

theorem many_ok (x y : Hit) (xs : List Hit) (cs : List Charges) {f : Line}
    (hf : f ∈ manyFees cs) : Appropriate (x::y::xs) f := by
  unfold manyFees at hf
  dsimp only at hf
  split at hf
  · obtain rfl := List.mem_singleton.mp hf
    exact ⟨List.mem_singleton.mpr rfl,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl <;> exact ⟨List.mem_singleton.mpr rfl,rfl⟩

theorem fees_ok (j q : Nat) (t : Tag) (r : Profile) {f : Line} (hf : f ∈ fees j q t r) :
    Appropriate r.hits f := by
  unfold fees at hf
  cases hh : r.hits with
  | nil =>
    rw [hh] at hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨List.mem_singleton.mpr rfl,rfl⟩
  | cons x xs =>
    cases xs with
    | nil =>
      rw [hh] at hf
      exact single_fees_ok x _ _ _ _ _ _ _ hf
    | cons y ys =>
      rw [hh] at hf
      exact many_ok x y ys _ hf

noncomputable def ticketSum (fs : List Line) (a : Nat) :=
  collect fs (fun f => if a = route f.key then f.amount else 0)

theorem sum_cash (fs : List Line) (a : Nat) :
    amount Q192 (ticketSum fs a) =
      collect fs fun f => if a = route f.key then amount Q192 f.amount else 0 := by
  induction fs with
  | nil => exact amt_zero _
  | cons f fs ih =>
    change amount Q192 ((if a = route f.key then f.amount else 0)+ticketSum fs a) =
      (if a = route f.key then amount Q192 f.amount else 0)+_
    rw [amt_add,ih]
    split
    · rfl
    rw [amt_zero] <;> rfl

theorem gather_tickets (j q : Nat) (t : Tag) (r : Profile) (v : Nat → Rat) :
    collect (fees j q t r) (fun f => amount Q192 f.amount * v (route f.key)) =
      collect (slots r.hits) fun a => amount Q192 (ticketSum (fees j q t r) a) * v a := by
  simp only [sum_cash,← sum_right]
  rw [sum_swap]
  apply eq_sum
  intro f hf
  refine Eq.trans (select_sum _ (nd_slots _) _ (fees_ok _ _ _ _ hf).1
    (fun a => amount Q192 f.amount * v a)).symm ?_
  apply eq_sum
  intro a _
  split
  · rfl
  exact (Rat.zero_mul _).symm

theorem gather_prices (j q : Nat) (t : Tag) (r : Profile) (D : Nat → Price) :
    Price.sum (fees j q t r) (fun f => (D (route f.key)).scale (amount Q192 f.amount)) =
      Price.sum (slots r.hits) fun a => (D a).scale (amount Q192 (ticketSum (fees j q t r) a)) := by
  unfold Price.sum Price.scale
  congr 1
  · exact gather_tickets j q t r (fun i => (D i).live)
  · exact gather_tickets j q t r (fun i => (D i).paid)
  exact gather_tickets j q t r (fun i => (D i).first)

end AggregateModel
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateModel
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window
open A156.RowsClosed.WindowSound4 (Line Hit)
open AggregateDual AggregateRates AggregateMoment

/-- The tariff depends on the incoming group and the hit sequence, but not
on either the outgoing count or the multiplicity of this profile. -/
abbrev Tariff := Bool → Nat → Tag → List Hit → Nat → Rat → Rat
noncomputable def Proper (F : Tariff) : Prop :=
  ∀ (inc : Bool) i t hs a, a ∈ slots hs → Positive (F inc i t hs a)
noncomputable def Covers (b : Band) (w : Kind) (j : Nat) (F : Tariff) : Prop :=
  ∀ q ∈ b.indices, ∀ t ∈ tags, ∀ r ∈ Word.verified w, ∀ a ∈ slots r.hits,
    amount Q192 (ticketSum (fees j (max 5 q) t r) a) ≤
      F r.inc r.i t r.hits a (b.atPoint q)

/-- Unit bill, excluding the variable fee. The next count can be used
without any reference to the sampling degree. -/
noncomputable def basisPrice (b : Band) (w : Kind) (j : Nat) (D : Field) (r : Profile) (t : Tag) (a : Nat)
    (x : Rat) :=
  (unitPrice j r.first (decide (a = 4)) (D r.inc (dest t r.k a) r.n)).scale
    (rate b w r t (decide (a = 0)) x)

theorem basis_good {Z : Curve} (h : Good Z) (b : Band) (w : Kind) (j : Nat)
    {r : Profile} (hr : r ∈ Word.verified w) (t : Tag) (a : Nat) :
    Poly (fun x => basisPrice b w j (Z x) r t a x) :=
  ((h _ _ _).unitPrice ..).scale (rate_pos (verified_i w hr) ..)

theorem line_le {Z : Curve} (h : Good Z) (b : Band) (w : Kind) (j q : Nat)
    {r : Profile} (hr : r ∈ Word.verified w) (t : Tag)
    {f : Line} (hf : f ∈ fees j (max 5 q) t r) :
    (pullLine j (max 5 q) (basis w) t r f
      (lift (max 5 q) (Z (b.atPoint q)) r.inc (target t r.k f.key) r.n)).Above
    (((basisPrice b w j (Z (b.atPoint q)) r t (route f.key) (b.atPoint q)).scale
      (amount Q192 f.amount)).scale (combinations (max 5 q) r.i:Rat)) := by
  rw [lift,pull_scale,target_eq,(fees_ok _ _ _ _ hf).2,basisPrice,scale_scale,scale_scale]
  rw [Rat.mul_assoc _ (amount Q192 f.amount),Rat.mul_comm (amount Q192 f.amount),← Rat.mul_assoc]
  apply scale_le
  · exact ((h _ _ _).unitPrice ..).nn (point_nn ..)
  exact Rat.mul_le_mul_of_nonneg_right
    (covers (verified_i w hr) b w q t _ f (clear_of f)) (factor_bound _).nonneg

noncomputable def priceRow (b : Band) (w : Kind) (j : Nat) (F : Tariff) (D : Field) (r : Profile)
    (t : Tag) (x : Rat) :=
  if j ≠ 0 ∨ r.inc = false then
    Price.sum (slots r.hits) fun a =>
      (basisPrice b w j D r t a x).scale (F r.inc r.i t r.hits a x)
  else Price.blank

theorem row_good {Z : Curve} (h : Good Z) (b : Band) (w : Kind) (j : Nat)
    {F : Tariff} (hp : Proper F) {r : Profile} (hr : r ∈ Word.verified w) (t : Tag) :
    Poly (fun x => priceRow b w j F (Z x) r t x) := by
  unfold priceRow
  split
  · exact Poly.sum (f:=fun a x => (basisPrice b w j (Z x) r t a x).scale
      (F r.inc r.i t r.hits a x))
      (fun a ha => (basis_good h b w j hr t a).scale (hp _ _ _ _ _ ha))
  exact Poly.blank

theorem row_le {Z : Curve} (h : Good Z) {b : Band} {w : Kind} {j q : Nat}
    {F : Tariff} (hp : Proper F) (hc : Covers b w j F) (hq : q ∈ b.indices)
    {r : Profile} (hr : r ∈ Word.verified w) {t : Tag} (ht : t ∈ tags) :
    (takeRow w j (max 5 q) (lift (max 5 q) (Z (b.atPoint q))) r t).Above
      ((priceRow b w j F (Z (b.atPoint q)) r t (b.atPoint q)).scale
        (combinations (max 5 q) r.i:Rat)) := by
  have nn := point_nn b q
  by_cases hu : accept j (max 5 q) r
  · have hu' : j ≠ 0 ∨ r.inc = false := by
      simp only [accept,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true'] at hu
      exact hu.2
    rw [takeRow,if_pos hu,priceRow,if_pos hu']
    let D := fun a => basisPrice b w j (Z (b.atPoint q)) r t a (b.atPoint q)
    refine Price.Above.trans (b:=(Price.sum (fees j (max 5 q) t r)
      (fun f => (D (route f.key)).scale (amount Q192 f.amount))).scale
        (combinations (max 5 q) r.i:Rat)) ?_ ?_
    · rw [sum_scale]
      exact Price.Above.sum (fun f hf => line_le h b w j q hr t hf)
    rw [gather_prices]
    apply Price.Above.scale _ Rat.natCast_nonneg
    exact Price.Above.sum fun a ha =>
      scale_le ((basis_good h b w j hr t a).nn nn) (hc q hq _ ht _ hr _ ha)
  rw [takeRow,if_neg hu]
  have hd := (row_good h b w j hp hr t).nn nn
  have he := Price.Above.scale hd (Rat.natCast_nonneg (a:=combinations (max 5 q) r.i))
  rwa [blank_scale] at he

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
    {F : Tariff} (hp : Proper F) (hc : Covers b w j F) (hq : q ∈ b.indices) :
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
end AggregateModel
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateGrowth
open A156.C4 A156.RowsClosed.Calendar8
open AggregateBasis

/-- Comparison with homogeneous scaling of degree k. -/
noncomputable def Grows (q B k x y : Nat) : Prop := x * B^k ≤ y * q^k

variable {q B k d x y z a b u v : Nat}

theorem Grows.weaken (hq : q ≤ B) (hp : 0 < q) (hd : d ≤ k) (h : Grows q B k x y) :
    Grows q B d x y := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hp (n:=k-d))
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)) ?_
  rw [Nat.mul_assoc,Nat.mul_assoc y,← Nat.pow_add,← Nat.pow_add,Nat.add_sub_of_le hd]
  exact h

theorem Grows.const (q B x : Nat) : Grows q B 0 x x := Nat.le_refl _

theorem Grows.times (h : Grows q B k x y) (g : Grows q B d a b) :
    Grows q B (k+d) (x*a) (y*b) := by
  unfold Grows
  rw [Nat.pow_add,Nat.pow_add]
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul h g) (Nat.le_of_eq ?_)) <;>
    ac_rfl

theorem Grows.right (h : Grows q B k x y) (a : Nat) : Grows q B k (x*a) (y*a) :=
  h.times (.const ..)

theorem Grows.left (h : Grows q B k x y) (a : Nat) : Grows q B k (a*x) (a*y) := by
  rw [Nat.mul_comm a x,Nat.mul_comm a y]
  exact h.right a

theorem Grows.cancel (ha : 0 < a) (h : Grows q B k (x*a) (y*a)) : Grows q B k x y := by
  unfold Grows at h
  rw [Nat.mul_right_comm x a,Nat.mul_right_comm y a] at h
  exact Nat.le_of_mul_le_mul_right h ha

theorem Grows.add (h : Grows q B k x y) (g : Grows q B k a b) :
    Grows q B k (x+a) (y+b) := by
  unfold Grows
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add h g

theorem Grows.range {f g : Nat → Nat} (hu : u ≤ v)
    (h : ∀ i, i < u → Grows q B k (f i) (g i)) :
    Grows q B k (collect (List.range u) f) (collect (List.range v) g) := by
  have aux {is js : List Nat} (hs : is <+: js)
      (hh : ∀ i ∈ is, Grows q B k (f i) (g i)) :
      Grows q B k (collect is f) (collect js g) := by
    obtain ⟨tail,rfl⟩ := hs
    induction is with
    | nil =>
      change 0 * B^k ≤ _ * q^k
      rw [Nat.zero_mul]; exact Nat.zero_le _
    | cons i is ih =>
      exact (hh i (by simp)).add (ih (fun a ha => hh a (List.mem_cons_of_mem _ ha)))
  have he : List.range u <+: List.range v := by
    refine ⟨(List.range (v-u)).map (u + ·),?_⟩
    rw [← List.range_add,Nat.add_sub_of_le hu]
  exact aux he (fun i hi => h i (List.mem_range.mp hi))

theorem sum_left (is : List Nat) (a : Nat) (f : Nat → Nat) :
    a * collect is f = collect is (fun i => a * f i) := by
  induction is with
  | nil => exact Nat.mul_zero a
  | cons i is ih =>
    change a*(f i+collect is f) = a*f i+collect is (fun j => a*f j)
    rw [Nat.mul_add,ih]

theorem sum_right (is : List Nat) (f : Nat → Nat) (a : Nat) :
    collect is f * a = collect is (fun i => f i * a) := by
  rw [Nat.mul_comm,sum_left]
  simp only [Nat.mul_comm a]

theorem grows_sub (h : q ≤ B) (s : Nat) : Grows q B 1 (q-s) (B-s) := by
  unfold Grows
  rw [Nat.pow_one,Nat.pow_one,Nat.sub_mul,Nat.sub_mul,Nat.mul_comm q]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h) _

theorem grows_fall (h : q ≤ B) (s m : Nat) :
    Grows q B m (falling (q-s) m) (falling (B-s) m) := by
  induction m with
  | zero => exact .const .. 
  | succ m ih =>
    rw [falling,falling,Nat.sub_sub,Nat.sub_sub,Nat.add_comm m 1]
    exact (grows_sub h (s+m)).times ih

theorem grows_choose (h : q ≤ B) (s m : Nat) :
    Grows q B m (combinations (q-s) m) (combinations (B-s) m) := by
  apply Grows.cancel (natFact_pos m)
  rw [combinations_eq,combinations_eq,coefficients,coefficients]
  exact grows_fall h s m

theorem grows_two (h : q ≤ B) (n l i : Nat) (hi : i ≤ n+l) :
    Grows q B (n+l-i) (combinations B i * (combinations q n * combinations (q-n) l))
      (combinations q i * (combinations B n * combinations (B-n) l)) := by
  apply Grows.cancel (combinations_positive hi)
  rw [Nat.mul_assoc,Nat.mul_assoc (combinations q i),exchange q n l i hi,exchange B n l i hi]
  have hd := ((grows_choose h i (n+l-i)).left (combinations q i * combinations B i)).right
    (combinations (n+l) n)
  refine Eq.mp ?_ hd
  congr 1 <;> ac_rfl

end AggregateGrowth
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateGrowth
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound1
open AggregateBasis

variable {q B k d x y z a b u v : Nat}

theorem grows_tail (h : q ≤ B) (hp : 0 < q) (s k x y : Nat) (hs : s ≤ q) :
    Grows q B k (largeTail (q-s) k x y * y^(B-q)) (largeTail (B-s) k x y) := by
  by_cases hk : k = 0
  · subst k
    unfold largeTail
    simp only [if_true,Grows,Nat.pow_zero,Nat.mul_one]
    have he := Nat.mul_le_mul_left ((x+y)^(q-s))
      (Nat.pow_le_pow_left (Nat.le_add_left y x) (B-q))
    rw [← Nat.pow_add,show q-s+(B-q)=B-s by omega] at he
    exact he
  unfold largeTail
  rw [if_neg hk,if_neg hk,sum_right]
  apply Grows.range (by omega)
  intro i hi
  rw [Nat.mul_assoc _ (y^_),← Nat.pow_add,show q-s-(k+i)+(B-q) = B-s-(k+i) by omega]
  exact (((grows_choose h s (k+i)).weaken h hp (by omega : k ≤ k+i)).right _).right _

noncomputable def denStep (w : Kind) := divisor w * (basis w).size

theorem arrange (a b c d e f g : Nat) :
    d * (a * (b*c) * (e*f)) * g = a * (b * (d * (c*g*e))) * f := by ac_rfl

theorem arrange2 (a b c d e g : Nat) :
    d * (a * (b*c) * e) * g = a * (b * (d * (c*g*e))) := by ac_rfl

theorem grows_line (w : Kind) (h : q ≤ B) (hp : 0 < q) (n i l : Nat) (hl : n+l ≤ q) :
    Grows q B (7-i)
      (combinations B i * (combinations q n * (liveNames w n (i-l) * newNames w q n l)) *
        denStep w^(B-q))
      (combinations q i * (combinations B n * (liveNames w n (i-l) * newNames w B n l))) := by
  by_cases hi : i ≤ n+l
  · have he := ((grows_two h n l i hi).times
      (grows_tail h hp (n+l) (7-n-l) (counts w).startLeave (denStep w) hl)).weaken h hp
       (by omega : 7-i ≤ n+l-i+(7-n-l))
    have hd := (he.left (liveNames w n (i-l))).right ((counts w).startStay^l)
    unfold newNames
    simp only [Nat.sub_sub,denStep] at *
    rw [arrange,arrange2] at hd
    exact hd
  have hz : liveNames w n (i-l) = 0 := by
    unfold liveNames; rw [if_pos (by omega : n < i-l)]
  simp only [hz,Nat.zero_mul,Nat.mul_zero,Grows,Nat.le_refl]

theorem grows_high (w : Kind) (h : q ≤ B) (hp : 0 < q) (n i : Nat) (hn : n ≤ q) :
    Grows q B (7-i)
      (combinations B i * (combinations q n * highNum w q n i) * denStep w^(B-q))
      (combinations q i * (combinations B n * highNum w B n i)) := by
  unfold highNum
  rw [sum_left,sum_left,sum_left,sum_left,sum_right]
  apply Grows.range (by omega)
  intro l hl
  exact grows_line w h hp n i l (by omega)

theorem denStep_pos (w : Kind) : 0 < denStep w := by cases w <;> decide +kernel

theorem highDen_step (w : Kind) (h : q ≤ B) (n : Nat) (hn : n ≤ q) :
    highDen w B n = highDen w q n * denStep w ^ (B-q) := by
  unfold highDen denStep
  rw [Nat.mul_pow]
  symm
  calc
    _ = ((basis w).size^q*(basis w).size^(B-q)) *
          (divisor w^(q-n)*divisor w^(B-q)) := by ac_rfl
    _ = _ := by
      rw [← Nat.pow_add,← Nat.pow_add,Nat.add_sub_of_le h,show q-n+(B-q)=B-n by omega]

theorem Grows.rational (hb : 0 < B) (hc : 0 < a) (hd : 0 < b) (hz : 0 < z)
    (h : Grows q B k (a*x*z) y) :
    amount b x ≤ amount (a*(b*z)) y * amount (B^k) (q^k) := by
  have hb' := Nat.pow_pos hb (n:=k)
  have ha := Nat.mul_pos hc (Nat.mul_pos hd hz)
  rw [amt_mul _ _ ha hb']
  refine Rat.le_trans ?_ (AggregateMoment.amount_mono (Nat.mul_pos ha hb') h)
  rw [Nat.mul_assoc a x,← amt_mul _ _ ha hb',← amt_mul _ _ hc (Nat.mul_pos hd hz),
    ← amt_mul _ _ hd hz,amt_self hb',amt_self hc,amt_self hz,Rat.one_mul,Rat.mul_one,Rat.mul_one] <;> exact Rat.le_refl

/-- A single normalized matrix for every degree at most B. -/
noncomputable def upper (w : Kind) (B n i : Nat) :=
  amount (combinations B i * highDen w B n) (combinations B n * highNum w B n i) *
    amount (adjust w i) (adjust w n)

theorem upper_nn (w : Kind) {B i : Nat} (hi : i ≤ B) (n : Nat) : 0 ≤ upper w B n i :=
  Rat.mul_nonneg (amt_nn _ (Nat.mul_pos (combinations_positive hi) (highDen_pos ..)))
    (amt_nn _ (adjust_pos ..))

theorem overflow_le (w : Kind) (h : q ≤ B) (hp : 0 < q) {n i : Nat}
    (hn : n ≤ q) (hi : i ≤ q) :
    (combinations q n:Rat) * overflow w q n i ≤
      (combinations q i:Rat) * (upper w B n i * amount (B^(7-i)) (q^(7-i))) := by
  have ht := (grows_high w h hp n i hn).rational (Nat.lt_of_lt_of_le hp h)
    (combinations_positive (Nat.le_trans hi h)) (highDen_pos w q n)
    (Nat.pow_pos (denStep_pos w))
  rw [← highDen_step w h n hn,← put_cast,← put_cast] at ht
  unfold overflow upper
  have swap (u v x y : Rat) : u * (v * x * y) = u * v * y * x := by grind
  rw [← Rat.mul_assoc,swap (combinations q i:Rat)]
  exact Rat.mul_le_mul_of_nonneg_right ht (amt_nn _ (adjust_pos ..))

end AggregateGrowth
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateModel
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open AggregateDual AggregateMoment AggregateRates

noncomputable def stretch (b : Band) (i : Nat) (x : Rat) :=
  available b 0 x ^ (7-i) * amount (80^(7-i)) 1

theorem stretch_pos (b : Band) (i : Nat) : Positive (stretch b i) :=
  ((available_pos b 0).pow (7-i)).mul (.const _ (amt_nn _ (Nat.pow_pos (by decide : 0 < 80))))

theorem stretch_exact {b : Band} {q : Nat} (hq : q ∈ b.indices) (i : Nat) :
    stretch b i (b.atPoint q) = amount (80^(7-i)) (max 5 q ^ (7-i)) := by
  have hs : b.shift ≤ max 5 q := by have := (Band.limits hq).1; unfold Band.shift; omega
  rw [stretch,available,move_point,Nat.sub_zero,← Rat.natCast_add,Nat.add_sub_of_le hs,
    ← Rat.natCast_pow,AggregateBasis.put_cast,Nat.mul_one]

noncomputable def penalty (j q : Nat) := if j = 0 then 0 else amount Q192 (prior j q)
noncomputable def DebtFits (b : Band) (j : Nat) (P : Rat → Rat) : Prop :=
  Positive P ∧ ∀ q ∈ b.indices, penalty j (max 5 q) ≤ P (b.atPoint q)

noncomputable def restart (d : Rat) (D : Field) (n : Nat) :=
  (D false [] n).paid+(D false [] n).first+d*((D true [] n).paid+(D true [] n).first)

theorem restart_pos {Z : Curve} (h : Good Z) {P : Rat → Rat} (hp : Positive P)
    (n : Nat) : Positive (fun x => restart (P x) (Z x) n) :=
  ((h false [] n).2.1.add (h false [] n).2.2).add
    (hp.mul ((h true [] n).2.1.add (h true [] n).2.2))

theorem reset_exact (j q : Nat) (D : Field) (n : Nat) :
    reset j q (lift q D) n = (combinations q n:Rat) * restart (penalty j q) D n := by
  simp only [reset,lift,Price.scale,restart,penalty]
  split <;> grind

theorem reset_le {Z : Curve} (h : Good Z) {b : Band} {j q : Nat}
    {P : Rat → Rat} (hp : DebtFits b j P) (hq : q ∈ b.indices) (n : Nat) :
    reset j (max 5 q) (lift (max 5 q) (Z (b.atPoint q))) n ≤ (combinations (max 5 q) n:Rat) *
      restart (P (b.atPoint q)) (Z (b.atPoint q)) n := by
  rw [reset_exact,restart,restart]
  have hc := (h true [] n).nn (point_nn b q)
  exact Rat.mul_le_mul_of_nonneg_left
    (rat_add_le_add_ws Rat.le_refl (Rat.mul_le_mul_of_nonneg_right (hp.2 q hq)
      (Rat.add_nonneg hc.2.1 hc.2.2))) Rat.natCast_nonneg

noncomputable def highCoefficient (w : Kind) (i n : Nat) :=
  AggregateGrowth.upper w 80 n i

noncomputable def highSum (b : Band) (w : Kind) (P : Rat → Rat) (D : Field) (i : Nat) (x : Rat) :=
  stretch b i x * collect (active 79) fun n => highCoefficient w i n * restart (P x) D n

noncomputable def high (b : Band) (w : Kind) (P : Rat → Rat) (D : Field) (x : Rat) : Field :=
  fun debt _ i => if debt ∨ 79 < i then Price.blank else
    let p := highSum b w P D i x
    ⟨p,p,0⟩

theorem coeff_nn (w : Kind) {i : Nat} (hi : i ≤ 79) (n : Nat) :
    0 ≤ highCoefficient w i n := AggregateGrowth.upper_nn w (by omega) n

theorem high_good {Z : Curve} (h : Good Z) (b : Band) (w : Kind)
    {P : Rat → Rat} (hp : Positive P) : Good (fun x => high b w P (Z x) x) := by
  intro debt _ i
  simp only [high]
  split
  · exact Poly.blank
  next hd =>
    have hi : i ≤ 79 := Nat.le_of_not_gt (fun h => hd (Or.inr h))
    have v : Positive (fun x => highSum b w P (Z x) i x) :=
      (stretch_pos b i).mul (Positive.sum
        (f:=fun n x => highCoefficient w i n * restart (P x) (Z x) n)
        (fun n _ => (Positive.const _ (coeff_nn w hi n)).mul (restart_pos h hp n)))
    exact ⟨v,v,.const 0 Rat.le_refl⟩

theorem sum_longer {m k : Nat} (hk : m ≤ k) {f g : Nat → Rat}
    (h : ∀ n, n ≤ m → f n ≤ g n) (hn : ∀ n, 0 ≤ g n) :
    collect (active m) f ≤ collect (active k) g := by
  rw [← cut hk f]
  apply mono_sum
  intro i _
  split
  · next hi => exact h i hi
  exact hn i

theorem high_sum_le {Z : Curve} (h : Good Z) {b : Band} {j q i : Nat} (w : Kind)
    (hl : b.start+b.len ≤ 80) {P : Rat → Rat} (hp : DebtFits b j P) (hq : q ∈ b.indices)
    (hi : i ≤ max 5 q) :
    collect (active (max 5 q)) (fun n => overflow w (max 5 q) n i *
      reset j (max 5 q) (lift (max 5 q) (Z (b.atPoint q))) n) ≤
      (combinations (max 5 q) i:Rat) * highSum b w P (Z (b.atPoint q)) i (b.atPoint q) := by
  have hl' := (Band.limits hq).2
  have hk : max 5 q ≤ 79 := by omega
  have nn := point_nn b q
  have hd (n : Nat) := (restart_pos h hp.1 n).nn nn
  rw [highSum,← sum_left,← sum_left]
  apply sum_longer hk
  · intro n hn
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (reset_le h hp hq n)
      (overflow_bound ..).nonneg) ?_
    have hu := AggregateGrowth.overflow_le w (by omega : max 5 q ≤ 80) (by omega) hn hi
    rw [← stretch_exact hq i] at hu
    have perm (a c d r : Rat) : a*(c*(d*r)) = a*(d*c)*r := by grind
    rw [← Rat.mul_assoc,Rat.mul_comm (overflow _ _ _ _),perm]
    exact Rat.mul_le_mul_of_nonneg_right hu (hd n)
  exact fun n => Rat.mul_nonneg Rat.natCast_nonneg
    (Rat.mul_nonneg ((stretch_pos b i).nn nn) (Rat.mul_nonneg (coeff_nn w (by omega) n) (hd n)))

theorem high_le {Z : Curve} (h : Good Z) {b : Band} {j q : Nat} (w : Kind)
    (hl : b.start+b.len ≤ 80) {P : Rat → Rat} (hp : DebtFits b j P) (hq : q ∈ b.indices) :
    Above (max 5 q)
      (highBack w j (max 5 q) (lift (max 5 q) (Z (b.atPoint q))))
      (lift (max 5 q) (high b w P (Z (b.atPoint q)) (b.atPoint q))) := by
  intro debt t _ i hi
  have hl' := (Band.limits hq).2
  have hn : ¬ 79 < i := by omega
  cases debt with
  | true =>
    unfold highBack
    simp only [lift,high,true_or,if_true,blank_scale]
    exact .refl _
  | false =>
    unfold highBack
    simp only [lift,high,Bool.false_eq_true,if_false,false_or,if_neg hn]
    have hu := high_sum_le h w hl hp hq hi
    exact ⟨hu,hu,show (0:Rat) ≤ _ * 0 by rw [Rat.mul_zero] <;> exact Rat.le_refl⟩
end AggregateModel
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateModel
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window
open AggregateDual AggregateMoment AggregateRates

noncomputable def amounts (r : PriceRoot) : Price :=
  let a := collect (List.range 6) (fun i => amount Q192 (r.left i))
  let b := collect (List.range 6) (fun i => amount Q192 (surcharge r i))
  ⟨a,a+amount Q192 r.direct,b⟩

noncomputable def discount (u n : Nat) := amount (siteDen u ^ n) 1

theorem site_pos (u : Nat) : 0 < siteDen u := by
  unfold siteDen; split <;> decide

theorem discount_nn (u n : Nat) : 0 ≤ discount u n := amt_nn _ (Nat.pow_pos (site_pos _))

theorem cancel_paths (u q : Nat) (s : Start) (h : s.n ≤ q) (k : Nat) :
    amount (massDen u q) (paths u q s * k) =
      (combinations q s.n:Rat) * (discount u s.n * amount Q192 k) := by
  have hs := site_pos u
  have hq : 0 < Q192 := Nat.two_pow_pos _
  have hx : (siteDen u ^ s.n) * (siteDen u ^ (q-s.n)) = siteDen u ^ q := by
    rw [← Nat.pow_add,Nat.add_sub_of_le h]
  have eq := amt_mul 1 (siteDen u ^ (q-s.n)) (Nat.pow_pos hs (n:=s.n))
    (Nat.pow_pos hs (n:=q-s.n))
  rw [Nat.one_mul,amt_self (Nat.pow_pos hs),Rat.mul_one] at eq
  unfold paths
  rw [Nat.mul_assoc,← AggregateBasis.put_cast]
  unfold massDen
  rw [← amt_mul _ _ (Nat.pow_pos hs) hq,discount,← hx,eq]

theorem root_cancel (u q : Nat) (s : Start) (h : s.n ≤ q) (c : RootFee) :
    rootPrice u q c s =
      ((amounts (quoteAt c u q s)).scale (discount u s.n)).scale (combinations q s.n:Rat) := by
  unfold rootPrice directWeight attempt
  simp only [amounts,cancel_paths u q s h,
    sum_left,Price.scale,Rat.mul_add]

abbrev Panel := Tag → Nat → Rat → Price

noncomputable def Funds (b : Band) (c : RootFee) (u : Nat) (R : Panel) : Prop :=
  (∀ t n, Poly (R t n)) ∧ ∀ q ∈ b.indices, ∀ t ∈ tags, ∀ n, n ≤ cap t (max 5 q) →
    (amounts (quoteAt c u (max 5 q) ⟨n,t⟩)).Above (R t n (b.atPoint q))

noncomputable def beginAt (u : Nat) (R : Panel) : Curve := fun x debt t n =>
  if debt ∨ (6 < n ∧ t ≠ []) then Price.blank else (R t n x).scale (discount u n)

theorem first_good {b : Band} {c : RootFee} {u : Nat} {R : Panel} (h : Funds b c u R) :
    Good (beginAt u R) := by
  intro debt t n
  simp only [beginAt]
  split
  · exact Poly.blank
  exact (h.1 t n).scale (.const _ (discount_nn ..))

theorem first_le {b : Band} {c : RootFee} {u q : Nat} {R : Panel} (h : Funds b c u R)
    (hq : q ∈ b.indices) :
    Above (max 5 q) (terminal u (max 5 q) c) (lift (max 5 q) (beginAt u R (b.atPoint q))) := by
  intro debt t ht n hn
  by_cases hd : debt ∨ (6 < n ∧ t ≠ [])
  · rw [lift,beginAt,if_pos hd,blank_scale]
    unfold terminal
    split
    · exact .refl _
    next h0 =>
      obtain ⟨hg,hne⟩ := hd.resolve_left h0
      have hc : ¬ n ≤ cap t (max 5 q) := by unfold cap; rw [if_neg hne]; omega
      rw [if_neg hc]
      exact .refl _
  have h0 : ¬ debt = true := fun e => hd (Or.inl e)
  have hc : n ≤ cap t (max 5 q) := by
    unfold cap; split
    · exact hn
    next hne =>
      have hs : ¬ 6 < n := fun hg => hd (Or.inr ⟨hg,hne⟩)
      omega
  unfold terminal
  rw [lift,beginAt,if_neg hd,if_neg h0,if_pos hc,
    root_cancel _ _ _ (show (Start.mk n t).n ≤ max 5 q from hn)]
  exact ((h.2 q hq t ht n hc).scale (discount_nn ..)).scale Rat.natCast_nonneg
end AggregateModel
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

noncomputable section
namespace AggregateModel
open A156.C4 A156.RowsClosed.Calendar8
open AggregateDual AggregateMoment

structure Inputs where
  panel : Owner → Panel
  tariff : Nat → Tariff
  debt : Nat → Rat → Rat

structure Fits (b : Band) (c : RootFee) (e : Inputs) : Prop where
  terminal : ∀ u, Funds b c (width u) (e.panel u)
  proper : ∀ j ∈ 0::common, Proper (e.tariff j)
  fees : ∀ u : Owner, ∀ j ∈ 0::common, Covers b (kind (width u) j) j (e.tariff j)
  resets : ∀ j ∈ 0::common, DebtFits b j (e.debt j)

noncomputable def advance (b : Band) (e : Inputs) (w : Kind) (j : Nat) (D : Field) (x : Rat) : Field :=
  plus (AggregateModel.high b w (e.debt j) D x) (AggregateModel.ordinary b w j (e.tariff j) D x)

noncomputable def run (b : Band) (e : Inputs) (u : Owner) (x : Rat) : Field :=
  common.foldr (fun j D => advance b e (kind 32 j) j D x)
    (advance b e (kind (width u) 0) 0 (beginAt (width u) (e.panel u) x) x)

noncomputable def model (E : Band → Inputs) : Model :=
  fun b u x => (AggregateModel.run b (E b) u x false [0,0,0,0] 0).live

noncomputable def Tracks (b : Band) (A : Nat → Field) (Z : Curve) : Prop :=
  Good Z ∧ ∀ q ∈ b.indices, Above (max 5 q) (A (max 5 q)) (lift (max 5 q) (Z (b.atPoint q)))

theorem Tracks.step {b : Band} {c : RootFee} {e : Inputs} (hl : b.start + b.len ≤ 80)
    (he : Fits b c e) (u : Owner) {j : Nat} (hj : j ∈ 0::common)
    {A : Nat → Field} {Z : Curve} (h : Tracks b A Z) :
    Tracks b (fun q => back Word.verified (width u) q j (A q))
      (fun x => advance b e (kind (width u) j) j (Z x) x) := by
  constructor
  · intro debt t i
    exact (high_good h.1 b (kind (width u) j) (he.resets _ hj).1 debt t i).plus
      (ordinary_good h.1 b _ j (he.proper _ hj) debt t i)
  intro q hq debt t ht i hi
  refine (back_mono (h.2 q hq) Word.verified (width u) j debt t ht i hi).trans ?_
  simp only [lift,advance,plus,scale_plus]
  exact (high_le h.1 _ hl (he.resets _ hj) hq debt t ht i hi).plus
    (ordinary_le h.1 (he.proper _ hj) (he.fees u _ hj) hq debt t ht i hi)

noncomputable def exactField (c : RootFee) (u : Owner) (q : Nat) : Field :=
  common.foldr (back Word.verified 32 q)
    (back Word.verified (width u) q 0 (terminal (width u) q c))

theorem dominates (c : RootFee) (u : Owner) (q : Nat) :
    A156.RowsClosed.Calendar8.law Word.verified c u q ≤
    (exactField c u q false [0,0,0,0] 0).live := by
  unfold A156.RowsClosed.Calendar8.law exactField
  refine Rat.le_trans (total_le ..) ?_
  rw [common_prefix,back_exact _ _ _ _ _ _ (before_supported Word.verified q)]
  unfold before
  rw [sweep_exact _ _ _ _ _ _ (initial_supported _),value_initial] <;> exact Rat.le_refl

theorem track_run {b : Band} {c : RootFee} {e : Inputs} (hl : b.start + b.len ≤ 80)
    (he : Fits b c e) (u : Owner) :
    Tracks b (exactField c u) (AggregateModel.run b e u) := by
  have start : Tracks b (fun q => terminal (width u) q c) (beginAt (width u) (e.panel u)) :=
    ⟨first_good (he.terminal u),fun _ hq => first_le (he.terminal u) hq⟩
  have zero := start.step hl he u (j:=0) List.mem_cons_self
  suffices ∀ js : List Nat, (∀ j ∈ js, j ∈ common) →
      Tracks b (fun q => js.foldr (back Word.verified 32 q)
        (back Word.verified (width u) q 0 (terminal (width u) q c)))
        (fun x => js.foldr (fun j D => advance b e (kind 32 j) j D x)
          (advance b e (kind (width u) 0) 0 (beginAt (width u) (e.panel u) x) x))
    from this common (fun _ h => h)
  intro js
  induction js with
  | nil => exact fun _ => zero
  | cons j js ih =>
    intro hj
    exact (ih (fun i hi => hj i (List.mem_cons_of_mem _ hi))).step hl he .u32
      (List.mem_cons_of_mem _ (hj _ (List.mem_cons_self ..)))

theorem applies {s : List Scheme} {c : RootFee} {E : Band → Inputs}
    (limit : ∀ d ∈ s, d.band.start + d.band.len ≤ 80)
    (he : ∀ d ∈ s, Fits d.band c (E d.band)) :
    Applies s (A156.RowsClosed.Calendar8.law Word.verified c) (model E) := by
  intro d hd u
  have h := track_run (limit d hd) (he d hd) u
  refine ⟨(h.1 false [0,0,0,0] 0).1,?_⟩
  intro q hq
  have hv := (h.2 q hq false [0,0,0,0] (by decide +kernel) 0 (Nat.zero_le _)).1
  have hz : (combinations (max 5 q) 0:Rat) = 1 := by
    rw [combinations_eq, natChoose] <;> rfl
  simp only [lift,Price.scale,hz,Rat.one_mul] at hv
  exact Rat.le_trans (dominates ..) hv
end AggregateModel
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

noncomputable section
namespace AggregateModel
open A156.C4 A156.C4Gates A156.RowsClosed.RootCharge
open AggregateMoment

noncomputable def Admissible (s : List Scheme) (E : Band → Inputs) :=
  ∀ d ∈ s, Fits d.band rootFee (E d.band)

theorem weak {E : Band → Inputs} (h : Admissible Weak.schedule E)
    (check : payment Weak.schedule .weak (model E) ≤ Tier.weak.alloc) :
    A156.G2.Consumer.ExtraBoundAtFullN frozenBooks A156.G2.Thinning.B1.Y2 A156.Frozen.gw :=
  weak_comparison (applies (fun d hd => (Weak.schedule_valid d hd).1) h) check

theorem strong {E : Band → Inputs} (h : Admissible Strong.schedule E)
    (check : payment Strong.schedule .strong (model E) ≤ Tier.strong.alloc) :
    A156.G2.Consumer.ExtraBoundAtFullN frozenBooks A156.G2.Thinning.B1.Y1 A156.Frozen.gs :=
  strong_comparison (applies (fun d hd => (Strong.schedule_valid d hd).1) h) check
end AggregateModel
end

end ShrincsGolfCandidate.M_2a1f8d09c5435983
