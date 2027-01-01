import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GrowthRates

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_35c8e49272fde6d5
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_2a1f8d09c5435983
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

noncomputable section
namespace AggregateFalling
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound1
open AggregateBasis AggregateRates AggregateMoment

/-- At a wholly exposed window both counts drop by one at every draw.
Otherwise allow the exposed count to stay unchanged. -/
noncomputable def factor (short : Bool) (d m j : Nat) :=
  if short then 2 * (d-j) else d+m-j

noncomputable def stock (short : Bool) (d m : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => factor short d m (j+1) * stock short d m j

theorem draw (short : Bool) (d m j : Nat) (hm : short → m = d) (hj : j ≤ d) :
    (d-j)*(d+m) ≤ d*factor short d m j := by
  unfold factor
  split
  · next hs =>
    rw [hm hs,← Nat.two_mul]
    exact Nat.le_of_eq (by ac_rfl)
  rw [show d+m-j = d-j+m by omega,Nat.mul_add,Nat.mul_add,Nat.mul_comm (d-j) d]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right m (Nat.sub_le _ _)) _

theorem product (short : Bool) (d m s : Nat) (hm : short → m = d) (hs : s+1 ≤ d) :
    falling d (s+1) * (d+m)^s ≤ d^(s+1) * stock short d m s := by
  induction s with
  | zero => simp only [falling,Nat.sub_zero,stock,Nat.pow_zero,Nat.zero_add,Nat.pow_one,Nat.mul_one]; exact Nat.le_refl _
  | succ s ih =>
    rw [falling,stock,Nat.pow_succ (d+m),Nat.pow_succ d (s+1)]
    calc
      _ = (d-(s+1))*(d+m) * (falling d (s+1) * (d+m)^s) := by ac_rfl
      _ ≤ d*factor short d m (s+1) * (d^(s+1) * stock short d m s) :=
        Nat.mul_le_mul (draw _ _ _ _ hm (by omega)) (ih (by omega))
      _ = _ := by ac_rfl

noncomputable def rateNum (short : Bool) (p : Pair) (s d m : Nat) :=
  stock short d m s * (d*p.base + m*(2*p.extra-p.base))

theorem adjusted (short : Bool) (p : Pair) (s d m : Nat)
    (hm : short → m = d) (hmd : m ≤ d) (hs : s+1 ≤ d) :
    (combinations d (s+1) * numerator p d m s) * (natFact (s+1)*p.den) ≤
      (d^(s+1) * rateNum short p s d m) * p.den := by
  unfold numerator rateNum
  have hf : combinations d (s+1) * natFact (s+1) = falling d (s+1) := by
    rw [combinations_eq,coefficients]
  calc
    _ = ((combinations d (s+1) * natFact (s+1)) * (d+m)^s *
        ((d-m)*p.base + 2*m*p.extra)) * p.den := by ac_rfl
    _ ≤ (d^(s+1)*stock short d m s * (d*p.base + m*(2*p.extra-p.base))) * p.den := by
      rw [hf]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (product _ _ _ _ hm hs) (excess_le p d m hmd))
    _ = _ := by ac_rfl

theorem remove {a b : Rat} (d : Nat) (hd : 0 < d) (h : (d:Rat)*a ≤ (d:Rat)*b) : a ≤ b := by
  have hz : amount d 1 * (d:Rat) = 1 := by
    rw [Rat.mul_comm,erase_den _ _ hd]
    rfl
  have step := Rat.mul_le_mul_of_nonneg_left h (amt_nn 1 hd)
  rwa [← Rat.mul_assoc,← Rat.mul_assoc,hz,Rat.one_mul,Rat.one_mul] at step

theorem bounded (short : Bool) (p : Pair) (hp : 0 < p.den) (s d : Nat)
    (late : Bool) (t : Tag) (hm : short → hot d late t = d) :
    (combinations d (s+1):Rat) * dot (exposure d (s+1) late t) p ≤
      amount (natFact (s+1)*p.den) (rateNum short p s d (hot d late t)) := by
  have he := Nat.mul_pos (natFact_pos (s+1)) hp
  by_cases hs : s+1 ≤ d
  · apply remove (d^(s+1)) (Nat.pow_pos (by omega))
    rw [← Rat.mul_assoc,Rat.mul_comm ((d^(s+1) : Nat):Rat),Rat.mul_assoc,exact_hot hs,
      put_cast,put_cast]
    exact rat_div_le_div_of_mul_ws hp he (adjusted short p s d _ hm (AggregateRates.hot_le ..) hs)
  rw [combinations_zero (Nat.lt_of_not_le hs),show ((0:Nat):Rat) = 0 by rfl,Rat.zero_mul]
  exact amt_nn _ he
end AggregateFalling
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500

noncomputable section
namespace AggregateFalling
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Line)
open AggregateBasis AggregateRates AggregateMoment

/-- None denotes full exposure. Some h denotes an upper limit on the
number exposed. The late windows use h = 0. -/
noncomputable def limit (late : Bool) (t : Tag) : Option Nat :=
  if late then some 0 else if t.length < 4 then none else some (costly t 2)

noncomputable def Fits (mode : Option Nat) (d m : Nat) :=
  match mode with
  | none => m = d
  | some h => m ≤ h

theorem fits_limit (late : Bool) (t : Tag) (d : Nat) :
    Fits (limit late t) d (hot d late t) := by
  unfold limit hot
  split
  · exact Nat.le_refl _
  split
  · rfl
  exact Nat.min_le_right ..

noncomputable def height (b : Band) (i : Nat) : Option Nat → Rat → Rat
  | none => available b i
  | some h => fun _ => (h:Rat)

noncomputable def stepFactor (b : Band) (i j : Nat) : Option Nat → Rat → Rat
  | none => fun x => 2 * available b (i+j) x
  | some h => fun x => ((b.shift-i+h-j:Nat):Rat) + amount 100 b.scale * x

noncomputable def series (b : Band) (i : Nat) (mode : Option Nat) : Nat → Rat → Rat
  | 0 => fun _ => 1
  | s+1 => fun x => stepFactor b i (s+1) mode x * series b i mode s x

theorem height_pos (b : Band) (i : Nat) (mode : Option Nat) :
    Positive (height b i mode) := by
  cases mode
  · exact available_pos _ _
  exact .const _ Rat.natCast_nonneg

theorem stepFactor_pos (b : Band) (i j : Nat) (mode : Option Nat) :
    Positive (stepFactor b i j mode) := by
  cases mode
  · exact (Positive.const 2 (by decide)).mul (available_pos _ _)
  exact (Positive.const _ Rat.natCast_nonneg).add ((Positive.const _
    (amt_nn _ (by decide : 0 < 100))).mul Positive.parameter)

theorem series_pos (b : Band) (i : Nat) (mode : Option Nat) (s : Nat) :
    Positive (series b i mode s) := by
  induction s with
  | zero => exact .const 1 (by decide)
  | succ s ih => exact (stepFactor_pos ..).mul ih

variable {b : Band} {i q m : Nat} {mode : Option Nat}

theorem height_le (h : Fits mode (max 5 q - i) m) :
    (m:Rat) ≤ height b i mode (b.atPoint q) := by
  cases mode with
  | none =>
    change m = _ at h
    rw [h]
    exact available_le ..
  | some h0 => exact Rat.natCast_le_natCast.mpr h

theorem stepFactor_le (h : Fits mode (max 5 q - i) m) (j : Nat) :
    (factor mode.isNone (max 5 q - i) m j:Rat) ≤ stepFactor b i j mode (b.atPoint q) := by
  cases mode with
  | none =>
    change ((2*(max 5 q - i - j):Nat):Rat) ≤ 2 * available b (i+j) (b.atPoint q)
    rw [Nat.sub_sub,Rat.natCast_mul]
    exact Rat.mul_le_mul_of_nonneg_left (available_le ..) (by decide)
  | some k =>
    change m ≤ k at h
    change ((max 5 q - i + m - j:Nat):Rat) ≤ ((b.shift-i+k-j:Nat):Rat) + amount 100 b.scale * _
    rw [move_point,← Rat.natCast_add]
    exact Rat.natCast_le_natCast.mpr (by omega)

theorem series_le (h : Fits mode (max 5 q - i) m) (s : Nat) :
    (stock mode.isNone (max 5 q - i) m s:Rat) ≤ series b i mode s (b.atPoint q) := by
  induction s with
  | zero => exact Rat.le_refl
  | succ s ih =>
    rw [stock,Rat.natCast_mul,series]
    exact rat_mul_le_mul_both Rat.natCast_nonneg (stepFactor_le h _) Rat.natCast_nonneg ih

noncomputable def envelope (p : Pair) (b : Band) (i : Nat) (mode : Option Nat) : Nat → Rat → Rat
  | 0 => fun _ => amount p.den p.base
  | s+1 => fun x =>
    amount (natFact (s+1)*p.den) 1 * (series b i mode s x *
       (available b i x * (p.base:Rat) + height b i mode x * ((2*p.extra-p.base:Nat):Rat)))

theorem envelope_pos (p : Pair) (hp : 0 < p.den) (b : Band) (i : Nat)
    (mode : Option Nat) (r : Nat) : Positive (envelope p b i mode r) := by
  cases r with
  | zero => exact .const _ (amt_nn _ hp)
  | succ s =>
    exact (Positive.const _ (amt_nn _ (Nat.mul_pos (natFact_pos _) hp))).mul
      ((series_pos ..).mul (((available_pos ..).mul (.const _ Rat.natCast_nonneg)).add
        ((height_pos ..).mul (.const _ Rat.natCast_nonneg))))

theorem numerator_le (p : Pair) (hp : 0 < p.den) (s : Nat)
    (h : Fits mode (max 5 q - i) m) :
    amount (natFact (s+1)*p.den) (rateNum mode.isNone p s (max 5 q - i) m) ≤
      envelope p b i mode (s+1) (b.atPoint q) := by
  have le := rat_mul_le_mul_both Rat.natCast_nonneg (series_le (b:=b) h s)
    (Rat.add_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg))
    (rat_add_le_add_ws (Rat.mul_le_mul_of_nonneg_right (available_le b q i)
      (Rat.natCast_nonneg (a:=p.base)))
      (Rat.mul_le_mul_of_nonneg_right (height_le (b:=b) h) (Rat.natCast_nonneg (a:=2*p.extra-p.base))))
  simp only [← Rat.natCast_mul,← Rat.natCast_add] at le
  have k := Rat.mul_le_mul_of_nonneg_left le (amt_nn 1 (Nat.mul_pos (natFact_pos (s+1)) hp))
  rw [Rat.mul_comm (amount _ _),put_cast,Nat.mul_one] at k
  exact k

theorem envelope_le (p : Pair) (hp : 0 < p.den) (b : Band) (i q : Nat)
    (late : Bool) (t : Tag) (r : Nat) :
    (combinations (max 5 q - i) r:Rat) * dot (exposure (max 5 q - i) r late t) p ≤
      envelope p b i (limit late t) r (b.atPoint q) := by
  cases r with
  | zero =>
    have hs := AggregateRates.bound p hp 0 (max 5 q - i) late t
    unfold polynomial at hs
    rw [if_pos rfl] at hs
    rw [envelope]
    exact hs
  | succ s =>
    have h := fits_limit late t (max 5 q - i)
    refine Rat.le_trans (bounded (limit late t).isNone p hp s (max 5 q - i) late t ?_) (AggregateFalling.numerator_le (b:=b) p hp s h)
    generalize hot (max 5 q - i) late t = m at h ⊢
    generalize limit late t = mode at h ⊢
    cases mode
    · exact fun _ => h
    · intro he
      contradiction

noncomputable def rate (b : Band) (w : Kind) (r : Profile) (t : Tag) (key : Int) : Rat → Rat :=
  envelope (fixed (basis w) r) b (r.i + firstTwo t) (limit (basis w).late (pay t key)) (r.n+r.k-r.i)

theorem rate_pos {r : Profile} (hi : r.i ≤ r.n+r.k) (b : Band) (w : Kind)
    (t : Tag) (key : Int) : Positive (rate b w r t key) :=
  envelope_pos _ (fixed_pos hi w) _ _ _ _

theorem covers {r : Profile} (hi : r.i ≤ r.n+r.k) (b : Band) (w : Kind) (q : Nat)
    (t : Tag) (f : Line) :
    (combinations (max 5 q) r.n:Rat) *
        dot (released (basis w) (max 5 q) t r f) ((basis w).coeff (max 5 q) r) ≤
      (combinations (max 5 q) r.i:Rat) * rate b w r t f.key (b.atPoint q) := by
  unfold released
  rw [dot_exact (basis_good w) _ _ _ hi]
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  unfold ways avail
  rw [first_pay,Nat.sub_sub]
  exact envelope_le _ (fixed_pos hi w) b (r.i+firstTwo t) q (basis w).late (pay t f.key) (r.n+r.k-r.i)
end AggregateFalling
end

end ShrincsGolfCandidate.M_35c8e49272fde6d5
