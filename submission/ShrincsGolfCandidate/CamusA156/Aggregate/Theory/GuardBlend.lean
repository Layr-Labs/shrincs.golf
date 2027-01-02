import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingEnvelope
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingPayment
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GrowthRates
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Falling
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Offers
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RootPop
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.CurveGrade
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingStrong
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PanelBase
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PanelG16
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PanelG32
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PanelG64
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Late
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.TerminalWindow
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Overflow
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.StepNodes
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Coins
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.FlowSplit
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.FlowDays
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GateTables
import ShrincsGolfCandidate.CamusA156.Aggregate.Grid.Band6

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_0ac9c06207527726
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_06c729b1d916a1af
open ShrincsGolfCandidate.M_8aa3fc03c80e7213
open ShrincsGolfCandidate.M_2a1f8d09c5435983
open ShrincsGolfCandidate.M_35c8e49272fde6d5
open ShrincsGolfCandidate.M_fbc3a77d81a3cdbe
open ShrincsGolfCandidate.M_fb8cd8213a763849
open ShrincsGolfCandidate.M_b380035546dec2a5
open ShrincsGolfCandidate.M_a291259801c79503
open ShrincsGolfCandidate.M_d5e4191c638e09e0
open ShrincsGolfCandidate.M_f036f3a7685add3e
open ShrincsGolfCandidate.M_8a4e1aa34c73ca93
open ShrincsGolfCandidate.M_624253bdba3d15b5

open ShrincsGolfCandidate.M_e6561a166a4c7055
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf

open ShrincsGolfCandidate.M_45ad1de739daae36
open ShrincsGolfCandidate.M_5a0a278e1fc7e1e1

open ShrincsGolfCandidate.M_2daee235e8c9e93f
open ShrincsGolfCandidate.M_69c5c9e117fe512c
open ShrincsGolfCandidate.M_2f1a4316edc8af63

open ShrincsGolfCandidate.M_75ff112a10769850
-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 17000
set_option exponentiation.threshold 5800

noncomputable section
namespace AggregateGuard
open A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open AggregateRing AggregateMoment AggregateCoins

abbrev Vector := Slot → Nat

noncomputable def caps (u p m c l : Nat) : Vector
  | .fresh => u
  | .repaired => p
  | .broad => m
  | .compact => c
  | .clean => l
  | .first => 0

noncomputable def size := 832
noncomputable def base := Nat.shiftLeft 1 size
noncomputable def limit := Nat.shiftLeft 1 (6*size)

noncomputable def mass (v : Vector) :=
  v .fresh + v .repaired + v .broad + v .compact + v .clean

/-- The last digit is the sum of the five data digits. We only need to test
the final positive linear combination for overflow, without intermediate
width assumptions, even on multiplication by a very large integer. -/
noncomputable def encode (v : Vector) :=
  v .fresh + base*(v .repaired + base*(v .broad + base*(v .compact +
    base*(v .clean + base*mass v))))

noncomputable def read (x : Nat) : Vector :=
  caps (lane size x 0) (lane size x 1) (lane size x 2) (lane size x 3) (lane size x 4)

theorem encode_sum (a b : Vector) :
    encode (fun k => a k+b k) = encode a + encode b := by
  simp only [encode,mass,Nat.mul_add]
  ac_rfl

theorem encode_mul (n : Nat) (a : Vector) :
    encode (fun k => n*a k) = n*encode a := by
  have commute (x : Nat) : base * (n*x) = n * (base*x) := Nat.mul_left_comm _ _ _
  simp only [encode,mass,Nat.mul_add,commute]

theorem base_pos : 0 < base := Nat.two_pow_pos size

theorem shrink {u x n : Nat} (h : u + base*x < base*n) : x < n :=
  Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)

theorem room {v : Vector} (h : encode v < limit) : mass v < base := by
  change encode v < base*(base*(base*(base*(base*base)))) at h
  exact shrink (shrink (shrink (shrink (shrink h))))

theorem head {u : Nat} (h : u < base) (x : Nat) : lane size (u + base*x) 0 = u := by
  rw [lane_eq,Nat.zero_mul,Nat.pow_zero,Nat.div_one]
  change (u+base*x)%base = u
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem tail {u : Nat} (h : u < base) (x i : Nat) :
    lane size (u + base*x) (i+1) = lane size x i := by
  rw [lane_eq, lane_eq, Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2^(i*size)),
    ← Nat.div_div_eq_div_mul]
  change (u+base*x) / base / _ % _ = _
  rw [Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt h,Nat.zero_add]

theorem decode {v : Vector} (h : encode v < limit) (hf : v .first = 0) :
    read (encode v) = v := by
  have hm := room h
  unfold mass at hm
  have h0 : v .fresh < base := by omega
  have h1 : v .repaired < base := by omega
  have h2 : v .broad < base := by omega
  have h3 : v .compact < base := by omega
  have h4 : v .clean < base := by omega
  funext k
  cases k with
  | fresh => exact head h0 _
  | repaired => exact (tail h0 _ 0).trans (head h1 _)
  | broad => exact (tail h0 _ 1).trans ((tail h1 _ 0).trans (head h2 _))
  | compact => exact (tail h0 _ 2).trans ((tail h1 _ 1).trans ((tail h2 _ 0).trans (head h3 _)))
  | clean =>
    exact (tail h0 _ 3).trans ((tail h1 _ 2).trans ((tail h2 _ 1).trans ((tail h3 _ 0).trans (head h4 _))))
  | first => exact hf.symm
end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 17000

noncomputable section
namespace AggregateGuard
open A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateCoins
open AggregateFlow (unit Billed invoiceQ)

noncomputable def Bounds (s : Nat) (v : Price) (x : Nat) : Prop :=
  ∃ a : Vector, encode a = x ∧ a .first = 0 ∧ ∀ k, 0 ≤ v k ∧ v k ≤ amount s (a k)

variable {p q : Price} {s t a b : Nat}

theorem Bounds.ofPays {v : Vector} (h : ∀ k, Pays (p k) (v k)) (hf : v .first = 0) :
    Bounds Q192 p (encode v) :=
  ⟨v,rfl,hf,fun k => ⟨(h k).pos,(h k).le⟩⟩

theorem Bounds.zero : Bounds s Price.blank 0 :=
  ⟨fun _ => 0,rfl,rfl,fun _ => ⟨Rat.le_refl,eq_le (amt_zero _).symm⟩⟩

theorem Bounds.weaken (h : Bounds s p a) (le : ∀ k, 0 ≤ q k ∧ q k ≤ p k) :
    Bounds s q a := by
  obtain ⟨v,hv,hf,h⟩ := h
  exact ⟨_,hv,hf,fun k => ⟨(le k).1,Rat.le_trans (le k).2 (h k).2⟩⟩

theorem Bounds.add (h : Bounds s p a) (g : Bounds s q b) :
    Bounds s (p.plus q) (Nat.add a b) := by
  obtain ⟨v,rfl,hf,h⟩ := h
  obtain ⟨w,rfl,gf,g⟩ := g
  refine ⟨_,encode_sum v w,by simp only [hf,gf,Nat.zero_add],?_⟩
  intro k
  refine ⟨Rat.add_nonneg (h k).1 (g k).1,?_⟩
  rw [amt_add]
  exact rat_add_le_add_ws (h k).2 (g k).2

theorem Bounds.mul {y : Rat} (h : Bounds s p a) (hs : 0 < s) (ht : 0 < t)
    (hy : 0 ≤ y) (hb : y ≤ amount t b) : Bounds (t*s) (p.scale y) (Nat.mul b a) := by
  obtain ⟨v,rfl,hf,h⟩ := h
  refine ⟨_,encode_mul b v,by simp only [hf,Nat.mul_zero],?_⟩
  intro k
  refine ⟨Rat.mul_nonneg hy (h k).1,?_⟩
  rw [← amt_mul _ _ ht hs]
  exact safe_mul hy (amt_nn _ hs) hb (h k).2

theorem Bounds.fee {y : Rat} (h : Bounds Q192 p a) (g : Pays y b) :
    Bounds (Q192*Q192) (p.scale y) (Nat.mul b a) :=
  h.mul qpos qpos g.pos g.le

theorem Bounds.charge {y : Rat} (h : Bounds (Q192*Q192) p a)
    (g : 0 ≤ y ∧ y ≤ amount S240 b) :
    Bounds unit (p.scale y) (Nat.mul b a) :=
  h.mul (Nat.mul_pos qpos qpos) s240_pos g.1 g.2

theorem Bounds.sum {α : Type} {xs : List α} {f : α → Price} {v : α → Nat}
    (h : ∀ x ∈ xs, Bounds s (f x) (v x)) :
    Bounds s (Price.sum xs f) (total xs v) := by
  induction xs with
  | nil => exact .zero
  | cons x xs ih => exact (h _ List.mem_cons_self).add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem Bounds.pay (h : Bounds unit p a) (ha : a < limit) (k : Slot) :
    Pays (p k) (invoiceQ (read a k)) := by
  obtain ⟨v,rfl,hf,h⟩ := h
  rw [decode ha hf]
  exact Billed.pays ⟨(h k).1,(h k).2⟩

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 17500
noncomputable section
namespace AggregateGuard
open A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateCoins AggregateOffers
open AggregateFlow (unit Billed invoiceQ)

noncomputable def Agree (d : Price) (v : Vector) := ∀ k, Pays (d k) (v k)

noncomputable def tilted (n a : Nat) := ceil (Nat.mul (Nat.pow 200 n) a) (Nat.pow 197 n)

theorem tilt_pay {x : Rat} {a : Nat} (h : Pays x a) (n : Nat) :
    Pays (invTilt n*x) (tilted n a) :=
  h.weight (Nat.pow_pos (by decide)) _

noncomputable def addFirst (j f a : Nat) :=
  if j = 0 ∧ f ≠ 0 then
    if f = 2 then a else ceil a 2
  else 0

theorem first_pay {x : Rat} {a : Nat} (h : Pays x a) (j f : Nat) :
    Pays (firstWeight j f 1*x) (addFirst j f a) := by
  unfold addFirst firstWeight
  split
  · split
    · rw [Rat.one_mul]
      exact h
    · have hz : (1:Rat)/2 = amount 2 1 := by decide +kernel
      rw [hz]
      simpa only [show Nat.mul 1 a = a from Nat.one_mul a] using h.weight (d:=2) (by decide) 1
  rw [Rat.zero_mul]
  exact AggregateCoins.zero

/-- Transfer on one unit of ordinary price. The only extra charge is
the broad continuation with a fresh exposure and a role-2 line. -/
noncomputable def primary (j f k role pin : Nat) (d : Price) := action j f k role pin 1 0 d

noncomputable def premium (role : Nat) (d : Price) :=
  if role = 2 then prices (d .broad) 0 0 0 0 0 else Price.blank

theorem separated (j f k role pin : Nat) (w a : Rat) (d : Price) :
    action j f k role pin w a d =
    ((primary j f k role pin d).scale w).plus ((premium role d).scale a) := by
  unfold primary
  rw [action_scale,Rat.mul_one,Rat.mul_zero]
  unfold action premium
  delta Price.plus
  funext i
  match role with
  | 0 | 1 | 2 | _+3 =>
    cases i <;> simp [pull0,pull1,pull2,pull3,Price.scale,prices,Price.blank,
      Rat.zero_mul,Rat.mul_zero,Rat.add_zero] <;> grind

noncomputable def transfer (j f k role pin : Nat) (v : Vector) : Vector :=
  let b := addFirst j f (v .first)
  let p := Nat.add (v .repaired) b
  let m := v .broad
  match role with
  | 0 => caps (Nat.add (v .fresh) b) p m (tilted k (v .compact)) (tilted k (v .clean))
  | 1 =>
    let t := tilted (Nat.add k pin) (v .compact)
    caps p p m t t
  | 2 => caps p (Nat.add (Nat.add (v .repaired) m) b) 0 0 0
  | _+3 =>
    let r := Nat.add (Nat.add (v .repaired) m) b
    caps r r 0 0 0

theorem transfer_ok {d : Price} {v : Vector} (h : Agree d v) (j f k role pin : Nat) :
    Bounds Q192 (primary j f k role pin d) (encode (transfer j f k role pin v)) := by
  have hfirst := first_pay (h .first) j f
  have hp := (h .repaired).add hfirst
  have hm := ((h .repaired).add (h .broad)).add hfirst
  apply Bounds.ofPays
  · intro i
    unfold primary action
    match role with
    | 0 =>
      simp only [pull0,show (0:Nat) ≠ 1 by decide,↓reduceIte,Rat.one_mul]
      cases i
      · exact (h .fresh).add hfirst
      · exact hp
      · exact h .broad
      · exact tilt_pay (h .compact) k
      · exact tilt_pay (h .clean) k
      · exact AggregateCoins.zero
    | 1 =>
      simp only [pull1,↓reduceIte,Rat.one_mul]
      cases i
      · exact hp
      · exact hp
      · exact h .broad
      · exact tilt_pay (h .compact) (k+pin)
      · exact tilt_pay (h .compact) (k+pin)
      · exact AggregateCoins.zero
    | 2 =>
      simp only [pull2,Rat.one_mul,Rat.zero_mul,Rat.add_zero]
      cases i
      · exact hp
      · exact hm
      all_goals exact AggregateCoins.zero
    | _+3 =>
      simp only [pull3,Rat.one_mul]
      cases i
      · exact hm
      · exact hm
      all_goals exact AggregateCoins.zero
  · match role with
    | 0 | 1 | 2 | _+3 => rfl

noncomputable def extra (role : Nat) (v : Vector) :=
  if role = 2 then encode (caps (v .broad) 0 0 0 0) else 0

theorem extra_ok {d : Price} {v : Vector} (h : Agree d v) (role : Nat) :
    Bounds Q192 (premium role d) (extra role v) := by
  unfold premium extra
  split
  · apply Bounds.ofPays _ rfl
    intro i
    cases i
    · exact h .broad
    all_goals exact AggregateCoins.zero
  exact Bounds.zero

theorem offer_ok {d : Price} {v : Vector} (h : Agree d v) (j f k role pin : Nat)
    {w a : Rat} {u z : Nat} (hm : Pays w u) (ha : Pays a z) :
    Bounds (Q192*Q192) (action j f k role pin w a d)
      (Nat.add (Nat.mul u (encode (transfer j f k role pin v))) (Nat.mul z (extra role v))) := by
  rw [separated]
  exact ((transfer_ok h j f k role pin).fee hm).add ((extra_ok h role).fee ha)
end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 17500
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateCoins AggregateOffers
open AggregateStep AggregateRates AggregateBasis
open AggregateFlow (unit Billed invoiceQ rawCost floorDen k0 k1 per_cent)
open AggregateFalling (series stepFactor height envelope)

/-- A common pair of nonnegative integer factors for every profile with
the same exposure, degree and remaining count. -/
noncomputable def factor (b : Band) (z i j : Nat) : Option Nat → Nat
  | none => Nat.mul 2 (free b z (Nat.add i j))
  | some h => Nat.add (Nat.mul (Nat.sub (Nat.add (Nat.sub b.shift i) h) j) 100) z

noncomputable def levels (b : Band) (z i : Nat) (m : Option Nat) : Nat → Nat
  | 0 => 1
  | j+1 => Nat.mul (factor b z i (j+1) m) (levels b z i m j)

noncomputable def heat (b : Band) (z i : Nat) : Option Nat → Nat
  | none => free b z i
  | some h => Nat.mul h 100

noncomputable def release (b : Band) (z i : Nat) (m : Option Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | j+1 =>
    let t := levels b z i m j
    (Nat.mul t (free b z i),Nat.mul t (heat b z i m))

theorem heat_eq (b : Band) (z i : Nat) (m : Option Nat) :
    height b i m (amount b.scale z) = amount 100 (heat b z i m) := by
  cases m with
  | none => exact point .. 
  | some h => exact (per_cent _).symm

theorem factor_eq (b : Band) (z i j : Nat) (m : Option Nat) :
    stepFactor b i j m (amount b.scale z) = amount 100 (factor b z i j m) := by
  cases m with
  | none =>
    change 2 * available b (i+j) (amount b.scale z) = _
    rw [point]
    exact put_cast 2 100 _
  | some h =>
    have ha := point b z b.shift
    unfold available at ha
    rw [Nat.sub_self,show ((0:Nat):Rat) = 0 from rfl,Rat.zero_add] at ha
    have he : free b z b.shift = z := by
      change (b.shift-b.shift)*100+z=z
      rw [Nat.sub_self,Nat.zero_mul,Nat.zero_add]
    rw [he] at ha
    change ((b.shift-i+h-j:Nat):Rat) + amount 100 b.scale * amount b.scale z =
      amount 100 ((b.shift-i+h-j)*100+z)
    rw [ha,amt_add,per_cent]

theorem levels_eq (b : Band) (z i : Nat) (m : Option Nat) (j : Nat) :
    series b i m j (amount b.scale z) = amount (100^j) (levels b z i m j) := by
  induction j with
  | zero => exact (amt_self (by decide : 0 < 1)).symm
  | succ j ih =>
    simp only [series,ih,factor_eq]
    rw [amt_mul _ _ hundred (Nat.pow_pos hundred),
      Nat.pow_succ, Nat.mul_comm (100^j) 100]
    rfl

theorem identity {p : Pair} (hp : 0 < p.den) (b : Band) (z u i n : Nat) (m : Option Nat) (r : Nat) :
    ratio i n * AggregateFalling.envelope p b u m r (amount b.scale z) =
    (↑(release b z u m r).1:Rat) * rawCost p i n r p.base +
    (↑(release b z u m r).2:Rat) * rawCost p i n r (2*p.extra-p.base) := by
  have h₃ := AggregateOverflow.scale_pos n
  cases r with
  | zero =>
    have he : floorDen p 0 n = AggregateOverflow.scale n * p.den := by
      unfold floorDen
      rw [Nat.pow_zero,Nat.mul_one,show natFact 0 = 1 from rfl,Nat.one_mul]
    delta rawCost ratio
    simp only [release,AggregateFalling.envelope,show ((1:Nat):Rat) = 1 from rfl,show ((0:Nat):Rat) = 0 from rfl,Rat.one_mul,Rat.zero_mul,
      Rat.add_zero,he,amt_mul _ _ h₃ hp]
  | succ t =>
    have h₁ := Nat.mul_pos (natFact_pos (t+1)) hp
    have h₂ : 0 < 100^t*100 := Nat.mul_pos (Nat.pow_pos hundred) hundred
    delta ratio rawCost floorDen
    simp only [release,AggregateFalling.envelope,levels_eq,point,heat_eq]
    rw [Rat.mul_comm (amount 100 (free ..)),Rat.mul_comm (amount 100 (heat ..)),
      put_cast,put_cast,← amt_add,amt_mul _ _ (Nat.pow_pos hundred) hundred,
      amt_mul _ _ h₁ h₂,Nat.one_mul,amt_mul _ _ h₃ (Nat.mul_pos h₁ h₂),put_cast,put_cast,
      ← amt_add,Nat.pow_succ 100 t]
    congr 1
    grind

noncomputable def weight (u : Nat × Nat) (a c : Nat) :=
  Nat.add (Nat.mul u.1 a) (Nat.mul u.2 c)

theorem weight_bound {p : Pair} (hp : 0 < p.den) (b : Band) (z u i n : Nat)
    (m : Option Nat) (r : Nat) :
    ratio i n * AggregateFalling.envelope p b u m r (amount b.scale z) ≤
      amount S240 (weight (release b z u m r) (k0 p i n r) (k1 p i n r)) := by
  have h : rawCost p i n r p.base ≤ amount S240 (k0 p i n r) :=
    amount_up _ (AggregateFlow.den_pos hp _ _) s240_pos
  have h' : rawCost p i n r (2*p.extra-p.base) ≤ amount S240 (k1 p i n r) :=
    amount_up _ (AggregateFlow.den_pos hp _ _) s240_pos
  rw [identity hp]
  refine Rat.le_trans (rat_add_le_add_ws
    (Rat.mul_le_mul_of_nonneg_left h Rat.natCast_nonneg)
    (Rat.mul_le_mul_of_nonneg_left h' Rat.natCast_nonneg)) ?_
  rw [put_cast,put_cast,← amt_add]
  exact Rat.le_refl
end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateStep AggregateRates AggregateBasis
open AggregateCurve (Series along)
open AggregateFlow (unit Billed invoiceQ rawCost floorDen k0 k1 per_cent order)

structure Code where
  key : Int
  role : Nat
  pin : Nat
  main : Nat
  deep : Nat := 7

noncomputable def layout : Nat → List Code
  | 0 => [⟨0,0,0,0,7⟩]
  | 1 => [⟨1,1,1,0,7⟩,⟨2,1,2,1,7⟩,⟨3,1,3,2,7⟩,⟨-2,2,0,3,4⟩,⟨-1,2,0,5,6⟩]
  | n+2 => [⟨4,1,2*(n+2),0,7⟩,⟨4,1,3*(n+2),1,7⟩,⟨-1,3,0,2,7⟩]

noncomputable def lookup (f : Book) (row d a count k : Nat) : AggregateCurve.Series :=
  if Nat.beq k 7 then [] else if Nat.beq count 0 then [(0,Q192)] else
  bindN (f.pointers.get row) fun word =>
  bindN (Nat.add (Nat.mul d 11) a) fun t =>
    let step := if Nat.beq count 1 then 7 else 3
    bindN (Nat.mul t step) fun q =>
      f.series word (Nat.add q k)

noncomputable def Code.entry (v : Nat → AggregateCurve.Series) (o : Code) : Entry :=
  ⟨o.key,o.role,o.pin,v o.main,v o.deep⟩

theorem layout_ok (f : Book) (row d a n : Nat) :
    f.entries row d a n = (layout n).map (Code.entry (lookup f row d a n)) := by
  match n with
  | 0 | 1 => rfl
  | n+2 =>
    have hz : Nat.beq (n+2) 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have := Nat.eq_of_beq_eq_true h
      omega
    have ho : Nat.beq (n+2) 1 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have := Nat.eq_of_beq_eq_true h
      omega
    delta Book.entries
    simp only [layout,List.map_cons,List.map_nil,Code.entry,lookup,hz,ho,
      bindN_eq]
    rfl

/-- For the last three dates the primitive fees no longer see the hot
slot. The same numerical rule then uses five rows instead of fifty-five. -/
noncomputable def rates (f : Book) (late : Bool) (b : Band) : Tariff := fun inc i t hs =>
  (f.entries (slot (label hs) (seesHead hs && (t.head? != some 0)))
    (if late then 0 else loss inc i t)
    (if late then loss inc i t else AggregateRatesBook.hot inc t) hs.length).map (Entry.toOffer b)

noncomputable def select (f : Book) (late inc : Bool) (i : Nat) (t : Tag) (hs : List Hit) :=
  lookup f (slot (label hs) (seesHead hs && (t.head? != some 0)))
    (if late then 0 else loss inc i t)
    (if late then loss inc i t else AggregateRatesBook.hot inc t) hs.length

theorem entries_eq (f : Book) (b : Band) (late inc : Bool) (i : Nat) (t : Tag) (hs : List Hit) :
    rates f late b inc i t hs =
      (layout hs.length).map (fun o => (o.entry (select f late inc i t hs)).toOffer b) := by
  unfold rates
  rw [layout_ok,List.map_map]
  rfl

abbrev Cells := Bool → Tag → Nat → Vector

noncomputable def Fits (D : Field) (Y : Cells) : Prop :=
  ∀ d t, t ∈ tags → ∀ n, n < 8 → Agree ((D d t n).scale (AggregateOverflow.scale n:Rat)) (Y d t n)

structure Frame where
  stock : Nat → Nat → Bool → Nat × Nat
  cost : Bool → Nat → List Hit → Nat → Nat
  after : Bool → Nat → Nat → Vector

noncomputable def resources (b : Band) (z : Nat) (late : Bool) (t : Tag) (i r : Nat) (clear : Bool) :=
  release b z (Nat.add i (firstTwo t))
    (AggregateFalling.limit late (if clear then t.take 2 else t)) r

noncomputable def paid (f : Book) (late : Bool) (z : Nat) (t : Tag) (d : Bool) (i : Nat) (hs : List Hit) (k : Nat) :=
  AggregateCoins.eval (select f late d i t hs k) z

noncomputable def exactFrame (b : Band) (z : Nat) (late : Bool) (f : Book) (Y : Cells) (t : Tag) : Frame :=
  ⟨resources b z late t,paid f late z t,fun d n k => Y d (update t k) n⟩

structure Dominates (b : Band) (z : Nat) (late : Bool) (f : Book) (D : Field) (t : Tag) (F : Frame) : Prop where
  left : ∀ i r c, (resources b z late t i r c).1 ≤ (F.stock i r c).1
  right : ∀ i r c, (resources b z late t i r c).2 ≤ (F.stock i r c).2
  cost : ∀ inc i hs k, Pays (along (select f late inc i t hs k) b (amount b.scale z)) (F.cost inc i hs k)
  after : ∀ d n, n < 8 → ∀ k, Agree ((D d (update t k) n).scale (AggregateOverflow.scale n:Rat)) (F.after d n k)

theorem exact_ok {D : Field} {Y : Cells} (h : Fits D Y) {t : Tag} (ht : t ∈ tags)
    (b : Band) (z : Nat) (late : Bool) (f : Book) :
    Dominates b z late f D t (exactFrame b z late f Y t) := by
  refine ⟨fun _ _ _ => Nat.le_refl _,fun _ _ _ => Nat.le_refl _,fun _ _ _ _ => along_ok ..,?_⟩
  intro d n hn k
  exact h d _ (mem_tags_iff.mpr ((mem_tags_iff.mp ht).update k)) n hn

noncomputable def toNext (k : Nat) (a : Int) := if a < 0 then 4 else Nat.add k a.toNat

theorem next_eq (t : Tag) (k : Nat) (a : Int) :
    target t k a = update t (toNext k a) := by
  unfold target toNext
  split <;> rfl

variable {b : Band} {z : Nat} {w : Kind} {f : Book} {D : Field} {t : Tag} {F : Frame} {r : Profile}

noncomputable def feeWeight (w : Kind) (F : Frame) (r : Profile) (a : Int) :=
  let p := fixed (basis w) r
  weight (F.stock r.i (order r) (decide (a = -1)))
    (k0 p r.i r.n (order r)) (k1 p r.i r.n (order r))

theorem feeWeight_ok (hf : Dominates b z (basis w).late f D t F) (hr : r ∈ Word.verified w) (a : Int) :
    let v := ratio r.i r.n * AggregateFalling.rate b w r t a (amount b.scale z)
    0 ≤ v ∧ v ≤ amount S240 (feeWeight w F r a) := by
  have hi := (size_bound hr).2
  have hp := fixed_pos hi w
  refine ⟨Rat.mul_nonneg (ratio_nn ..) ((AggregateFalling.rate_pos hi b w t a).nn (amt_nn _ b.scale_pos)),?_⟩
  unfold AggregateFalling.rate
  refine Rat.le_trans (weight_bound hp b z _ _ _ _ _) (amount_mono s240_pos ?_)
  have ep : pay t a = (if decide (a = -1) then t.take 2 else t) := by simp [pay]
  rw [ep]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (hf.left ..)) (Nat.mul_le_mul_right _ (hf.right ..))

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateStep AggregateRates AggregateBasis
open AggregateCurve (Series along)
open AggregateFlow (unit Billed invoiceQ rawCost floorDen k0 k1 per_cent order)
open AggregateDual (sum_map)

theorem move_scale (j f k a p : Nat) (w u c : Rat) (d : Price) :
    action j f k a p w u (d.scale c) = (action j f k a p w u d).scale c := by
  unfold action
  rw [scale_in,scale_out]

theorem move_ratio (j f k a p i n : Nat) (w u y : Rat) (d : Price) :
    (action j f k a p (y*w) (y*u) d).scale (AggregateOverflow.scale i:Rat) =
    (action j f k a p w u (d.scale (AggregateOverflow.scale n:Rat))).scale (ratio i n * y) := by
  rw [← action_scale j f k a p w u y,move_scale]
  have hz : (AggregateOverflow.scale n:Rat) * ratio i n = (AggregateOverflow.scale i:Rat) :=
    erase_den _ _ (AggregateOverflow.scale_pos _)

  funext x
  simp only [Price.scale]
  grind

noncomputable def evaluate (F : Frame) (j i n k h : Nat) (d : Bool) (hs : List Hit) (o : Code) :=
  let v := F.after d n (toNext k o.key)
  Nat.add (Nat.mul (F.cost d i hs o.main) (encode (transfer j h k o.role o.pin v)))
          (Nat.mul (F.cost d i hs o.deep) (extra o.role v))

variable {b : Band} {z : Nat} {w : Kind} {f : Book} {D : Field} {t : Tag} {F : Frame} {r : Profile}

theorem quote_ok (hf : Dominates b z (basis w).late f D t F) (hr : r ∈ Word.verified w)
    (j : Nat) (o : Code) :
    Bounds unit ((quote b w j D r t ((o.entry (select f (basis w).late r.inc r.i t r.hits)).toOffer b)
      (amount b.scale z)).scale (AggregateOverflow.scale r.i:Rat))
      (Nat.mul (feeWeight w F r o.key) (evaluate F j r.i r.n r.k r.first r.inc r.hits o)) := by
  have hn := (size_bound hr).1
  delta quote Entry.toOffer
  simp only [Code.entry,next_eq]
  rw [move_ratio _ _ _ _ _ r.i r.n]
  exact (offer_ok (hf.after r.inc r.n (by omega) (toNext r.k o.key)) j r.first r.k o.role o.pin
    (hf.cost r.inc r.i r.hits o.main) (hf.cost r.inc r.i r.hits o.deep)).charge (feeWeight_ok hf hr o.key)

noncomputable def direct (w : Kind) (F : Frame) (j : Nat) (r : Profile) :=
  if j ≠ 0 ∨ r.inc = false then
    total (layout r.hits.length) fun o =>
      Nat.mul (feeWeight w F r o.key) (evaluate F j r.i r.n r.k r.first r.inc r.hits o)
  else 0

theorem mapped {α β : Type} (xs : List α) (g : α → β) (p : β → Price) :
    Price.sum (xs.map g) p = Price.sum xs (fun i => p (g i)) := by
  funext k
  exact sum_map xs g fun i => p i k

theorem row_ok (hf : Dominates b z (basis w).late f D t F) (hr : r ∈ Word.verified w) (j : Nat) :
    Bounds unit ((priceRow b w j (rates f (basis w).late b) D r t (amount b.scale z)).scale
      (AggregateOverflow.scale r.i:Rat)) (direct w F j r) := by
  unfold priceRow direct
  split
  · rw [entries_eq,mapped,AggregateOffers.sum_scale]
    exact Bounds.sum fun o _ => quote_ok hf hr j o
  rw [blank_scale]
  exact Bounds.zero

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateStep AggregateRates AggregateBasis
open AggregateCurve (Series along)
open AggregateFlow (unit Billed invoiceQ rawCost floorDen k0 k1 per_cent order)
open AggregateFlow (merge below_merge)


/-- A projection only needs to be maximized over its image. Its list of
distinct values is shared by all coordinates of the frame. -/
noncomputable def imageOf {α β : Type} [BEq β] (ts : List α) (f : α → β) :=
  (ts.map f).eraseDups

noncomputable def largest {α : Type} (xs : List α) (f : α → Nat) :=
  xs.foldr (fun x n => AggregateFlow.peak (f x) n) 0

theorem below_largest {α : Type} {xs : List α} {x : α} (hx : x ∈ xs) (f : α → Nat) :
    f x ≤ largest xs f := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    change f x ≤ f a - largest as f + largest as f
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    exact Nat.le_trans (ih h) (Nat.le_add_left ..)

theorem below_image {α β : Type} [BEq β] [LawfulBEq β] {ts : List α} {t : α}
    (ht : t ∈ ts) (f : α → β) (g : β → Nat) :
    g (f t) ≤ largest (imageOf ts f) g :=
  below_largest (List.mem_eraseDups.mpr (List.mem_map_of_mem ht)) g

noncomputable def observation (late d : Bool) (i : Nat) (t : Tag) :=
  let delta := loss d i t
  let x := if late then delta else Nat.add (Nat.mul delta 11) (AggregateRatesBook.hot d t)
  bindN x fun x => AggregateFlow.force (t.head? != some 0) fun h => (x,h)

noncomputable def ask (f : Book) (z : Nat) (hs : List Hit) (k : Nat) (a : Nat × Bool) :=
  bindN (slot (label hs) (seesHead hs && a.2)) fun row =>
  bindN hs.length fun len =>
    AggregateCoins.eval (lookup f row 0 a.1 len k) z

theorem ask_eq (f : Book) (late : Bool) (z : Nat) (t : Tag) (d : Bool) (i : Nat)
    (hs : List Hit) (k : Nat) :
    paid f late z t d i hs k = ask f z hs k (observation late d i t) := by
  unfold paid select ask observation lookup
  have zero (x : Nat) : Nat.add (Nat.mul 0 11) x = x := Nat.zero_add _
  cases late <;> simp only [Bool.false_eq_true,if_false,if_true,bindN_eq,AggregateFlow.force_eq,
    zero]

/-- A reset does not inspect any of the preceding history.
Costs 2 and 3 retain the same digit. -/
noncomputable def collapse (k : Nat) :=
  if Nat.ble 4 k then 4 else if Nat.ble 2 k then 2 else k

theorem collapse_ok (t : Tag) (k : Nat) : update t (collapse k) = update t k := by
  unfold collapse update
  simp only [Nat.ble_eq]
  split
  · rfl
  split
  · rename_i h h'
    have : k = 2 ∨ k = 3 := by omega
    rcases this with rfl|rfl <;> rfl
  rfl

noncomputable def following (ts : List Tag) (k : Nat) :=
  bindN (collapse k) fun v => imageOf ts fun t => update t v

theorem in_following {t : Tag} {ts : List Tag} (ht : t ∈ ts) (k : Nat) :
    update t k ∈ following ts k := by
  unfold following
  rw [bindN_eq,← collapse_ok t k]
  exact List.mem_eraseDups.mpr (List.mem_map_of_mem ht)
end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateStep AggregateRates AggregateBasis
open AggregateCurve (Series along)
open AggregateFlow (unit Billed invoiceQ rawCost floorDen k0 k1 per_cent order)
open AggregateFlow (merge below_merge)

noncomputable def combine (b : Band) (z : Nat) (late : Bool) (f : Book) (Y : Cells) (ts : List Tag) : Frame :=
  ⟨fun i r c => (merge ts fun t => (resources b z late t i r c).1,
                  merge ts fun t => (resources b z late t i r c).2),
   fun d i hs k => largest (imageOf ts (observation late d i)) (ask f z hs k),
   fun d n k p => largest (following ts k) fun u => Y d u n p⟩

variable {b : Band} {z : Nat} {w : Kind} {f : Book} {D : Field} {t : Tag} {Y : Cells}

theorem combined (h : Fits D Y) (ht : t ∈ tags) {ts : List Tag} (hs : t ∈ ts)
    (b : Band) (z : Nat) (late : Bool) (f : Book) :
    Dominates b z late f D t (combine b z late f Y ts) := by
  have e := exact_ok h ht b z late f
  refine ⟨fun i r c => below_merge hs (fun u => (resources b z late u i r c).1),
    fun i r c => below_merge hs (fun u => (resources b z late u i r c).2),?_,?_⟩
  · intro d i xs k
    apply (e.cost d i xs k).raise
    change paid f late z t d i xs k ≤ _
    rw [ask_eq]
    exact below_image hs _ _
  exact fun d n hn k p => (e.after d n hn k p).raise
    (below_largest (in_following hs k) fun u => Y d u n p)

/-- Residual histories are compared through the first two observed digits and
the remaining exposure. Any partition gives a valid majorant. -/
noncomputable def classOf (m : Nat) (t : Tag) : Nat :=
  let l := t.length
  let a := t.headD 0
  let s := firstTwo t
  if m = 20 then
    if l < 4 then l*5+s else 20+s*7+costly t 2
  else if m = 24 then
    if l < 4 then l+4*a else 12+s*7+costly t 2
  else if m = 5 then
    if l < 4 then l else 4+min 3 (costly t 1)
  else AggregateFlow.key m t

noncomputable def pool (m a : Nat) : List Tag := tags.filter fun u => Nat.beq (classOf m u) a

noncomputable def run (b : Band) (z : Nat) (late : Bool) (f : Book) (Y : Cells) (m : Nat)
    (t : Tag) (task : Frame → Nat) :=
  if AggregateFlow.exactAt m t then task (exactFrame b z late f Y t)
  else bindN (classOf m t) fun a => task (combine b z late f Y (pool m a))

theorem run_ok (b : Band) (z : Nat) (late : Bool) (f : Book)
    (h : Fits D Y) (ht : t ∈ tags) (m : Nat) (task : Frame → Nat) (p : Price)
    (ok : ∀ F, Dominates b z late f D t F → Bounds unit p (task F)) :
    Bounds unit p (run b z late f Y m t task) := by
  unfold run
  split
  · exact ok _ (exact_ok h ht ..)
  rw [bindN_eq]
  have hm : t ∈ pool m (classOf m t) := List.mem_filter.mpr ⟨ht,Nat.beq_refl _⟩
  exact ok _ (combined h ht hm ..)

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateStep AggregateRates AggregateBasis
open AggregateCurve (Series along)
open AggregateFlow (unit Billed invoiceQ rawCost floorDen k0 k1 per_cent order)
open AggregateFlow (merge below_merge)


/-- Skip a zero coefficient before evaluating the continuation. -/
noncomputable def scaleIf (w x : Nat) :=
  if Nat.beq w 0 then 0 else Nat.mul w x

theorem scaleIf_eq (w x : Nat) : scaleIf w x = Nat.mul w x := by
  unfold scaleIf
  split
  · rename_i h
    rw [Nat.eq_of_beq_eq_true h]
    exact (Nat.zero_mul _).symm
  rfl

noncomputable def sparse (F : Frame) (j i n k h : Nat) (d : Bool) (hs : List Hit) (o : Code) :=
  let v := F.after d n (toNext k o.key)
  let a := scaleIf (F.cost d i hs o.main) (encode (transfer j h k o.role o.pin v))
  if Nat.beq o.role 2 then
    Nat.add a (scaleIf (F.cost d i hs o.deep) (extra o.role v))
  else a

theorem sparse_eq (F : Frame) (j i n k h : Nat) (d : Bool) (hs : List Hit) (o : Code) :
    sparse F j i n k h d hs o = evaluate F j i n k h d hs o := by
  unfold sparse evaluate
  simp only [scaleIf_eq]
  split
  · rfl
  next hh =>
    have ho : o.role ≠ 2 := fun he => hh (by rw [he]; rfl)
    rw [extra,if_neg ho]
    rfl

/-- There are only two availability prices for a given word. Compute the
common factor after adding all offers that keep the exposure. -/
noncomputable def grouped (v : Code → Nat) (w : Bool → Nat) : Nat → Nat
  | 0 => Nat.mul (w false) (v ⟨0,0,0,0,7⟩)
  | 1 =>
    let keep := Nat.add (v ⟨1,1,1,0,7⟩)
      (Nat.add (v ⟨2,1,2,1,7⟩) (Nat.add (v ⟨3,1,3,2,7⟩) (v ⟨-2,2,0,3,4⟩)))
    Nat.add (Nat.mul (w false) keep) (Nat.mul (w true) (v ⟨-1,2,0,5,6⟩))
  | n+2 =>
    let keep := Nat.add (v ⟨4,1,2*(n+2),0,7⟩) (v ⟨4,1,3*(n+2),1,7⟩)
    Nat.add (Nat.mul (w false) keep) (Nat.mul (w true) (v ⟨-1,3,0,2,7⟩))

theorem grouped_eq (v : Code → Nat) (w : Bool → Nat) (n : Nat) :
    grouped v w n = total (layout n) (fun o => Nat.mul (w (decide (o.key = -1))) (v o)) := by
  have mul (x y z : Nat) : Nat.mul x (Nat.add y z) = Nat.add (Nat.mul x y) (Nat.mul x z) :=
    Nat.mul_add .. 
  have add (x y z : Nat) : Nat.add (Nat.add x y) z = Nat.add x (Nat.add y z) :=
    Nat.add_assoc ..
  match n with
  | 0 => rfl
  | 1 | _+2 =>
    simp only [grouped,mul,add]
    rfl

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateStep AggregateRates AggregateBasis
open AggregateCurve (Series along)
open AggregateFlow (unit Billed invoiceQ rawCost floorDen k0 k1 per_cent order)
open AggregateFlow (force force_eq lineAt partOf split_line)
open AggregateDual (sum_filter sum_add eq_sum)

structure Atom where
  i : Nat
  n : Nat
  k : Nat
  h : Nat
  power : Nat
  a : Nat
  c : Nat
  d : Bool
  hs : List Hit

noncomputable def assemble (w : Kind) (r : Profile) : Atom :=
  let p := fixed (basis w) r
  let l := order r
  ⟨r.i,r.n,r.k,r.first,l,k0 p r.i r.n l,k1 p r.i r.n l,r.inc,r.hits⟩

noncomputable def prepare (u v : Nat → Nat → Nat → Nat) (i n k h x : Nat) (d : Bool)
    (table : Nat → List Hit) :=
  force d fun d =>
  bindN i fun i => bindN n fun n => bindN k fun k =>
  bindN h fun h => bindN (Nat.sub (Nat.add n k) i) fun l =>
  bindN (u i n l) fun a => bindN (v i n l) fun c =>
  bindN x fun v => Atom.mk i n k h l a c d (table v)

theorem prepared (u v : Nat → Nat → Nat → Nat) (i n k h x : Nat) (d : Bool)
    (table : Nat → List Hit) :
    prepare u v i n k h x d table =
      let r := Nat.sub (Nat.add n k) i
      Atom.mk i n k h r (u i n r) (v i n r) d (table x) := by
  unfold prepare
  cases d <;> rfl

noncomputable def compile (w : Kind) (g : GridProfile) :=
  let p := fixed (basis w) g.toProfile
  prepare (k0 p) (k1 p) g.i g.n g.k g.first g.hitsIdx g.inc hitTab.get

theorem compile_eq (w : Kind) (g : GridProfile) : compile w g = assemble w g.toProfile :=
  prepared (k0 (fixed (basis w) g.toProfile)) (k1 (fixed (basis w) g.toProfile))
    g.i g.n g.k g.first g.hitsIdx g.inc hitTab.get

noncomputable def walk (F : Frame) (j : Nat) : Atom → Nat
  | ⟨i,n,k,h,r,a,c,d,hs⟩ =>
    if j ≠ 0 ∨ d = false then
      grouped (sparse F j i n k h d hs) (fun u => weight (F.stock i r u) a c) hs.length
    else 0

theorem walk_eq (w : Kind) (F : Frame) (j : Nat) (r : Profile) :
    walk F j (assemble w r) = direct w F j r := by
  unfold assemble
  simp only [walk,grouped_eq,sparse_eq]
  rfl

structure Plan where
  small : Nat
  medium : Nat
  large : Nat
  lo : Nat
  hi : Nat
  multi : Nat := 0
  triple : Nat := 0

noncomputable def level (s : Plan) (g : GridProfile) :=
  let count := (hitTab.get g.hitsIdx).length
  Nat.add (partOf g) (if Nat.ble 3 count then s.triple else if Nat.beq count 2 then s.multi else 0)

noncomputable def part (s : Plan) (g : GridProfile) :=
  if Nat.ble (level s g) s.lo then 0 else if Nat.ble (level s g) s.hi then 1 else 2

noncomputable def slice (s : Plan) (xs : List GridProfile) (k : Nat) :=
  xs.filter fun g => Nat.beq (part s g) k

noncomputable def program (s : Plan) (w : Kind) (d : Bool) (i k : Nat) :=
  (slice s (lineAt w d i) k).map (compile w)

noncomputable def path (s : Plan) (b : Band) (z j : Nat) (f : Book) (Y : Cells) (w : Kind)
    (d : Bool) (t : Tag) (i m k : Nat) :=
  run b z (basis w).late f Y m t (fun F => total (program s w d i k) (walk F j))

noncomputable def inner (s : Plan) (b : Band) (z j : Nat) (f : Book) (Y : Cells) (w : Kind)
    (d : Bool) (t : Tag) (i : Nat) :=
  let go := path s b z j f Y w d t i
  Nat.add (go s.small 0) (Nat.add (go s.medium 1) (go s.large 2))

theorem split_prices (s : Plan) (ls : List GridProfile) (v : GridProfile → Price) :
    Price.sum ls v = (Price.sum (slice s ls 0) v).plus
      ((Price.sum (slice s ls 1) v).plus (Price.sum (slice s ls 2) v)) := by
  funext p
  unfold slice Price.sum Price.plus
  dsimp only
  rw [sum_filter,sum_filter,sum_filter,← sum_add,← sum_add]
  apply eq_sum
  intro g _
  unfold part
  split
  · change _ = v g p + (0 + 0)
    rw [Rat.zero_add,Rat.add_zero]
  split
  · change _ = 0 + (v g p + 0)
    rw [Rat.add_zero,Rat.zero_add]
  change _ = 0 + (0 + v g p)
  rw [Rat.zero_add,Rat.zero_add]

theorem in_slice {s : Plan} {w : Kind} {d : Bool} {i k : Nat} {g : GridProfile}
    (hg : g ∈ slice s (lineAt w d i) k) : g.toProfile ∈ Word.verified w := by
  rw [← gridCatalog_sound]
  exact List.mem_map_of_mem ((List.mem_filter.mp (List.mem_filter.mp hg).1).1)

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateStep AggregateRates AggregateBasis
open AggregateCurve (Series along)
open AggregateFlow (unit Billed invoiceQ rawCost floorDen k0 k1 per_cent order)
open AggregateFlow (force force_eq lineAt partOf split_line)
open AggregateDual (sum_filter sum_add eq_sum)

variable {b : Band} {z j : Nat} {w : Kind} {f : Book} {D : Field} {t : Tag} {Y : Cells}
noncomputable def row (b : Band) (z j : Nat) (w : Kind) (f : Book) (D : Field) (t : Tag) (g : GridProfile) :=
  (priceRow b w j (rates f (basis w).late b) D g.toProfile t (amount b.scale z)).scale (AggregateOverflow.scale g.i:Rat)

theorem path_ok (s : Plan) (h : Fits D Y) (ht : t ∈ tags) (d : Bool) (i m k : Nat) :
    Bounds unit (Price.sum (slice s (lineAt w d i) k) (row b z j w f D t))
      (path s b z j f Y w d t i m k) := by
  unfold path
  refine run_ok b z (basis w).late f h ht m _ _ ?_
  intro F hf
  unfold program AggregateCoins.total
  rw [List.foldr_map]
  apply Bounds.sum
  intro g hg
  rw [compile_eq,walk_eq]
  exact row_ok hf (in_slice hg) j

theorem sum_line (w : Kind) (d : Bool) (i : Nat) (v : Profile → Price) :
    (Price.sum (Word.verified w) fun r => if d = r.debt then if i = r.i then v r else Price.blank
      else Price.blank).scale (AggregateOverflow.scale i:Rat) =
    Price.sum (lineAt w d i) fun g => (v g.toProfile).scale (AggregateOverflow.scale g.i:Rat) := by
  rw [AggregateOffers.sum_scale]
  funext k
  refine Eq.trans ?_ (split_line w d i (fun r => (v r).scale (AggregateOverflow.scale r.i:Rat) k))
  apply eq_sum
  intro r _
  dsimp only
  split
  · split
    · subst i
      rfl
    rw [blank_scale]
    rfl
  rw [blank_scale]
  rfl

theorem inner_ok (s : Plan) (h : Fits D Y) (ht : t ∈ tags) (d : Bool) (i : Nat) :
    Bounds unit ((AggregateOffers.ordinary b w j (rates f (basis w).late b) D (amount b.scale z) d t i).scale
      (AggregateOverflow.scale i:Rat)) (inner s b z j f Y w d t i) := by
  unfold AggregateOffers.ordinary
  rw [sum_line,split_prices s]
  exact (path_ok s h ht d i s.small 0).add
    ((path_ok s h ht d i s.medium 1).add (path_ok s h ht d i s.large 2))

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateGate (Matrix)
open AggregateDual (active)
open AggregateOverflow (scale_pos)

noncomputable def resume (v : Vector) := Nat.add (Nat.add (v .repaired) (v .broad)) (v .first)

theorem restart_ok {d : Price} {v : Vector} (h : Agree d v) (c : Rat) (x : Price)
    (he : d = x.scale c) : Pays (c*x.restart) (resume v) := by
  subst d
  unfold Price.restart
  rw [Rat.mul_add,Rat.mul_add]
  exact ((h .repaired).add (h .broad)).add (h .first)

/-- Above the ordinary kernel the only observation of a continuation is
the cost of a restart at the empty history. -/
structure State (D : Field) (Y : Cells) : Prop where
  low : Fits D Y
  reset : ∀ d n, n ≤ 79 →
    Pays ((AggregateOverflow.scale n:Rat) * (D d [] n).restart) (resume (Y d [] (min 7 n)))

noncomputable def resetN (Y : Cells) (a n : Nat) :=
  Nat.add (resume (Y false [] n)) (product a (resume (Y true [] n)))

noncomputable def feeSum (M : Matrix) (Y : Cells) (a i : Nat) :=
  total (List.range 8) fun n => ceil (Nat.mul (M i n) (resetN Y a n)) AggregateOverflow.base

noncomputable def factorN (b : Band) (z i : Nat) :=
  let r := Nat.sub 7 i
  liftQ (Nat.mul (Nat.pow 100 r) (Nat.pow (ceiling b) r)) (Nat.pow (free b z 0) r)

noncomputable def highN (b : Band) (z : Nat) (M : Matrix) (Y : Cells) (a : Nat) (d : Bool) (i : Nat) :=
  if d then 0 else product (factorN b z i) (feeSum M Y a i)

variable {D : Field} {Y : Cells} {P : Rat → Rat} {w : Kind} {b : Band}
variable {a z : Nat} {M : Matrix}

theorem factor_ok (b : Band) (z i : Nat) :
    Pays (AggregateOffers.stretch b i (amount b.scale z)) (factorN b z (min 7 i)) := by
  have he : Nat.sub 7 (min 7 i) = 7-i := by change 7 - min 7 i = 7-i; omega
  unfold AggregateOffers.stretch factorN
  rw [point,pow_amount hundred,amt_mul _ _ (Nat.pow_pos hundred) (Nat.pow_pos (ceiling_pos b)),Nat.mul_one,he]
  exact rounded_amount (Nat.mul_pos (Nat.pow_pos hundred) (Nat.pow_pos (ceiling_pos b)))

theorem State.charge (h : State D Y) (ha : Pays (P (amount b.scale z)) a)
    (n : Nat) (hn : n ≤ 79) :
    Pays ((AggregateOverflow.scale n:Rat) * restart (P (amount b.scale z)) D n)
      (resetN Y a (min 7 n)) := by
  unfold restart
  rw [Rat.mul_add]
  have he (x y z : Rat) : x * (y*z) = y*(x*z) := by grind
  rw [he (AggregateOverflow.scale n:Rat) (P _)]
  exact (h.reset false n hn).add (ha.mul (h.reset true n hn))

theorem State.total (h : State D Y) (ha : Pays (P (amount b.scale z)) a)
    (hb : ceiling b ≤ 79) (hm : AggregateGate.check M w (ceiling b)) (i : Nat) (hi : i ≤ ceiling b) :
    Pays ((AggregateOverflow.scale i:Rat) * collect (active (ceiling b))
      (fun n => coeff b w i n * restart (P (amount b.scale z)) D n))
      (feeSum M Y a (min 7 i)) := by
  let r := restart (P (amount b.scale z)) D
  let R := fun n => amount Q192 (resetN Y a n)
  have hn (n : Nat) (hl : n ≤ ceiling b) : 0 ≤ r n := by
    have hp : 0 < (AggregateOverflow.scale n:Rat) := Rat.natCast_pos.mpr (scale_pos n)
    have hk := (h.charge ha n (Nat.le_trans hl hb)).pos
    apply Rat.le_of_mul_le_mul_left _ hp
    rw [Rat.mul_zero]
    exact hk
  have hu := AggregateGate.bound (r:=r) (R:=R) hi hb hm hn (fun _ => amt_nn _ qpos)
    (fun n hl => (h.charge ha n (Nat.le_trans hl hb)).le)
  have hs : Pays (AggregateGate.reduce M R (min 7 i)) (feeSum M Y a (min 7 i)) :=
    add_up fun n _ => (exactQ (resetN Y a n)).weight AggregateOverflow.base_pos (M (min 7 i) n)
  refine ⟨Rat.mul_nonneg Rat.natCast_nonneg ?_,Rat.le_trans hu hs.le⟩
  apply AggregateDual.nn_sum
  intro n hn'
  exact Rat.mul_nonneg (coeff_nn w hi n) (hn n (Nat.le_of_lt_succ (List.mem_range.mp hn')))

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateGate (Matrix)
open AggregateDual (active)
open AggregateOverflow (scale_pos)
open AggregateFlow (unit invoiceQ)

noncomputable def credit (p : Nat) := caps p p 0 0 0

theorem blank_agree : Agree Price.blank (credit 0) := by
  intro i
  cases i <;> exact AggregateCoins.zero

theorem credit_ok {a : Rat} {v : Nat} (h : Pays a v) :
    Agree (prices a a 0 0 0 0) (credit v) := by
  intro i
  cases i <;> first | exact h | exact AggregateCoins.zero

theorem Agree.add {p q : Price} {v u : Vector} (h : Agree p v) (g : Agree q u) :
    Agree (p.plus q) (fun k => Nat.add (v k) (u k)) :=
  fun k => (h k).add (g k)

theorem credit_scale (a c : Rat) :
    (prices a a 0 0 0 0).scale c = prices (c*a) (c*a) 0 0 0 0 := by
  funext k
  cases k <;> first | rfl | exact Rat.mul_zero _

variable {D : Field} {Y : Cells} {P : Rat → Rat} {w : Kind} {b : Band}
variable {a z j : Nat} {M : Matrix} {f : Book}

theorem State.high (h : State D Y) (ha : Pays (P (amount b.scale z)) a)
    (hb : ceiling b ≤ 79) (hm : AggregateGate.check M w (ceiling b)) (d : Bool) (t : Tag) (i : Nat) :
    Agree ((AggregateOffers.high b w P D (amount b.scale z) d t i).scale (AggregateOverflow.scale i:Rat))
      (credit (highN b z M Y a d (min 7 i))) := by
  unfold AggregateOffers.high
  split
  · rw [blank_scale]
    intro k
    exact AggregateCoins.zero.raise (Nat.zero_le _)
  next hi =>
    have hd : d = false := by cases d <;> simp_all only [Bool.false_eq_true, true_or,not_true_eq_false]
    have he : i ≤ ceiling b := by omega
    rw [credit_scale]
    apply credit_ok
    unfold highSum highN
    rw [hd,if_neg (by decide : ¬false = true)]
    have swap (u v w : Rat) : u*(v*w) = v*(u*w) := by grind
    rw [swap]
    exact (factor_ok ..).mul (h.total ha hb hm i he)

theorem no_word (b : Band) (w : Kind) (j : Nat) (f : Tariff) (D : Field) (x : Rat)
    (d : Bool) (t : Tag) (n : Nat) (hn : 7 ≤ n) :
    AggregateOffers.ordinary b w j f D x d t n = Price.blank := by
  funext k
  unfold AggregateOffers.ordinary Price.sum Price.blank
  refine Eq.trans (AggregateDual.eq_sum ?_) (AggregateDual.zero_sum _)
  intro r hr
  have hh := AggregateStep.size_bound hr
  have he : n ≠ r.i := by omega
  dsimp only
  by_cases hx : d = r.debt
  · rw [if_pos hx,if_neg he]
  rw [if_neg hx]

noncomputable def transform (b : Band) (w : Kind) (j : Nat) (f : Book) (P : Rat → Rat) (D : Field) (x : Rat) :=
  AggregateRing.plus (AggregateOffers.high b w P D x)
    (AggregateOffers.ordinary b w j (rates f (basis w).late b) D x)

noncomputable def step (s : Plan) (b : Band) (w : Kind) (M : Matrix) (z j : Nat) (f : Book) (a : Nat) (Y : Cells) : Cells :=
  fun d t i =>
    let v := credit (highN b z M Y a d i)
    if Nat.ble 7 i then v else
      let p := inner s b z j f Y w d t i
      fun k => Nat.add (v k) (invoiceQ (read p k))

noncomputable def Safe (s : Plan) (b : Band) (w : Kind) (z j : Nat) (f : Book) (Y : Cells) :=
  ∀ d t, t ∈ tags → ∀ i, i < 7 → inner s b z j f Y w d t i < limit

theorem step_all {s : Plan} (h : State D Y) (ha : Pays (P (amount b.scale z)) a)
    (hb : ceiling b ≤ 79) (hm : AggregateGate.check M w (ceiling b))
    (hs : Safe s b w z j f Y) (d : Bool) {t : Tag} (ht : t ∈ tags) (i : Nat) :
    Agree ((transform b w j f P D (amount b.scale z) d t i).scale (AggregateOverflow.scale i:Rat))
      (step s b w M z j f a Y d t (min 7 i)) := by
  unfold transform AggregateRing.plus step
  rw [AggregateOffers.scale_plus]
  have hx := h.high ha hb hm d t i
  by_cases hi : 7 ≤ i
  · rw [no_word _ _ _ _ _ _ _ _ _ hi,blank_scale]
    rw [Nat.min_eq_left hi] at hx ⊢
    have hp (p : Price) : p.plus Price.blank = p := by funext k; exact Rat.add_zero _
    rw [hp]
    exact hx
  have hh := Nat.min_eq_right (by omega : i ≤ 7)
  rw [hh] at hx ⊢
  have hk : Nat.ble 7 i ≠ true := fun h => hi (Nat.le_of_ble_eq_true h)
  rw [if_neg hk]
  exact Agree.add hx ((inner_ok s h.low ht d i).pay (hs d t ht i (by omega)))

theorem step_ok {s : Plan} (h : State D Y) (ha : Pays (P (amount b.scale z)) a)
    (hb : ceiling b ≤ 79) (hm : AggregateGate.check M w (ceiling b))
    (hs : Safe s b w z j f Y) :
    State (transform b w j f P D (amount b.scale z)) (step s b w M z j f a Y) := by
  constructor
  · intro d t ht i hi
    have hx := step_all h ha hb hm hs d ht i
    rwa [Nat.min_eq_right (by omega : i ≤ 7)] at hx
  exact fun d n _ => restart_ok (step_all h ha hb hm hs d nil_mem n) _ _ rfl

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 23000
set_option exponentiation.threshold 5400
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateStep (Node nodes)
open AggregateDual (sum_left sum_map sum_add)
open AggregateRing.Strong (scheme)

/-- The ordinary and discounted quadrature use the same positions. -/
structure Point where
  tick : Nat
  plain : Owner → Nat
  tilted : Owner → Nat

noncomputable def points (d : AggregateRing.Plan) : List Point :=
  let a := nodes ⟨d.band,d.plain⟩
  let b := nodes ⟨d.band,d.discount⟩
  a.zipWith (fun v w => Point.mk v.tick v.mass w.mass) b

theorem synchronous {d : AggregateRing.Plan} (hd : d ∈ scheme) (u : Owner) :
    (d.plain u).all d.band.scale = (points d).map (fun v => Tick.mk v.tick (v.plain u)) ∧
    (d.discount u).all d.band.scale = (points d).map (fun v => Tick.mk v.tick (v.tilted u)) := by
  simp only [scheme,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases u <;> constructor <;> rfl

noncomputable def Point.x (v : Point) (b : Band) := amount b.scale v.tick
noncomputable def Point.a (v : Point) (u : Owner) := outside .strong u * (v.plain u:Rat)
noncomputable def Point.c (v : Point) (u : Owner) := discountedOutside .strong u * (v.tilted u:Rat)

noncomputable def Point.aN (v : Point) (u : Owner) := weightN ⟨v.tick,v.plain⟩ .strong u

noncomputable def Point.cN (v : Point) (u : Owner) :=
  liftQ (Nat.mul (Nat.mul C (AggregateMoment.divisor .strong)) (Nat.pow 200 79))
    (Nat.mul (v.tilted u) (startWeight u))

theorem Point.a_ok (v : Point) (u : Owner) : Pays (v.a u) (v.aN u) :=
  weight_ok ⟨v.tick,v.plain⟩ .strong u

theorem Point.c_ok (v : Point) (u : Owner) : Pays (v.c u) (v.cN u) := by
  have hc : 0 < C := by decide
  have hd := divisor_pos Tier.strong
  unfold Point.c discountedOutside outside
  rw [pre_weight,amt_mul _ _ hc hd,Nat.mul_one,amt_mul _ _ (Nat.mul_pos hc hd) rebate_pos,
    Nat.mul_one,Rat.mul_comm,AggregateBasis.put_cast]
  exact rounded_amount (Nat.mul_pos (Nat.mul_pos hc hd) rebate_pos)

noncomputable def weighted (a c : Rat) (p : Price) : Price
  | .compact => c*p .compact
  | .clean => c*p .clean
  | i => a*p i

noncomputable def weightField (a c : Rat) (D : Field) : Field :=
  fun d t i => weighted a c (D d t i)

noncomputable def charge (v : Point) (b : Band) (p : Approx) (u : Owner) :=
  (weighted (v.a u) (v.c u) (p b u (v.x b))).start

theorem rewrite_part {d : AggregateRing.Plan} (hd : d ∈ scheme) (p : Approx) (u : Owner) :
    AggregateRing.part d .strong p u =
      collect (points d) (fun v => charge v d.band p u) := by
  have hh := synchronous hd u
  unfold AggregateRing.part Band.compressed cleanPayment integrate AggregateMoment.points
  rw [hh.1,hh.2,sum_map,sum_map,sum_map,sum_map,← sum_left,← sum_left,← sum_add]
  apply AggregateDual.eq_sum
  intro v _
  change outside .strong u * ((v.plain u:Rat)*p d.band u (v.x d.band) .fresh) +
    discountedOutside .strong u * ((v.tilted u:Rat)*p d.band u (v.x d.band) .clean) =
    outside .strong u * (v.plain u:Rat) * p d.band u (v.x d.band) .fresh +
      discountedOutside .strong u * (v.tilted u:Rat) * p d.band u (v.x d.band) .clean
  rw [Rat.mul_assoc (outside ..),Rat.mul_assoc (discountedOutside ..)]

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateStep (divisorOf support support_nn support_le dv_pos)
open AggregateRoot (tagHot)
open AggregatePanel (TripleCost panel castCost openCost)

noncomputable def together (Y Z : Cells) : Cells :=
  fun d t i k => Nat.add (Y d t i k) (Z d t i k)

theorem State.add {D E : Field} {Y Z : Cells} (h : State D Y) (g : State E Z) :
    State (AggregateRing.plus D E) (together Y Z) := by
  constructor
  · intro d t ht n hn
    unfold AggregateRing.plus
    rw [AggregateOffers.scale_plus]
    exact Agree.add (h.low d t ht n hn) (g.low d t ht n hn)
  intro d n hn
  have add (p q : Price) : (p.plus q).restart = p.restart + q.restart := by
    unfold Price.restart Price.plus
    grind
  have sum (p q : Vector) : resume (fun k => Nat.add (p k) (q k)) = Nat.add (resume p) (resume q) := by
    change p .repaired+q .repaired+(p .broad+q .broad)+(p .first+q .first) =
      p .repaired+p .broad+p .first+(q .repaired+q .broad+q .first)
    ac_rfl
  unfold AggregateRing.plus together
  rw [add,Rat.mul_add,sum]
  exact (h.reset d n hn).add (g.reset d n hn)

noncomputable def priceAt (b : Band) (v : Point) (u : Owner) : Field :=
  weightField (v.a u) (v.c u) (AggregateTerminal.price b u (v.x b))

noncomputable def slotN (u : Owner) (n f x : Nat) :=
  product f (ceil (Nat.mul 1 x) (Nat.pow (divisorOf u) n))

theorem slot_ok {w y : Rat} {a x : Nat} (hw : Pays w a) (hy : Pays y x) (u : Owner) (n : Nat) :
    Pays ((AggregateOverflow.scale n:Rat) * (w*(AggregateModel.discount (width u) n*y)))
      (slotN u (min 7 n) a x) := by
  have rearrange (s h r t : Rat) : s*(h*(r*t)) = h*((s*r)*t) := by grind
  change Pays (AggregateStep.factor n * _) _
  rw [rearrange,AggregateStep.cancel]
  refine hw.mul ⟨Rat.mul_nonneg (support_nn ..) hy.pos,?_⟩
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (support_le u n) hy.pos)
    (hy.weight (Nat.pow_pos (dv_pos u) (n:=min 7 n)) 1).le

noncomputable def seedVector (a c r f : Nat) : Vector
  | .fresh | .repaired => a
  | .broad => c
  | .compact => r
  | .clean => 0
  | .first => f

theorem seedVector_eq (a c r s f : Nat) :
    resume (seedVector a c r f) = resume (seedVector a c s f) := rfl

noncomputable def numbers (b : Band) (v : Point) (u : Owner) (t : Tag) (m : Nat) :=
  bindN (t.headD 0) fun e => bindN (tagHot t) fun h =>
    (AggregateTerminal.family b u e h m).map (fun p => eval p v.tick)

noncomputable def quoteVector (u : Owner) (a c m n : Nat) (p : TripleCost Nat) : Vector :=
  let cost := slotN u m a
  seedVector (cost p.miss) (cost p.hit) (slotN u m c (tilted n p.hit)) (cost p.extra)

theorem quote_resume (u : Owner) (a c m n k : Nat) (p : TripleCost Nat) :
    resume (quoteVector u a c m n p) = resume (quoteVector u a c m k p) :=
  seedVector_eq .. 

theorem agreeVector {a c r f : Nat} {x y z w : Rat}
    (ha : Pays x a) (hc : Pays y c) (hr : Pays z r) (hf : Pays w f) :
    Agree (prices x x y z 0 w) (seedVector a c r f) := by
  intro k
  cases k
  · exact ha
  · exact ha
  · exact hc
  · exact hr
  · exact AggregateCoins.zero
  exact hf

theorem weighted_price (u : Owner) (y z : Rat) (n : Nat) (r : TripleCost Rat) :
    (weighted y z (openCost (width u) n r)).scale (AggregateOverflow.scale n:Rat) =
      let s := (AggregateOverflow.scale n:Rat)
      let d := AggregateModel.discount (width u) n
      let a := s * (y*(d*r.miss))
      prices a a (s*(y*(d*r.hit))) (s*(z*(d*(invTilt n * r.hit)))) 0 (s*(y*(d*r.extra))) := by
  funext k
  cases k <;> try rfl
  change (AggregateOverflow.scale n:Rat)*(z*(AggregateModel.discount (width u) n*0)) = 0
  rw [Rat.mul_zero,Rat.mul_zero,Rat.mul_zero]

theorem quote_price {u : Owner} {a c : Nat} {y z : Rat} {p : TripleCost Nat} {r : TripleCost Rat}
    (hy : Pays y a) (hz : Pays z c) (n : Nat)
    (hm : Pays r.miss p.miss) (hh : Pays r.hit p.hit) (he : Pays r.extra p.extra) :
    Agree ((weighted y z (openCost (width u) n r)).scale (AggregateOverflow.scale n:Rat))
      (quoteVector u a c (min 7 n) n p) := by
  rw [weighted_price]
  unfold quoteVector
  exact agreeVector (slot_ok hy hm u n) (slot_ok hy hh u n)
    (slot_ok hz (tilt_pay hh n) u n) (slot_ok hy he u n)

noncomputable def opening (b : Band) (v : Point) (u : Owner) (t : Tag) (m n : Nat) : Vector :=
  quoteVector u (v.aN u) (v.cN u) m n (numbers b v u t m)

noncomputable def buildCells (k : Tag → Nat → Nat → Vector) : Cells :=
  fun d t n => if d then credit 0 else k t n n

noncomputable def initial (b : Band) (v : Point) (u : Owner) := buildCells (opening b v u)

theorem opening_ok (b : Band) (v : Point) (u : Owner) (t : Tag) (n : Nat) :
    Agree ((priceAt b v u false t n).scale (AggregateOverflow.scale n:Rat))
      (opening b v u t (min 7 n) n) := by
  let p := AggregateTerminal.family b u (t.headD 0) (tagHot t) (min 7 n)
  unfold opening numbers
  rw [bindN_eq,bindN_eq]
  exact quote_price (u:=u) (p:=p.map (fun x => eval x v.tick))
    (r:=p.map (fun x => AggregateCurve.along x b (v.x b))) (v.a_ok u) (v.c_ok u) n
    (along_ok p.miss b v.tick) (along_ok p.hit b v.tick) (along_ok p.extra b v.tick)

theorem debt_blank (b : Band) (v : Point) (u : Owner) (t : Tag) (i : Nat) :
    priceAt b v u true t i = Price.blank := by
  funext k
  cases k <;> exact Rat.mul_zero _

theorem build_state {D : Field} (k : Tag → Nat → Nat → Vector)
    (ho : ∀ t i, Agree ((D false t i).scale (AggregateOverflow.scale i:Rat)) (k t (min 7 i) i))
    (hd : ∀ t i, D true t i = Price.blank)
    (hr : ∀ t m i j, resume (k t m i) = resume (k t m j)) :
    State D (buildCells k) := by
  constructor
  · intro d t _ i hi
    cases d
    · have h := ho t i
      rw [Nat.min_eq_right (by omega : i ≤ 7)] at h
      exact h
    rw [hd,blank_scale]
    exact blank_agree
  intro d i _
  cases d
  · unfold buildCells
    rw [if_neg (by decide : ¬false = true),hr [] (min 7 i) _ i]
    exact restart_ok (ho [] i) (AggregateOverflow.scale i:Rat) (D false [] i) rfl
  rw [hd]
  exact restart_ok blank_agree (AggregateOverflow.scale i:Rat) Price.blank (blank_scale _).symm

theorem initial_ok (b : Band) (v : Point) (u : Owner) : State (priceAt b v u) (initial b v u) :=
  build_state (opening b v u) (opening_ok b v u) (debt_blank b v u)
    fun t m i j => quote_resume u (v.aN u) (v.cN u) m i j (numbers b v u t m)

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateGate (Matrix)
open AggregateFlow (invoiceQ force force_eq)
open AggregateCurve (along)

noncomputable def leVector (u v : Vector) : Bool :=
  Nat.ble (u .fresh) (v .fresh) && Nat.ble (u .repaired) (v .repaired) &&
  Nat.ble (u .broad) (v .broad) && Nat.ble (u .compact) (v .compact) &&
  Nat.ble (u .clean) (v .clean) && Nat.ble (u .first) (v .first)

theorem leVector_ok {u v : Vector} (h : leVector u v) (k : Slot) : u k ≤ v k := by
  simp only [leVector,Bool.and_eq_true,Nat.ble_eq] at h
  cases k <;> grind

theorem State.raise {D : Field} {Y Z : Cells} (h : State D Y)
    (hu : ∀ d t, t ∈ tags → ∀ i, i < 8 → ∀ k, Y d t i k ≤ Z d t i k) : State D Z := by
  refine ⟨fun d t ht i hi k => (h.low d t ht i hi k).raise (hu d t ht i hi k),?_⟩
  intro d n hn
  have hq := hu d [] nil_mem (min 7 n) (by omega)
  exact (h.reset d n hn).raise (Nat.add_le_add (Nat.add_le_add (hq _) (hq _)) (hq _))

/-- One stage of the calculation. A candidate continuation only needs
to dominate its predecessor's image under the common positive operator. -/
structure Stage where
  plan : Plan
  b : Band
  w : Kind
  M : Matrix
  z : Nat
  j : Nat
  f : Book

noncomputable def Stage.a (q : Stage) := AggregateCoins.eval q.f.prior q.z

noncomputable def Stage.next (q : Stage) (D : Field) :=
  transform q.b q.w q.j q.f (along q.f.prior q.b) D (amount q.b.scale q.z)

noncomputable def Stage.move (q : Stage) (Y : Cells) :=
  step q.plan q.b q.w q.M q.z q.j q.f q.a Y

noncomputable def Stage.accept (q : Stage) (Y Z : Cells) (d : Bool) (t : Tag) (i : Nat) : Bool :=
  let v := credit (highN q.b q.z q.M Y q.a d i)
  if Nat.ble 7 i then leVector v (Z d t i) else
    bindN (inner q.plan q.b q.z q.j q.f Y q.w d t i) fun p =>
      Nat.blt p limit && leVector (fun k => Nat.add (v k) (invoiceQ (read p k))) (Z d t i)

theorem accept_ok {q : Stage} {Y Z : Cells} {d : Bool} {t : Tag} {i : Nat}
    (h : q.accept Y Z d t i) :
    (i < 7 → inner q.plan q.b q.z q.j q.f Y q.w d t i < limit) ∧
    (∀ k, q.move Y d t i k ≤ Z d t i k) := by
  unfold Stage.accept at h
  unfold Stage.move step
  split
  · next he =>
      rw [if_pos he] at h
      have hh := Nat.le_of_ble_eq_true he
      exact ⟨fun _ => by omega,leVector_ok h⟩
  next he =>
    rw [if_neg he,bindN_eq,Bool.and_eq_true] at h
    exact ⟨fun _ => Nat.le_of_ble_eq_true h.1,leVector_ok h.2⟩

noncomputable def Stage.checked (q : Stage) (Y Z : Cells) :=
  ∀ d t, t ∈ tags → ∀ i, i < 8 → q.accept Y Z d t i = true

theorem State.advance {D : Field} {Y Z : Cells} {q : Stage} (h : State D Y)
    (hb : ceiling q.b ≤ 79) (hm : AggregateGate.check q.M q.w (ceiling q.b))
    (hv : q.checked Y Z) : State (q.next D) Z := by
  have hs : Safe q.plan q.b q.w q.z q.j q.f Y :=
    fun d t ht i hi => (accept_ok (hv d t ht i (by omega))).1 hi
  have hm' := step_ok (P:=along q.f.prior q.b) h (along_ok q.f.prior q.b q.z) hb hm hs
  exact hm'.raise fun d t ht i hi => (accept_ok (hv d t ht i hi)).2

noncomputable def Stage.checkAt (q : Stage) (Y Z : Cells) (r ti : Nat) :=
  force (Nat.ble 8 r) fun d => bindN (Nat.mod r 8) fun i =>
    bindN ti fun ti => q.accept Y Z d (tagTab.get ti) i

noncomputable def Stage.rectangle (q : Stage) (Y Z : Cells) (rows ts : List Nat) :=
  rows.all fun r => ts.all fun ti => q.checkAt Y Z r ti

variable {q : Stage} {Y Z : Cells} {r s l m : List Nat}

theorem horizontal (h : q.rectangle Y Z r l) (g : q.rectangle Y Z r m) :
    q.rectangle Y Z r (l++m) := by
  unfold Stage.rectangle at *
  simp only [List.all_eq_true,List.mem_append] at *
  intro i hi j hj
  exact hj.elim (h i hi j) (g i hi j)

theorem vertical (h : q.rectangle Y Z r l) (g : q.rectangle Y Z s l) :
    q.rectangle Y Z (r++s) l := by
  unfold Stage.rectangle
  rw [List.all_append,Bool.and_eq_true]
  exact ⟨h,g⟩

theorem from_rectangle (h : q.rectangle Y Z (List.range 16) (List.range 121)) :
    q.checked Y Z := by
  intro d t ht i hi
  let r := if d then 8+i else i
  have he : Nat.ble 8 r = d := by
    unfold r
    cases d
    · apply Bool.eq_false_iff.mpr
      intro ht
      exact Nat.not_le_of_lt hi (Nat.le_of_ble_eq_true ht)
    apply Nat.ble_eq_true_of_le
    exact Nat.le_add_right _ _
  have hi' : Nat.mod r 8 = i := by change r % 8 = i; unfold r; split <;> omega
  have hr : r < 16 := by unfold r; split <;> omega
  have hk := validTag_idx (mem_tags_iff.mp ht)
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h r (List.mem_range.mpr hr))
    (tagToIdx t) (List.mem_range.mpr hk.1)
  unfold Stage.checkAt at hh
  rwa [force_eq,bindN_eq,bindN_eq,he,hi',tagTab_get _ hk.1,hk.2] at hh

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 19500
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateRatesBook
open AggregateFlow (force force_eq)

/-- Intermediate functions may be stored approximately. Only comparisons
on the decoded integers are trusted. The shift of 32 is common to all rows. -/
noncomputable def quoteWord (bits z : Nat) :=
  Nat.shiftLeft (Nat.land z (Nat.sub (Nat.shiftLeft 1 bits) 1))
    (Nat.add 32 (Nat.land (Nat.shiftRight z bits) 255))

noncomputable def piece (bits x : Nat) : Vector :=
  let width := Nat.add bits 8
  let val := fun k => quoteWord bits (Nat.shiftRight x (Nat.mul k width))
  caps (val 0) (val 1) (val 2) (val 3) (val 4)

noncomputable def viewRow (bits line ti : Nat) :=
  bindN (lane 7 line ti) fun fi =>
    bindN (Nat.shiftRight line (Nat.add 847 (Nat.mul (Nat.mul 5 (Nat.add bits 8)) fi))) fun x =>
      piece bits x

noncomputable def decodeRows (bits : Nat) (r : Tab Nat) : Cells :=
  fun d t i => bindN (Nat.add (if d then 8 else 0) i) fun a =>
    bindN (tagToIdx t) fun ti => viewRow bits (r.get a) ti

noncomputable def reuse (Y : Cells) : Cells := fun d t n =>
  bindN (tagToIdx t) fun i => bindN n fun n =>
    force d fun d => Y d (tagTab.get i) n

theorem State.reuse {D : Field} {Y : Cells} (h : State D Y) : State D (reuse Y) := by
  apply h.raise
  intro d t ht i _ k
  have hh := validTag_idx (mem_tags_iff.mp ht)
  apply Nat.le_of_eq
  unfold AggregateGuard.reuse
  rw [bindN_eq,bindN_eq,force_eq,tagTab_get _ hh.1,hh.2]

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000

noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateOffers AggregateRatesBook
open AggregateDual (sum_left sum_add)

theorem plus_at (a b : Price) (k : Slot) : a.plus b k = a k+b k := rfl
theorem sum_at {α : Type} (xs : List α) (f : α → Price) (k : Slot) :
    Price.sum xs f k = collect xs (fun x => f x k) := rfl

/-- Both ordinary and tilted coefficients pass through the transition.
The two choices (1,1,1,1) and (a,c,0,0) give addition and weighting. -/
structure Blend where
  a : Rat
  c : Rat
  e : Rat
  g : Rat

namespace Blend
variable (l : Blend)
noncomputable def pair (p q : Price) : Price :=
  (weighted l.a l.c p).plus (weighted l.e l.g q)

noncomputable def fuse (D E : Field) : Field := fun d t n => l.pair (D d t n) (E d t n)

theorem blank : l.pair Price.blank Price.blank = Price.blank := by
  funext k
  cases k <;> simp only [pair,weighted,Price.blank,plus_at,Rat.mul_zero,Rat.add_zero]

theorem add (p q r s : Price) :
    l.pair (p.plus q) (r.plus s) = (l.pair p r).plus (l.pair q s) := by
  funext k
  cases k <;> simp only [pair,weighted,plus_at,Rat.mul_add] <;> ac_rfl

theorem sum {α : Type} (xs : List α) (f g : α → Price) :
    l.pair (Price.sum xs f) (Price.sum xs g) = Price.sum xs (fun i => l.pair (f i) (g i)) := by
  funext k
  cases k <;> simp only [pair,weighted,plus_at,sum_at,sum_left,sum_add]

theorem through (w t a c : Rat) (p q : Price) (k : Nat) :
    pull w t a c (l.pair p q) k = l.pair (pull w t a c p k) (pull w t a c q k) := by
  funext i
  match k with
  | 0 | 1 | 2 | _+3 =>
    cases i <;> simp only [pull0,pull1,pull2,pull3,prices,pair,weighted,plus_at,Rat.mul_zero,Rat.add_zero] <;> grind

theorem row (b : Band) (w : Kind) (j : Nat) (F : Tariff) (D E : Field) (r : Profile)
    (t : Tag) (x : Rat) :
    priceRow b w j F (l.fuse D E) r t x =
      l.pair (priceRow b w j F D r t x) (priceRow b w j F E r t x) := by
  unfold priceRow
  split
  · rw [sum]
    unfold quote action fuse
    simp only [through]
  exact l.blank.symm

theorem ordinary (b : Band) (w : Kind) (j : Nat) (F : Tariff) (D E : Field)
    (x : Rat) (d : Bool) (t : Tag) (n : Nat) :
    AggregateOffers.ordinary b w j F (l.fuse D E) x d t n =
      l.pair (AggregateOffers.ordinary b w j F D x d t n)
        (AggregateOffers.ordinary b w j F E x d t n) := by
  unfold AggregateOffers.ordinary
  rw [sum]
  congr 1
  funext r
  split
  · split
    · exact row ..
    exact l.blank.symm
  exact l.blank.symm

theorem restart (v : Rat) (D E : Field) (n : Nat) :
    AggregateOffers.restart v (l.fuse D E) n =
      l.a * AggregateOffers.restart v D n + l.e * AggregateOffers.restart v E n := by
  simp only [AggregateOffers.restart,Price.restart,fuse,pair,plus_at,weighted]
  grind

theorem highSum (b : Band) (w : Kind) (P : Rat → Rat) (D E : Field) (i : Nat) (x : Rat) :
    AggregateOffers.highSum b w P (l.fuse D E) i x =
      l.a * AggregateOffers.highSum b w P D i x + l.e * AggregateOffers.highSum b w P E i x := by
  have mul (v p q : Rat) : v * (l.a*p+l.e*q) = l.a*(v*p)+l.e*(v*q) := by grind
  simp only [AggregateOffers.highSum,restart,mul,sum_add,sum_left]

theorem high (b : Band) (w : Kind) (P : Rat → Rat) (D E : Field) (x : Rat)
    (d : Bool) (t : Tag) (i : Nat) :
    AggregateOffers.high b w P (l.fuse D E) x d t i =
      l.pair (AggregateOffers.high b w P D x d t i) (AggregateOffers.high b w P E x d t i) := by
  unfold AggregateOffers.high
  split
  · exact l.blank.symm
  funext k
  cases k <;> simp only [highSum,pair,weighted,prices,plus_at,Rat.mul_zero,Rat.add_zero]

theorem pass (b : Band) (w : Kind) (j : Nat) (f : Book) (P : Rat → Rat) (D E : Field) (x : Rat) :
    transform b w j f P (l.fuse D E) x =
      l.fuse (transform b w j f P D x) (transform b w j f P E x) := by
  funext d t i
  unfold transform AggregateRing.plus
  rw [high,ordinary,← add]
  rfl

end Blend

end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateOffers AggregateRatesBook
open AggregateDual (common)
open AggregateCurve (along)
open AggregateGate (Matrix)

theorem plus_one (D E : Field) : Blend.fuse ⟨1,1,1,1⟩ D E = AggregateRing.plus D E := by
  funext d t i k
  cases k <;> simp only [Blend.fuse,Blend.pair,weighted,plus_at,AggregateRing.plus,Rat.one_mul]

theorem weight_zero (a c : Rat) (D : Field) :
    Blend.fuse ⟨a,c,0,0⟩ D D = weightField a c D := by
  funext d t i k
  cases k <;> simp only [Blend.fuse,Blend.pair,weighted,plus_at,weightField,Rat.zero_mul,Rat.add_zero]

/-- A band only provides the table of primitive fees. All quadrature
points for that band use this same function. -/
noncomputable def input (b : Band) (F : Nat → Book) : Inputs :=
  ⟨AggregateTerminal.price b,fun j => rates (F j) (basis (kind 32 j)).late b,
    fun j => along (F j).prior b⟩

structure Task where
  b : Band
  F : Nat → Book
  v : Point
  M : Kind → Matrix
  plan : Plan

namespace Task
variable (q : Task)

noncomputable def day (w : Kind) (j : Nat) : Stage :=
  ⟨q.plan,q.b,w,q.M w,q.v.tick,j,q.F j⟩

noncomputable def later (j : Nat) := q.day (kind 32 j) j

noncomputable def op (w : Kind) (j : Nat) (D : Field) := (q.day w j).next D

theorem op_plus (w : Kind) (j : Nat) (D E : Field) :
    q.op w j (AggregateRing.plus D E) = AggregateRing.plus (q.op w j D) (q.op w j E) := by
  rw [← plus_one,← plus_one (q.op w j D)]
  exact Blend.pass .. 

theorem op_weight (w : Kind) (j : Nat) (a c : Rat) (D : Field) :
    q.op w j (weightField a c D) = weightField a c (q.op w j D) := by
  rw [← weight_zero,← weight_zero a c (q.op w j D)]
  exact Blend.pass ..

noncomputable def sweep (js : List Nat) (D : Field) :=
  js.foldr (fun j => q.op (kind 32 j) j) D

theorem sweep_plus (js : List Nat) (D E : Field) :
    q.sweep js (AggregateRing.plus D E) = AggregateRing.plus (q.sweep js D) (q.sweep js E) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [sweep,List.foldr_cons] at ih ⊢
    rw [ih,op_plus]

theorem sweep_weight (js : List Nat) (a c : Rat) (D : Field) :
    q.sweep js (weightField a c D) = weightField a c (q.sweep js D) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [sweep,List.foldr_cons] at ih ⊢
    rw [ih,op_weight]

noncomputable def first : Field :=
  AggregateRing.plus (q.op .shortStart 0 (priceAt q.b q.v .u16))
    (q.op .middle 0 (AggregateRing.plus (priceAt q.b q.v .u32) (priceAt q.b q.v .u64)))

noncomputable def due (b : Band) (v : Point) (p : Approx) :=
  charge v b p .u16 + (charge v b p .u32 + charge v b p .u64)

theorem identify (E : Band → Inputs) (he : E q.b = input q.b q.F) :
    (q.sweep common q.first false [0,0,0,0] 0).start = due q.b q.v (model E) := by
  unfold first priceAt
  rw [op_plus,op_weight,op_weight,op_weight,
    sweep_plus,sweep_plus,sweep_weight,sweep_weight,sweep_weight]
  unfold due charge model
  rw [he]
  have h (a b c : Price) :
      (a.plus (b.plus c)).start = a.start + (b.start + c.start) := by
    simp only [plus_at,Price.start]
    ac_rfl
  unfold AggregateRing.plus
  rw [h]
  rfl

end Task
end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateOffers AggregateRatesBook AggregateCoins
open AggregateCurve (along)
open AggregateFlow (days invoiceQ)

/-- Only the two starting coordinates are requested at the last date. -/
noncomputable def Stage.bill (q : Stage) (Y : Cells) (u : Nat) :=
  let p := inner q.plan q.b q.z q.j q.f Y q.w false [0,0,0,0] 0
  let r := q.move Y false [0,0,0,0] 0
  Nat.blt p limit && Nat.ble (Nat.add (r .fresh) (r .clean)) u

theorem State.bill {D : Field} {Y : Cells} (h : State D Y) (q : Stage)
    (hb : ceiling q.b ≤ 79) (hm : AggregateGate.check q.M q.w (ceiling q.b))
    {u : Nat} (hu : q.bill Y u) :
    Pays (q.next D false [0,0,0,0] 0).start u := by
  simp only [Stage.bill,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hu
  have ht : [0,0,0,0] ∈ tags := by decide +kernel
  have hp := (inner_ok q.plan (b:=q.b) (w:=q.w) (z:=q.z) (j:=q.j) (f:=q.f)
              h.low ht false 0).pay hu.1
  have hc := h.high (P:=along q.f.prior q.b) (along_ok q.f.prior q.b q.z)
              hb hm false [0,0,0,0] 0
  have hk : Agree ((q.next D false [0,0,0,0] 0).scale (AggregateOverflow.scale 0:Rat))
      (q.move Y false [0,0,0,0] 0) := by
    unfold Stage.next transform AggregateRing.plus
    rw [AggregateOffers.scale_plus]
    exact Agree.add hc hp
  have he (p : Price) : p.scale (AggregateOverflow.scale 0:Rat) = p := by
    funext k
    change (1:Rat) * p k = p k
    exact Rat.one_mul _
  rw [he] at hk
  exact ((hk .fresh).add (hk .clean)).raise hu.2

namespace Task
variable {q : Task} {A B Y Z : Cells} {u : Nat}

noncomputable def field (q : Task) (n : Nat) := q.sweep (days n) q.first

noncomputable def short (q : Task) := q.day .shortStart 0
noncomputable def medium (q : Task) := q.day .middle 0
noncomputable def left (q : Task) := reuse (initial q.b q.v .u16)
noncomputable def right (q : Task) := reuse (together (initial q.b q.v .u32) (initial q.b q.v .u64))

structure Valid (q : Task) : Prop where
  size : ceiling q.b ≤ 79
  matrix : ∀ w, AggregateGate.check (q.M w) w (ceiling q.b)

noncomputable def Ready (q : Task) (n : Nat) (Y : Cells) := State (q.field n) Y

theorem Valid.begin (h : q.Valid) (ha : q.short.checked q.left A)
    (hb : q.medium.checked q.right B) : q.Ready 0 (together A B) :=
  ((initial_ok q.b q.v .u16).reuse.advance h.size (h.matrix _) ha).add
    (((initial_ok q.b q.v .u32).add (initial_ok q.b q.v .u64)).reuse.advance
      h.size (h.matrix _) hb)

theorem Valid.advance (h : q.Valid) (n : Nat) (hy : q.Ready n Y)
    (hz : (q.later ((n+1)*3)).checked Y Z) : q.Ready (n+1) Z :=
  State.advance hy h.size (h.matrix _) hz

noncomputable def last (q : Task) : Stage := { q.later 36 with plan := ⟨0,0,0,7,7,0,0⟩ }

noncomputable def value (q : Task) := (q.sweep AggregateDual.common q.first false [0,0,0,0] 0).start

theorem Valid.close (h : q.Valid) (hy : q.Ready 11 Y) (hu : q.last.bill Y u) :
    Pays q.value u :=
  State.bill hy q.last h.size (h.matrix _) hu

end Task
end AggregateGuard
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 18000

noncomputable section
namespace AggregateGuard
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateOffers AggregateRatesBook AggregateCoins
open AggregateRing.Strong (scheme checkedAll disjoint)
open AggregateDual (sum_add eq_sum tailBill)

/-- The single joint invoice is indexed only by the common nodes of the
plain and tilted measures. -/
noncomputable def bill (p : Approx) :=
  collect scheme fun d => collect (points d) (fun v => Task.due d.band v p)

theorem bill_eq (p : Approx) : AggregateRing.payment scheme .strong p = bill p + tailBill .strong := by
  unfold AggregateRing.payment bill
  dsimp only
  rw [Rat.add_assoc (collect scheme _) (collect scheme _) (collect scheme _),← sum_add,← sum_add]
  congr 1
  apply eq_sum
  intro d hd
  rw [rewrite_part hd,rewrite_part hd,rewrite_part hd,← sum_add,← sum_add]
  rfl

noncomputable def budget (u : Nat) := amount Q192 u + tailBill .strong ≤ Tier.strong.alloc

theorem sufficient {c : RootFee} {E : Band → Inputs} {u : Nat}
    (he : ∀ d ∈ scheme, AggregateOffers.Valid d.band c (E d.band))
    (hu : Pays (bill (rated (model E))) u) (ht : budget u) :
    AggregateRing.estimate Word.verified c .strong ≤ Tier.strong.alloc := by
  apply AggregateOffers.sufficient checkedAll disjoint he
  rw [bill_eq]
  exact Rat.le_trans (rat_add_le_add_ws hu.le Rat.le_refl) ht

theorem Task.receipt {q : Task} {Y : Cells} {u : Nat} (h : q.Valid)
    (hy : q.Ready 11 Y) (hu : q.last.bill Y u)
    (E : Band → Inputs) (he : E q.b = input q.b q.F) :
    Pays (Task.due q.b q.v (rated (model E)))
      (AggregateCoins.ceil (Nat.mul (bandNumerator q.b) u) 1000) := by
  have move (a : Owner) :
      charge q.v q.b (rated (model E)) a = multiplier q.b * charge q.v q.b (model E) a := by
    simp only [charge,Price.start,weighted,rated,Price.scale]
    grind
  have hd : Task.due q.b q.v (rated (model E)) =
      multiplier q.b * Task.due q.b q.v (model E) := by
    simp only [Task.due,move,Rat.mul_add]
  rw [hd,← q.identify E he]
  exact (h.close hy hu).weight (by decide : 0 < 1000) (bandNumerator q.b)
end AggregateGuard
end

end ShrincsGolfCandidate.M_0ac9c06207527726
