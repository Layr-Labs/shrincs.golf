import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusText.Tables

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_7bbd2524688565f9
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateBasis
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4

theorem fall_split (q n k : Nat) :
    falling q n * falling (q-n) k = falling q (n+k) := by
  induction k with
  | zero => rw [falling,Nat.mul_one,Nat.add_zero]
  | succ k ih =>
    rw [falling,Nat.mul_left_comm,ih,Nat.sub_sub,Nat.add_succ,falling]

theorem fall_fact (n k : Nat) :
    falling (n+k) n * natFact k = natFact (n+k) := by
  induction n with
  | zero => rw [falling,Nat.one_mul,Nat.zero_add]
  | succ n ih =>
    rw [Nat.succ_add,falling_succ,Nat.mul_assoc,ih,natFact]

theorem fact_product (n k : Nat) :
    combinations (n+k) n * (natFact n * natFact k) = natFact (n+k) := by
  rw [combinations_eq,← Nat.mul_assoc,coefficients,fall_fact]

theorem select_twice (q n k : Nat) :
    combinations q n * combinations (q-n) k = combinations q (n+k) * combinations (n+k) n := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (natFact_pos n) (natFact_pos k))
  rw [Nat.mul_assoc (combinations q (n+k)),fact_product]
  simp only [combinations_eq]
  rw [show ∀ a b c d : Nat, a*b*(c*d) = (a*c)*(b*d) by intros; ac_rfl,
    coefficients,coefficients,coefficients,fall_split]

theorem exchange (q n k i : Nat) (hi : i ≤ n+k) :
    combinations q n * combinations (q-n) k * combinations (n+k) i =
      combinations q i * combinations (q-i) (n+k-i) * combinations (n+k) n := by
  rw [select_twice,select_twice q i,Nat.add_sub_of_le hi]
  ac_rfl

noncomputable def avail (q i : Nat) (t : Tag) := q-i-firstTwo t

/-- The part of the release rule that depends on exposure but not on
the choice of a labelled subset. The underlying subset count cancels. -/
noncomputable def exposure (d s : Nat) (late : Bool) (t : Tag) : Pair :=
  let m := min d (costly t 2)
  if s = 0 then ⟨1,0,1⟩
  else if d < s then ⟨0,0,1⟩
  else if late then ⟨1,0,1⟩
  else if t.length < 4 then ⟨0,2^s,1⟩
  else ⟨(d-m)*(d+m)^(s-1),2*m*(d+m)^(s-1),d^s⟩

/-- The calendar profile without any dependence on the size of the sample. -/
noncomputable def fixed (b : Basis) (r : Profile) : Pair :=
  let s := r.n + r.k
  let u := combinations s r.n
  let d := if b.late then 4096 else 4080
  ⟨u*r.base,u*r.extra,combinations s r.i * (b.unit * b.size^s * d^r.k)⟩

noncomputable def ways (q i nk : Nat) (t : Tag) := combinations (avail q i t) (nk-i)

theorem real_pair (x y z : Nat) (a : Bool) :
    (Pair.mk x y z).real a = amount z (if a then y else x) := rfl

theorem cancel_outer (a d v x : Nat) (ha : 0 < a) (hv : 0 < v) :
    (a:Rat) * amount (a*v) (d*x) = (d:Rat) * amount v x := by
  rw [← amt_mul _ _ ha hv, ← Rat.mul_assoc, Rat.mul_comm (a:Rat)]
  have h : amount a d * (a:Rat) = (d:Rat) :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr ha))
  rw [h]

theorem release_exact (q i nk : Nat) (late : Bool) (t : Tag) (a : Bool) :
    (combinations (q-i) (nk-i) : Rat) * (release q i nk late t).real a =
      (ways q i nk t : Rat) * (exposure (avail q i t) (nk-i) late t).real a := by
  let d := avail q i t
  let s := nk-i
  have mul (x y v : Nat) (hv : 0 < v) :
      (combinations (q-i) s : Rat) *
          (Pair.mk (combinations d s*x) (combinations d s*y) (combinations (q-i) s*v)).real a =
        (combinations d s : Rat) * (Pair.mk x y v).real a := by
    by_cases hd : d < s
    · rw [combinations_zero hd]
      cases a <;> simp only [real_pair, if_true, Bool.false_eq_true, if_false,
        Nat.zero_mul,amt_zero,Rat.mul_zero,Rat.zero_mul, show ((0:Nat):Rat) = 0 by rfl]
    have hz : 0 < combinations (q-i) s := combinations_positive
      (Nat.le_trans (Nat.le_of_not_gt hd) (Nat.sub_le _ _))
    cases a <;> exact cancel_outer _ _ _ _ hz hv
  by_cases h : nk-i = 0
  · simp only [ways,release,exposure,avail,h,if_true,combinations,falling,natFact]
  by_cases hd : d < s
  · have ht : q-i-firstTwo t < nk-i := hd
    simp only [ways,avail,release,exposure,h,if_false,ht,if_true]
    cases a <;> simp only [real_pair, if_true,Bool.false_eq_true,if_false,amt_zero,Rat.mul_zero]
  have he : ¬ (q-i-firstTwo t < nk-i) := hd
  simp only [ways,avail,release,exposure,h,if_false,he]
  split
  · simpa only [d,s,avail,Nat.mul_one,Nat.mul_zero] using mul 1 0 1 (by decide)
  split
  · simpa only [d,s,avail,Nat.mul_one,Nat.mul_zero] using mul 0 (2^s) 1 (by decide)
  simpa only [d,s,avail,Nat.mul_assoc] using mul ((d-min d (costly t 2))*(d+min d (costly t 2))^(s-1))
    (2*min d (costly t 2)*(d+min d (costly t 2))^(s-1)) (d^s) (Nat.pow_pos (by unfold s at hd; omega))

theorem put_cast (a v x : Nat) :
    (a:Rat) * amount v x = amount v (a*x) := by
  rw [amount,amount,Rat.natCast_mul,Rat.div_def,Rat.div_def,Rat.mul_assoc]

theorem exchange_amount {q n k i v : Nat} (hi : i ≤ n+k) (hv : 0 < v) (x : Nat) :
    (combinations q n:Rat) * amount v (combinations (q-n) k*x) =
    (combinations q i:Rat) * ((combinations (q-i) (n+k-i):Rat) *
      amount (combinations (n+k) i*v) (combinations (n+k) n*x)) := by
  have num : combinations q i * (combinations (q-i) (n+k-i) * (combinations (n+k) n*x)) =
      combinations (n+k) i * (combinations q n * (combinations (q-n) k*x)) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← exchange q n k i hi]
    ac_rfl
  rw [put_cast,put_cast (combinations (q-i) (n+k-i)),put_cast,num,← amt_mul _ _
    (combinations_positive hi) hv,amt_self (combinations_positive hi),Rat.one_mul]

theorem coeff_exact {b : Basis} (hb : b.Good) (q : Nat) (r : Profile)
    (hi : r.i ≤ r.n+r.k) (a : Bool) :
    (combinations q r.n:Rat) * (b.coeff q r).real a =
    (combinations q r.i:Rat) * ((combinations (q-r.i) (r.n+r.k-r.i):Rat) *
      (fixed b r).real a) := by
  have hv := Basis.coeff_pos hb q r
  cases a <;> exact exchange_amount hi hv _

theorem transform {a b y p p' u u' z : Rat} (hp : y*p = z*p')
    (hu : a*u = b*(y*u')) : a * (p*u) = b * (z*(p'*u')) := by
  grind

/-- Exact change of basis for the two release columns. The only size
parameters left after rescaling are a subset count and an exposure fraction. -/
theorem dot_exact {b : Basis} (hb : b.Good) (q : Nat) (t : Tag) (r : Profile)
    (hi : r.i ≤ r.n+r.k) :
    (combinations q r.n:Rat) * dot (release q r.i (r.n+r.k) b.late t) (b.coeff q r) =
    (combinations q r.i:Rat) * ((ways q r.i (r.n+r.k) t:Rat) *
      dot (exposure (avail q r.i t) (r.n+r.k-r.i) b.late t) (fixed b r)) := by
  unfold dot
  simp only [Rat.mul_add]
  rw [transform (release_exact q r.i (r.n+r.k) b.late t false) (coeff_exact hb q r hi false),
    transform (release_exact q r.i (r.n+r.k) b.late t true) (coeff_exact hb q r hi true)]
end AggregateBasis
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateMoment
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound1
open AggregateDual

/-- Nonnegative powers of one parameter, with no bound on the degree
and without constructing an expanded polynomial. -/
inductive Positive : (Rat → Rat) → Prop
  | const (c : Rat) (hc : 0 ≤ c) : Positive (fun _ => c)
  | parameter : Positive (fun z => z)
  | add {f g} : Positive f → Positive g → Positive (fun z => f z + g z)
  | mul {f g} : Positive f → Positive g → Positive (fun z => f z * g z)

theorem Positive.nn {f : Rat → Rat} (hf : Positive f) {x : Rat} (hx : 0 ≤ x) : 0 ≤ f x := by
  induction hf with
  | const c hc => exact hc
  | parameter => exact hx
  | add _ _ a b => exact Rat.add_nonneg a b
  | mul _ _ a b => exact Rat.mul_nonneg a b

theorem Positive.pow {f : Rat → Rat} (hf : Positive f) (n : Nat) :
    Positive (fun z => f z ^ n) := by
  induction n with
  | zero => simpa only [Rat.pow_zero] using Positive.const 1 (by decide)
  | succ n ih => simpa only [Rat.pow_succ] using ih.mul hf

theorem Positive.sum {A : Type} {xs : List A} {f : A → Rat → Rat}
    (h : ∀ a ∈ xs, Positive (f a)) : Positive (fun z => collect xs fun a => f a z) := by
  induction xs with
  | nil => exact .const 0 Rat.le_refl
  | cons a xs ih =>
    exact (h a (List.mem_cons_self ..)).add (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

structure Atom where
  node : Rat
  weight : Rat

abbrev Measure := List Atom

noncomputable def integrate (μ : Measure) (f : Rat → Rat) := collect μ fun a => a.weight * f a.node
noncomputable def moment (μ : Measure) (n : Nat) := integrate μ fun x => x^n
noncomputable def valid (μ : Measure) : Prop :=
  ∀ a ∈ μ, 0 ≤ a.weight ∧ 0 ≤ a.node ∧ a.node ≤ 1
noncomputable def Dominates (μ ν : Measure) : Prop := ∀ n, moment μ n ≤ moment ν n

theorem falling_power {x : Rat} (hx : 0 ≤ x) (hu : x ≤ 1) {k n : Nat} (hk : k ≤ n) :
    x^n ≤ x^k := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hk] <;> exact Rat.le_refl
  | succ n ih =>
    by_cases h : k = n+1
    · rw [h] <;> exact Rat.le_refl
    have v := Rat.mul_le_mul_of_nonneg_left hu (rat_pow_nonneg hx n)
    rw [Rat.mul_one] at v
    rw [Rat.pow_succ]
    exact Rat.le_trans v (ih (by omega))

theorem at_endpoint {ν : Measure} (h : valid ν) (a : Rat) (n : Nat) :
    a ≤ moment (⟨1,a⟩ :: ν) n := by
  have u : (1:Rat)^n = 1 := by
    induction n with
    | zero => exact Rat.pow_zero _
    | succ n ih => rw [Rat.pow_succ,ih,Rat.one_mul]
  have g : 0 ≤ moment ν n :=
    nn_sum fun b hb => Rat.mul_nonneg (h b hb).1 (rat_pow_nonneg (h b hb).2.1 _)
  change a*(1:Rat)^n + moment ν n ≥ a
  rw [u,Rat.mul_one]
  grind

/-- A single finite list of moment inequalities plus one end atom
controls all positive polynomial observables simultaneously. -/
theorem finite {μ ν : Measure} (hm : valid μ) (hn : valid ν) {a : Rat} (k : Nat)
    (lo : ∀ n, n < k → moment μ n ≤ moment (⟨1,a⟩ :: ν) n)
    (hi : moment μ k ≤ a) : Dominates μ (⟨1,a⟩ :: ν) := by
  intro n
  by_cases h : n < k
  · exact lo n h
  refine Rat.le_trans ?_ (Rat.le_trans hi (at_endpoint hn a n))
  exact mono_sum fun b hb => Rat.mul_le_mul_of_nonneg_left
    (falling_power (hm b hb).2.1 (hm b hb).2.2 (by omega)) (hm b hb).1

theorem int_add (μ : Measure) (f g : Rat → Rat) :
    integrate μ (fun x => f x + g x) = integrate μ f + integrate μ g := by
  simp only [integrate,Rat.mul_add,sum_add]

theorem int_scale (μ : Measure) (f : Rat → Rat) (k : Rat) :
    integrate μ (fun x => f x * k) = integrate μ f * k := by
  simp only [integrate, ← Rat.mul_assoc,sum_right]

theorem Dominates.test {μ ν : Measure} (h : Dominates μ ν) {f : Rat → Rat} (hf : Positive f) :
    integrate μ f ≤ integrate ν f := by
  have stronger {p : Rat → Rat} (hp : Positive p) : ∀ g : Rat → Rat,
      (∀ n : Nat, integrate μ (fun z => g z * z^n) ≤ integrate ν (fun z => g z * z^n)) →
      ∀ n : Nat, integrate μ (fun z => g z * p z * z^n) ≤ integrate ν (fun z => g z * p z * z^n) := by
    induction hp with
    | const c hc =>
      intro g hg n
      have swap (x : Rat) : g x * c * x^n = g x * x^n * c := by grind
      simp only [swap,int_scale]
      exact Rat.mul_le_mul_of_nonneg_right (hg n) hc
    | parameter =>
      intro g hg n
      have shift (x : Rat) : g x * x * x^n = g x * x^(n+1) := by rw [Rat.pow_succ]; grind
      simp only [shift]
      exact hg _
    | add ha hb a b =>
      intro g hg n
      simp only [Rat.mul_add,Rat.add_mul,int_add]
      exact rat_add_le_add_ws (a g hg n) (b g hg n)
    | mul ha hb a b =>
      intro g hg n
      simpa only [Rat.mul_assoc] using b _ (a g hg) n
  have start : ∀ n : Nat, integrate μ (fun z => 1 * z^n) ≤ integrate ν (fun z => 1 * z^n) :=
    fun n => by simp only [Rat.one_mul]; exact h n
  simpa only [Rat.one_mul,Rat.pow_zero,Rat.mul_one] using stronger hf (fun _ => 1) start 0
end AggregateMoment
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateMoment
open A156.C4 A156.RowsClosed.Calendar8 AggregateDual AggregateBasis

structure Tick where
  x : Nat
  w : Nat

noncomputable def points (b : Nat) (xs : List Tick) : Measure :=
  xs.map fun t => ⟨amount b t.x,t.w⟩

noncomputable def rawMoment (xs : List Tick) (n : Nat) : Nat :=
  xs.foldr (fun t s => Nat.add (Nat.mul t.w (Nat.pow t.x n)) s) 0

noncomputable def within (b : Nat) (xs : List Tick) : Bool := xs.all (fun t => Nat.ble t.x b)

theorem in_unit {b : Nat} (hb : 0 < b) {xs : List Tick}
    (h : within b xs) : valid (points b xs) := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  have h1 := List.all_eq_true.mp h _ ht
  exact ⟨Rat.natCast_nonneg,amt_nn _ hb,(rat_div_le_one_iff (Rat.natCast_pos.mpr hb)).mpr
    (Rat.natCast_le_natCast.mpr (Nat.le_of_ble_eq_true h1))⟩

theorem pow_amount {b : Nat} (hb : 0 < b) (x n : Nat) :
    amount b x ^ n = amount (b^n) (x^n) := by
  induction n with
  | zero => rw [Rat.pow_zero,Nat.pow_zero,Nat.pow_zero,amt_self (by decide)]
  | succ n ih =>
    rw [Rat.pow_succ,ih,amt_mul _ _ (Nat.pow_pos hb) hb,Nat.pow_succ,Nat.pow_succ]

theorem raw_eq {b : Nat} (hb : 0 < b) (xs : List Tick) (n : Nat) :
    moment (points b xs) n = amount (b^n) (rawMoment xs n) := by
  induction xs with
  | nil => exact (amt_zero _).symm
  | cons t xs ih =>
    change (t.w:Rat) * amount b t.x ^ n + moment (points b xs) n =
      amount (b^n) (t.w*t.x^n+rawMoment xs n)
    rw [ih,pow_amount hb,put_cast,amt_add]

theorem amount_mono {a b d : Nat} (hd : 0 < d) (h : a ≤ b) : amount d a ≤ amount d b := by
  unfold amount
  rw [Rat.div_def,Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
    (rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr hd))

structure Rule where
  endpoint : Nat
  internal : List Tick

noncomputable def Rule.all (r : Rule) (b : Nat) := Tick.mk b r.endpoint :: r.internal

noncomputable def fits (b k : Nat) (xs : List Tick) (r : Rule) : Bool :=
  within b xs && within b r.internal &&
  (List.range k).all (fun i => Nat.ble (rawMoment xs i) (rawMoment (r.all b) i)) &&
  Nat.ble (rawMoment xs k) (Nat.mul r.endpoint (Nat.pow b k))

theorem endpoints {b : Nat} (hb : 0 < b) (r : Rule) :
    points b (r.all b) = ⟨1,r.endpoint⟩ :: points b r.internal := by
  simp only [points,Rule.all,List.map_cons,amt_self hb]

theorem checked {b : Nat} (hb : 0 < b) {k : Nat} {xs : List Tick} {r : Rule}
    (h : fits b k xs r) : Dominates (points b xs) (points b (r.all b)) := by
  simp only [fits, Bool.and_eq_true] at h
  rw [endpoints hb]
  apply finite (in_unit hb h.1.1.1) (in_unit hb h.1.1.2) k
  · intro n hn
    rw [← endpoints hb,raw_eq hb,raw_eq hb]
    exact amount_mono (Nat.pow_pos hb) (Nat.le_of_ble_eq_true
      (List.all_eq_true.mp h.1.2 n (List.mem_range.mpr hn)))
  · rw [raw_eq hb]
    have g := amount_mono (Nat.pow_pos hb (n:=k)) (Nat.le_of_ble_eq_true h.2)
    change amount (b^k) (rawMoment xs k) ≤ amount (b^k) (r.endpoint * b^k) at g
    rw [← put_cast, amt_self (Nat.pow_pos hb), Rat.mul_one] at g
    exact g
end AggregateMoment
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateMoment
open A156.C4 A156.RowsClosed.Calendar8 AggregateDual AggregateBasis AggregateKernel

noncomputable def divisor (t : Tier) := t.massFloor ^ 79 * natFact 79

noncomputable def spanWeight (t : Tier) (u : Owner) (q : Nat) :=
  let shift := t.massFloor ^ (79-q) * falling 79 (79-q)
  2 ^ (5-q) * ((N_pad * u.slot) ^ q * shift)

noncomputable def outside (t : Tier) (u : Owner) :=
  share u * damp u * amount (divisor t) 1

theorem floor_pos (t : Tier) : 0 < t.massFloor := by cases t <;> decide
theorem divisor_pos (t : Tier) : 0 < divisor t :=
  Nat.mul_pos (Nat.pow_pos (floor_pos t)) (natFact_pos 79)

theorem outside_nn (t : Tier) (u : Owner) : 0 ≤ outside t u :=
  Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (outer_nn u))
    (by cases u <;> decide +kernel : 0 ≤ damp u)) (amt_nn _ (divisor_pos t))

theorem fixed_span (t : Tier) (u : Owner) {q : Nat} (hq : q < 80) :
    intensity t u ^ q / (natFact q : Rat) =
      amount (divisor t) ((N_pad*u.slot)^q * (t.massFloor^(79-q) * falling 79 (79-q))) := by
  have h := floor_pos t
  have hi : intensity t u = amount t.massFloor (N_pad*u.slot) := put_cast .. 
  have h1 (z : Rat) : z / (natFact q:Rat) = z * amount (natFact q) 1 := by
    simp only [amount,Rat.div_def,show ((1:Nat):Rat) = 1 by rfl,Rat.one_mul]
  have hz : (79-q)+q = 79 := by omega
  have hs : falling 79 (79-q) * natFact q = natFact 79 := by
    have g := fall_fact (79-q) q
    rwa [hz] at g
  have eq : t.massFloor^q * natFact q * (t.massFloor^(79-q) * falling 79 (79-q)) = divisor t := by
    rw [show ∀ a b c d : Nat, a*b*(c*d) = c*a*(d*b) by intros; ac_rfl,← Nat.pow_add,hz,hs]
    rfl
  have hv := Nat.mul_pos (Nat.pow_pos h (n:=79-q)) (falling_pos (n:=79) (by omega : 79-q ≤ 79))
  rw [hi,pow_amount h,h1,amt_mul _ _ (Nat.pow_pos h) (natFact_pos q),Nat.mul_one,← eq,
    ← amt_mul _ _ (Nat.mul_pos (Nat.pow_pos h) (natFact_pos q)) hv,amt_self hv,Rat.mul_one]

theorem weighting (t : Tier) (u : Owner) {q : Nat} (h : q < 80) :
    mult t u q = outside t u * (spanWeight t u q:Rat) := by
  have id (a b : Nat) (d : Nat) :
      amount d 1 * ((a*b:Nat):Rat) = (a:Rat) * amount d b := by
    rw [Rat.mul_comm,put_cast,Nat.mul_one,put_cast]
  unfold mult kernel spanWeight outside
  rw [fixed_span t u h,Rat.mul_assoc (share u * damp u),id,Rat.natCast_pow]
  change _ = share u * damp u * ((2:Rat)^(5-q) * _)
  grind

structure Band where
  start : Nat
  len : Nat
  deriving Repr

noncomputable def Band.indices (b : Band) := List.range' b.start b.len
noncomputable def Band.shift (b : Band) := max 5 b.start
noncomputable def Band.scale (b : Band) := (b.start + b.len - 1 - b.shift)*100 + 1
noncomputable def Band.tick (b : Band) (q : Nat) := (max 5 q - b.shift)*100
noncomputable def Band.atPoint (b : Band) (q : Nat) := amount b.scale (b.tick q)
noncomputable def Band.sample (b : Band) (t : Tier) (u : Owner) :=
  b.indices.map fun q => Tick.mk (b.tick q) (spanWeight t u q)

noncomputable def Band.bill (b : Band) (t : Tier) (u : Owner) (f : Nat → Rat) :=
  collect b.indices fun q => mult t u q * f (max 5 q)

noncomputable def Band.compressed (b : Band) (t : Tier) (u : Owner) (r : Rule) (f : Rat → Rat) :=
  outside t u * integrate (points b.scale (r.all b.scale)) f

theorem Band.scale_pos (b : Band) : 0 < b.scale := Nat.zero_lt_succ _

theorem Band.limits {b : Band} {q : Nat} (h : q ∈ b.indices) :
    b.start ≤ q ∧ q < b.start+b.len := by
  obtain ⟨i,hi,hq⟩ := List.mem_range'.mp h
  rw [Nat.one_mul] at hq
  omega

theorem Band.compare {b : Band} {t : Tier} {u : Owner} {r : Rule} {k : Nat}
    (h : fits b.scale k (b.sample t u) r)
    (hl : b.start+b.len ≤ 80)
    {f : Nat → Rat} {p : Rat → Rat} (hp : Positive p)
    (he : ∀ q ∈ b.indices, f (max 5 q) ≤ p (b.atPoint q)) :
    b.bill t u f ≤ b.compressed t u r p := by
  refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left
    ((checked b.scale_pos h).test hp) (outside_nn t u))
  unfold Band.bill integrate points Band.sample
  rw [sum_map,sum_map,← sum_left]
  apply mono_sum
  intro q hq
  have hn := Band.limits hq
  have hv : q < 80 := by omega
  rw [← Rat.mul_assoc,← weighting t u hv]
  exact Rat.mul_le_mul_of_nonneg_left (he _ hq) (mult_nn t u q)
end AggregateMoment
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

/-! Projection of the entire weighted cost to a positive polynomial model.
All owners use the same evaluation points. The three sampling laws need
different masses at those points. Only their combined bill is compared. -/
noncomputable section
namespace AggregateMoment
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound1
open AggregateKernel AggregateShift AggregateDual

structure Scheme where
  band : Band
  rule : Owner → Rule

noncomputable def Scheme.validFor (d : Scheme) (t : Tier) : Prop :=
  d.band.start + d.band.len ≤ 80 ∧
  ∀ u, ∃ k, fits d.band.scale k (d.band.sample t u) (d.rule u)

abbrev Model := Band → Owner → Rat → Rat
abbrev CostLaw := Owner → Nat → Rat

noncomputable def Applies (s : List Scheme) (f : CostLaw) (p : Model) : Prop :=
  ∀ d ∈ s, ∀ u, Positive (p d.band u) ∧
    ∀ q ∈ d.band.indices, f u (max 5 q) ≤ p d.band u (d.band.atPoint q)

noncomputable def demand (s : List Scheme) (t : Tier) (p : Model) (u : Owner) :=
  collect s fun d => d.band.compressed t u (d.rule u) (p d.band u)

noncomputable def payment (s : List Scheme) (t : Tier) (p : Model) :=
  (demand s t p .u16 + demand s t p .u32) + demand s t p .u64 + tailBill t

theorem as_collect (f : Nat → Rat) (n : Nat) :
    sumRange f n = collect (List.range n) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange,ih,List.range_succ,sum_append]
    change _ = _ + (f n + 0)
    rw [Rat.add_zero]

theorem calculate {s : List Scheme} {t : Tier} (ok : ∀ d ∈ s, d.validFor t)
    (part : s.flatMap (fun d => d.band.indices) = List.range 80)
    {f : CostLaw} {p : Model} (hp : Applies s f p) :
    charge t (padded f) ≤ payment s t p := by
  have owner (u : Owner) :
      sumRange (fun q => mult t u q * f u (max 5 q)) 80 ≤ demand s t p u := by
    rw [as_collect,← part,sum_flatmap]
    apply mono_sum
    intro d hd
    obtain ⟨k,hk⟩ := (ok d hd).2 u
    exact Band.compare hk (ok d hd).1 (hp d hd u).1 (hp d hd u).2
  rw [gather_charge,sumRange_add,sumRange_add,payment,Rat.add_le_add_right]
  exact rat_add_le_add_ws (rat_add_le_add_ws (owner .u16) (owner .u32)) (owner .u64)
end AggregateMoment
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 5000

noncomputable section
namespace AggregateMoment.Weak
open A156.C4

noncomputable def band0 : Band := ⟨0,36⟩
noncomputable def rule0 : Owner → Rule
  | .u16 => ⟨camusNat% "$!5M,_dfwEgvqg6=G|upjJ,ytG:T4k%ipkNe2#n(lv8PRA>1plRRNbJCa=AorAZ.=!JMFGcY;;FhIEa5,[i)t+$bE(l4Ow(d*|(wC6&[FglWo>;=ok9[UN@Hp6v%?8bWyl:]cF>G8.o:|jIJz)mBB(ami3)f:S=tIWbD?z)8.a_EA%iWPrZgtvl2H[9Sz$d?_hK6irFbCF^4c%!6qt(oD(ysGhDao7&v&ut:Wk@bgC:ty;TF?sWk#C2(+sdY7up>eQsxZvcQ=1[Q!a1[Kg=Y^VwZ2EIV=)#K<^TdA>fbP.3aj+ri!<SrPNX&?H+AO:ag9$y5*:7EI8pgWHPNL3@7C*:N0xfsq(^F7_!hpSq2[1$973gi$3gd=&rSM8POOFk;rjLtsq,o5jq<)0w)_kmxId&:!A]b(5c@Z_OP%td&fwEZHzE9S.7PM*MkF7uWflUhouNUgo+_ILTHi6d6husSDV?8oEcj?Al+=(IjdEZJ$kDi2siwt&*cCE)GUYlY]vw4K@kqHvzd)E1W.^q^+JE5nom*5^lIjZN6D7>iJ2J?xjuu3QxfHOr=hPx0Y,l",[⟨475,camusNat% "$!$dgOH.xoiL0tzfUxBgYnh)$HVTDi$BUj;s%wbw&u$g1bpoD0A>3v4|;)(zo#ved8;o>fS&;I@USH[ALLUQb<)SK0#tOF.>>&R7LfTEb;,kdTFCvn@X:Z5ug&IG!V9^[S=MJ$Vb<mN)!EcWut>QJ+G0Bj?3aK>[S,BE20LVpLP+9=pWby]C1[:+JmU;%3D@dpdQf&PVJfiMP>S@rT$]c+DI;UMp==vsEWcu+96uN3qP,$j#)*PlN?sms>D>0Ed19PYkp2hc8nTO;x0U)uvq)0+yd?5ml1F@I;7e(jy?=+#g9ZjB3a*=q;4OAaJI]VJfGBaX08UM+#z*tyj09TSw&@#jUol=.,kVhr?]7#l67%<ots!,yzOTX+2<F[wR?ZC|GK9)1XAEWeeaMzuHh1zbW&Sk%GxAI#R@!VdE+lbj1IA|4K.^#hr@&K_;Vd$ooQ:KCR|0kB*]q,QYQgBa*+:H;!5G@!:+C#Q7XwK1@(bCCe!obW_Qr<W^nM5g,mucj?6?gAepWtHV+J,U33?sH[O0)?0^@[1u&X[@G0;m[LIC])b0;Sd[zc#l5aJ%Zyj;&!MU"⟩,
    ⟨1071,camusNat% "%!!F_PKLN>xT2BN44IF@Zm18w9ag<0btbams$w*QP#%8%SqHSL@0h*3BQ)BYC?eJ>t_#NSvv.aj*>%]:OUtJ)j_i_&[&CR8[[7qD6VLsK;.wKufLFbE<EvJ<sNh.EP]h;l?<nlbB?_.sNN9CV_If0g)nQ<vYU(W&H@fhZEF,xz1.+nGym1mwTUKj?mX;gi10if*sZcvZb^4skrYGiEqSNB<fRNLA.m&&P#,@qAtBYs)5H<V]6&&W$AS7,t?:=y6gy*nx:WyAgw*5gu1i_oI3fVB0tXy#@lddTYMsxSoY)h4Cqgw0=bU$hLt96C38eeuSt(kXFFjI|1;#KO.dO(S:OCU?g8EHqbPZG2!)arZKe]N*.xNQ]|27[chK&T.h6!|Sk6G=hXHKM*ZI4K*s6Uw3[G*ITr]wKu!1uI;W7K3pR>wTR#6(^9A&%:D!_xn5%N*.$lKF|76AN|_k!K;P!<SL*3Et<gpJ%&;.4]yq*>Zm+fWu3Svpad%qZQ@Ui^6_Dm3u3HsUF)5Cfi2qhHK@ttx2uhvAHrd^$?L2#oKt[XD<uFptcXWVUL@86B0FIK3K%Yfi"⟩,
    ⟨1680,camusNat% "&!!!^IxkWei7g5MNN*GRsANSak2.26Mvn#iHbh^sej;A>H7FJlXACu]0@G0Or<Xp^3K3|uST!_s1&P$C&6;s^@Xt4mZkwY?=5[e6eHc5U4J@Nip2Pw0Y7aS+n*K!(y[rniLQhTbFm>w<v!&%(>ti([dVQqi40qma*X;CoNAtgk&3zyqQa8^@?Lb7;wqPDj;QAjFciNxbCI*(3ST9Sbsxd>Bn[R<%v#Ur)wmTHbI!P$aXxMn9[T4#8.0m@m!>#|AZj$W4wFL8loR_D9$D0:vQWbOxZ$?+vuEO%6|?T,^>*q_E.hKi@e6m_NZpZ6u^8>p+NW|(2HS7%57UUQ1!XShtiYzJ40<PsWV?h%,)..WH]F#XVxuA]bilDfKNgu^6y2>lJHM%i@HEteoZAV8M]geqtC5l4en9pWl.QBh3,HtduSBiXa#]A]]mT5wa^Vai0l+@R[[[KwQ2H+:Gig>l9s!fv*fS*+O#^^r$6K8p*4QKdtFWb_d[WeF983ARxQvOdp(Gnor)h_(1#>Iq.Tl>imH<s8x34zehT,3ob3Y4=)*3^x$*)8FELYl9D+<5NYEBHxq5"⟩,
    ⟨2353,camusNat% "*!!!!+]5@nnE8L*,dA4C6J0a[V<$FEDdZpkN]nvV1Bnr+]0MIa>+PNUj9S%:eB]Y&R6[pi4r!B+7$iSR];LU^WaQ>hpdu9SEhaCOK,N5myJ5ltKD_B$uJ,03(&kwYVb8e#Ecg2e*D!PJwrkL=$.%ysy@;CusP&*4Tkw.Fw_PzF2tncOqvYJkfmdWjTTUDcE[tp9dwRmVaEs$(@q(6p]kB9RBOcq:(nOA_BwP@2tGIT(>IwVTeF@?gG[%tr8;MuEdx(&?@e5>]oKNmoznvslxqEtaT0TbpzL]0(Z?V*B+cJX%x3;FDqZD*eUJYVe|;J*?a(#^c=q_$2PbeVfUffSY8Y.eoq[4Laof4(G>$ml,NfDv6N;JsT9qq9FM05RUV7]UQ5U(pq>:INeZ;[iEX:!CaD+D70WYnoreJLf8]&R:2xR]]S$:iNGgLW*<TIBVs6j>(&=u|*EijI61rN06xK5wd^wN57g,(%v*S9yi$@p<aytS<>ExN(xWtjJTHsP+jCvV1j@Xf503$s^mP7$2B=bXu3v*EmL1K%E#1Q<?xHPxMmpVGTv>vqW.tGESycA@N7Kj"⟩]⟩
  | .u32 => ⟨camusNat% "*!!!!#B;IrOSblVjk,v(4.1BTk_0KX7b|4_B%eG)=1mGGkvxva&CxdEnk91|h<t&RWA+F_yt<KcWB<@IFsh.vnB.u)<GnrEnV,<.AiRzUqb9@R?clP3D!o@xMt:z%cj_+>#Kjc;hVnL^.5[*Ck)m.@)O+7p]rVrsN&wW]VNC8#BIpKZ[D9zrsV=q2*VI?0K$(N<>>].S<lG71Wk(p8:KS^0Lon&8&4_l&HPzK_]83z|Y.e,4|c>O.@*CAdfp+xOGrm(Vzx?4d<=_)$&ix4Nd!!rnq6s<]Vt9W;RKgF4qIt?<VL9:+kH1xI*jUT^g.U?@E!<]1WQc3P^Rd<I+KZcRK+9a>[KJsrJv.hX;rt,MhKj<UMGsWj]V>q>d99$C|Mla<g_[!fX]8[;a:U&ADpVK5&IHATL,E!Gh_noS!&.AW<Tr&*inaeT9j((LLj_MdeL9v6ECdlXhrCK@GQ+L|Eg^jl&MeD7fPB)QlxTIc(AScPgiS#ZBktSWe#4ua_Qs;|l?l=n,ZL8>4SS&6qpjm0qm4|q]v|i5,=PA:1h+px[Cke!mmh,LNh40!vo=_6d+fXk]",[⟨475,camusNat% "$!3ke5MY&L@=Z)<VX]ynV<N<]j2q;EbQMzO:R$i>XNTJdEi7ka|tYAOs[:6$.Q5LTUnh_^OBuvN6&F5B_8*VYf@$*y_xQgZ0rTMB<?dS*8W3L7#%@+3c;kb=3;Mdh%^ANfH,Z@M=*N&kq&+$+n1=O?:(2,6rgy3BtZOY.6A^B$nD:nL*<=[55$WUDBrlfxJ8Be:YqL;:]WXp6m_d8Uo6i9wZ8f7G#!K=|Z2j*?AHB(iXJt^Eb;[(Y[1u,7Chqdp#h%?[VBQ3N$)y(0]qQ:7hqbx##NOIfWvLT(+G(Psxq$GEST*F.**yRDOK2ZOfo>3CCTVuc]BAo6CE:0E0c==Th]tqfS$4ef+LALA>;mh|YG!_f>xUGv:ivZc7LNONTRZ@uh.Cds6KbJI0050x>Ns:zy)AR^>2CUQ^G:hQ1^#r9LKB|+Q$^7<rgGf]=KmW3qC7C(ChsL7lDEnK,kjHLefiFheAtxk!OBVv(tU_6VQ%fz*dg0rU7CxCfQc!_u[=L@[UAcRZ(UeV78ewl9*QB84FTiAKEFg;fT<6)v@PXA.^K3ru!9V%0@fE!ATr:z7HUji?"⟩,
    ⟨1071,camusNat% "$!*#Jg([Dfm1$Rq@q(Vt)J=3I2O?|o?OeL[?%stq;^Zf9_^sMQD>*HiDmU;;zUQ@BKV=3CbuoxuJ>ulVgl#H@JmIj_uSVvcCODYiAR^5ABq:e$7UDQ*7&SC<Y3hyiXirWAwX5a0fwk!!#>^h+g^]g4K[8_O+<mNsmbwdj,sg7c[M3.mHfw$3T9p8hE4#H9i74wvgmM8wjf6ldih!c+gN((MC]*NL>+bJkBNhc^hrdT*QJ*fR_&Pj7VFhBz9VvF5zasQ9zJwWT**^J>zbK(Y6+<]dbN@=#KjM7ilL@ItSg|VcL3PeQF,h=H!ch<z5ZxXASD):76=<MkJdF,iPu.kH|.@:qK&nh@8jNmUz^;U$rfweuH47Sl*,OzfisyL,kNB4uXWNWmfMQf8sF,gr1FL7wH:#wV6=G,M.9$zV0Ibt$>@QgPvKx^2Rb9&bI=[4arA(23PoD1B!2p&iD4b%Y*(0ZqWI$o(TrS,M24;cy2.9<lI7F,$NEjVl*RKCE2PI,S0,ZH^b;HnnlTQfk_k+nm6Kocn3[O,%rGWFWfsOvH@Rj=%Kj*7.>X:9kJ$KGN$ZhDEw"⟩,
    ⟨1680,camusNat% "%!!GlJEeVb&OQtW@=qp1w>SjsI11$9])V!^51^QiyOS)e^OY@3ZR1ALOy8eDBMj;$l%E8jYNRLMM6:3)mc0D*zJTGU5;fJ6$VFcIBt]TM<MV)INk8Gl!uM1Xi@Lhx>B2y0g)_W)|9V3mbS;RY][:pEmsU]LYn0y@3_%j!Fi5L=0&>h&G>^V#PBKOXUii#^Q,y|TDeqOfgZaYFtl582YfZm(|rfVASjDc(50<F_unVSxO$uy3Sp*=:PD%WjJn0zPCC5pdnXL|2%G61F^>xqqR*2ci;7okj3GyUV$d[,3$G@Byy@|d8b$kCu_cu<a_XiD=x2qX?*HCe*s<Cq#Kk2rr>68=b=g.,<S,OT9J#QYauA?VqJJ*GLA5[3X]F;^shq=Mw=^lD(g<MzIAQ;7yw4s9|7)^3|>u>BW:Mz&KWP[KeOiRO$HXKyc#]]k#%@zjetGjT7rd;s!VlKESt2z60XMAQ2M4?e4pBaN|ZP];ST*#DiIR]hN5?cx@j75_mPncKB,x0pr9OgZuK8m!]l,3!M+arZNOf;zZ>b,=^Y.1sTaEC%f|o3Ioi!ggAT4oz>>DKful"⟩,
    ⟨2353,camusNat% "(!!!7TSWb76ws;;4uY!lR^8^LX[,?d*l?Mu:,5fW67y,cYmrCfSZ:%<|@be<$ClohL:Sh?FP?^Ef;ZR7B@hk.J,Ob?M>$%[=UvX)xF4Okr#vUD(a)Veh$ykeQ:b^HW5bi2B$2pQelXlKf9&M*vQc%[<f0BbVf&>tJw%@1*(O,Eh?KejA#WbqD$nxJCv^@u#ps5a0DZ4a;U>Z8,_n^Q2_mLPJ6:7zw_P^EF[bA<0C<D,%xB|%aW=gnIIwOu7Z?b6=m@:l*Jf)OQo!mpMr#g*=kJ8]dbT]8>GB@JSUY.iz;)+dBSsoA&#i_cD0O?7etLpbL[VJD[oma96,S5*5Uk=khK55O=:![amr@q,RM62t.bOaOjS(TD=;qZe:S>]pgZKtLY^)faud%.w?VKPmMLa5R@4X792Oq^=;TL6jrLjlqtH[dM@+F&D49U+)?j2;Hxemk,Gj%1m#A2._Zo[jh9_t&[UeGoKwk%@N%h.pj5EdID).bLc_YPiG*s5#|2>MB<Bb.XW=<cRFMPe(2^]>^=GgKdB)+R@f4*%;t:mZPw@+r%v00$5hc)&+:>r;q>?)Ti4|"⟩]⟩
  | .u64 => ⟨camusNat% "(!!!,:nE&U;_UT0^20<E^2W1i7]!fy@CI&%,;P_JMeH*2G0czGU_[kPMB42M(dwK=z8Zds26dg=&.4d:u;Hyu4LWSQqaJ|2SM:>nuy%xYrax90q*:3RLgN^0xD92Gr9?tMkH;u_CSkwAytwlsHc$9k2gB:63,jDVc%Ryo|0!oxqke!%Ib#bNr4kr+*M6Y:x@cZ(^>=wYkmxQQt#W49Bk]5ZTkbrqeu&.&w>:U)gRh$x6l1!=h)G#MqkDYLygw$K;3TMa[SsZ6C6|5IArmB6SQUO#IZWytqOj?g[kPrd;4HWS+=@v<Wxd;Umny%ObH0Apsvem3y0_|MmHO3m<CJmZvTTdGdG:I:HCiVpodF9cDjSiTrv_>?1*tt8HA_rY9nb2eODJZeIVELZW1(jDzC>(I@=Zlh.%>DH,?u:<?oq0Z>%6r.:A2cAN!$VSgI.5w*TnqwNpe:rg9>|=Pd1eW]rI__@vJq7=b?*)X.c72=Ms3Ke4pWrn%c[wmO:DkONm%h9+UP5RN3.qd:g|g(8zQ8Z#&]ve0th*h_Xncq,!Yxh+<nD1WG:,FawU=<SHCXzDW&#T",[⟨475,camusNat% "#!|HBD3S=3$Enaw^+]eyex:H+Bjk^!!8rMiO!ig%42Rl.xv_:J:wf#J]0h>qYkQW1qAPhow<G]UAT29on*>M.q!Nd>R,)57_jG?,b@JrixG@8y(.l!<ERvJORJ%7^*dVZHrs,JL<=Ld@]uaUYs0XI*LICZ1$+lv0&xc5)AN#BXYW5Bk>Sy+Dj3|o;]!1R)E9!0._j27KSjZO!E$LJa=;:$?J&>3ef!8W;sX5XmNewi,uCf_Hl&(A4GxN][dZ#yu_wM%u>WNB.cN5muhove?PsyRo5S:<0wj=>IvR&#<xOdFd^@s3sZ$zEsPPG4UI?,a0k9Mja|Ru<jShwzPN(QnAK?1Sge=^^)%^H<9n]yKh)Vny@s3,X,PI#,$T;:Mei1YZ^Ff>$?+6q)LG!niJeW3[GSw8fBHGgmE@V!VjKN6aiFo3E+g(]9uuVVaTF3g^x]5rdtGr9BQ<8hJVB$3V#..cD5+Bp7!3?a4;#YJ$_ct<#c[8(op47[Lh^JE9N^5L#&z;:B(!+l[wiPpewK[:>j,G>)e1=fgDZ4KkJCx;|nQ,Npy=MzUc,w7k0IQT_qIYI(&?"⟩,
    ⟨1071,camusNat% "##K>6Q7;e5D+e>K3KqFYZ04akyC5rvpZ7A&kZP=t6n^o<@4._]rF+xPQ_Cn0Mu;l@3F3YJ1SuD8ftwAi[_r:WndQ?(AHi$%e+o$jq0epa]hGD.EL20LKixxRL+URiv^*fNr;@Kkh_xFXBQ!n7YD6krv5[o,+sNFt,*.Wz##Z$cq1&gPZYqHJu;|u@:pOi$6^(ef?17Q*<&]6%8jbgE0<b)tT.2.6NZM*Sg]vbc]TZ1Hk8T^A|XapxF>gCt6.fUf77i^,)1O?fBm|?4BhJ+Ekt:xvrJRz0L?PgzV[G1wx_(|D<[qqMwg.dCG=$[)v#:$0bk&mHm>uwid_l6w#e_PN8t#A$m*Cy|DuIPT|Ht.?p1l6>Q]fH!*ayl5ritlELg)l.U<*|Ov?>ef6qvFsoVO2Rxi?I._=zYA@Lh?J+<=j7JaBLG&(JlmZ3h.*(QX[AJx==<Hl.<@x5AU5e7WCPzAz6bnvh+fhPgGoyQ]G&idF?$X]6ZrJ(On_>e[uVu*!FMI7F5P&Js<tw7[5:he40q#eLtjI6>d#pwBk3^3S9v6#*xmeB2nf#J<Q&J9VkKw3@IQ#"⟩,
    ⟨1680,camusNat% "$!:ci0DzDT@Ss0.x[.3(%e8|,vBL9i27@ZIurRlY$>o?C$8.%*vXDN+1:F=qM>_zgz4<U!3uf&&a8x0Y^Iq8qQmW[f[G##vJ:Zt)RDV$;Fj^jtQEt.HnXY_A*WjM1_QO+xZfSDVgPYxeS5kSc8GHyZ,?KM!QSd>XS#q*VrRmB,3wP5wHrK1cYvPHY_BdZG505SPpY_O(Nv[rY2%7OGVt(CI,lzz;p$Zv+SMOPX_A,wnI&Ku(ER!lkscLe9B6b;oE3hMk4C31y=!:ijlxm]$k5OXP]o.uCBBHqlcSw|Bs+R2J[qTPd=eCXio<N2)vm2IL:ZxfnL5sFKTd[r%$;D!5kB|i^fvXBOJw^Jx_9;Q3H4j8+E%N#:enqZBc;Frl#0Xqj9@&6B5b0u>sVzD,#8UQexwCy<KL(:y50YYDx^RdT6Qcu!L?)1lvy$_,*.uhyf9hzw@4Ne.=Mof(1V!E4A4g^oly9pS;xr7=91aNkM9|S3Ul]aK@!t[kgv$x^4s$@P?5Az4ZK]w]OMw[EgExQEz1t;@8,1CTi,f9)&&dve@J(CL3?9MBm,I:_?U^LI)y75:s"⟩,
    ⟨2353,camusNat% "%!!LRO5l9dKSAR.W5L+h|Nu=u4O#oqx>M)V$GzzJ1!ZcY>odv5rqTQ8DKPluAx]F.Hr8|!QLbz*7tN7eOQuR>OkW6aEU7H=0KcUvC>$]x0PEztm3QYzMrtY$KS0kxM?s>!1J(B2FKB0$+?_6WURb#^nEjdM!c$Bdcp%fwpZaI]<%X=&#WS$Usl@,Oo.|#^NO*JW.$JS%XDz91X&&8Z1DaYJ<xnbhBCaB:qbd8o[J(XbX*h;s$;P(zvu;FQeMC8iYZD@3G%B:S]Gdpm|wmrY[]WRrVhE6AcA#[;(t3@HYv8wBUk2vD#Oh#mQS$%PVDGT_zJn1<GW0j6ysjbm;D#SR*wc_9bq:J4+fdFsC0@GKoaWOP*U8g?giVN]rY2A?GdgiAUdS8bgS+BwRb$,2(a9>E_Rg2:Y!eGYvw7<^UrFw)za#fq@qVoC:_9Avj@qQBm+mNc3KwO8B$MDh^C+dp>5XRKN*y8)wRfA3+pI[DNn6Tmedsf,&Yq22G4W)I_p%(BG^CaGQJYU&_pCB!eC,p<SEmC:G33o=a>H(v3!%iw_hNY94x1Sqnp3z<;eiGoClbu%6"⟩]⟩

theorem match0 (u : Owner) :
    fits band0.scale 76 (band0.sample .weak u) (rule0 u) := by
  cases u <;> decide +kernel

noncomputable def band1 : Band := ⟨36,15⟩
noncomputable def rule1 : Owner → Rule
  | .u16 => ⟨camusNat% "#!B2x0j#YEniWawsu]#M?WCp_t3rH^^aD.k@[ZbpfFPf,9!A2idn5Z(kh5y+rL>hSg4F2f6_USivQP>J<6mQfd_gl+zqVVF@(gRq>;<^xb7L?vmie<jV+@3#]Yn[tUd1*P;jfDRI6i<i3(wLeBs;S7IH#9h1QXGrJn8mVj,B;GvJBS)M@o(!D&tj;.)Ba3;JO?m6**ifxFHrZ*2gTU?&xB@[R2OMa]rf+F+=,t1n%<:oo9hTJwgRZ2Xcj=t4Jam[Wcqv*2lj*W#_kQkEcr_a,Bi)ad=;vJ!q3qq[Z+?2:,Vc@DVn7xC6WRWj]C(n=ItWQDDB42L.h=t4CgvAU93,pfeX2i=#b[_M9&oa0;]|P3oTExNk%i|eDSX#8+)3SAI!GGT&qg$]C:*Kq$&qYijedtDRVrO_NjQXh]_lTa=w7870@?7ae^xD.pN1L8GqXAgGf&!In|8ER!k;=SO7qPxIxNxZEd=<9=x3MBj2qwL$1;*jJWNE_IhZWQzwX<?4v>^+;<Mq.0,4J;FVwK,l=fI4da]7TF!+H4WsK]&bzbWK68]RbV!umXnE%I",[⟨24,camusNat% "%!#J1(t@!&smZFyY;]CO=7vk)&Pl7>hi%Cih$>M_V95horA8@:BX@l|_H:TQc:G9qkV!kr9lnODR:3H4cTt)(Vak):A&o(Qs3aZ.<1R3a7jap;Omxs7X!1(n?aEiVkpR&jO]::.bsb6?+)9^K7;eG>txfXu0gDv=x#sX*+<&$y&CPK15UxUmfXN1bgFyGsJo=g!&;>G(9h?RA6nA(mz>hk@03lyuyL)aqw*PTX5n5S^@(kD)5th%33#x27,sTYw^5kgN>g%+5@(C1fBSiAhA1;oKq#MM9.=rXqcBKOXmX7ulR:LD&qk:EA)FC$rlmm=2ap[1qQgZvJB8GX:Yw;rK,xfs134&fgpUVzM_LSto9u1:%Cm)am>%^CIrPPiX*>g0|<Q3$:Eb=^[ELxIlaAy@F#u*MTqab7ujTK;hNa7,dt&m&kMIPZ7yrgY^!RV2dRafzxxYj%CX>nx^f;mV0+@GY].6?Qe!th+;p;z85t_re=.JCqJiV&DQmCF_79t^#@F<?w@kUEFO7+8lVDi,56.Xgi=:%d=Zp7VdBq,Y<!gJ_psb6amslay5b8Ug1Rx"⟩,
    ⟨305,camusNat% "&!!*OjdU[y9ie+2KffV8>aS,9zn<Yhb<t*eiC(WYh!c%WXA,l%2V_c!Poh11$doeXmSot(h6RM*BITq3.9x4oBw_vmz_Ei>ctevT0,LJw&L@pxb!=aB|%g4VA2?$NShK&+eIO5*g95mG9;HBo=w%Ds^#A0b@%u:Nds:+Xwnk<3;%ccBy4[[+wueYFB>1y9q?#nKpwCCJ8fC4n(MXTe[cr5q@1Jh4dHWNs<(kt!arz3lgkhAn:th.ed=%8E*W*!_W?W6HEMnu1UI3g],>?]?tkN64v5FOV)A|f>JWG%W?OXLq?4Zl+>J%uclj@Lh#O8P#4o*%zvD|]$C0au*i*vcr$vzPrl%gwar.7;yQy;X&Y%$3ornrvoT5;L&y8F@vS%!keaaWnHbJIA3|m9D5xAlg.RX4GI7dCYrf,P;i;F(ka<[>r+e6]s_dwa.W=UsNKIfplw>+$8:G2c7c00!oKd&w6_|NrQutjmBc7X+X09dbhZNj4(Yk;|G_p.>DbzQV<>atQn*fXf^1Yq4=j*hdOQz?9,d+iQY[a)|*yPY$UpE$%K4PB)hY1SOt;o]+aJ?"⟩,
    ⟨788,camusNat% ")!!!!h7R<a=ab0ZBAj6;hs98+iE?R4+1G2+3j#;B9r?:*T4ToZ#5z%$g4?!9GTyo^;F2l_g#]>;h7m9]YZ_]:RD8ujg.jawd*ye|R95<m#cv%ZyW1R]&$5B,7WAY1Gxc:YbU0,n6)n:vR]qFo6uT@o+W2F%#7U#eO=ut_!.G2$xwA^fk9o1sV48Eqxb)=R#5Rd$Et*Kr@;Iw*,SpmWpAzsKr>a<s#rNUpFGGw%Gs(yB$Rd*9yrjNp:9Tak*?kR@t+ljdm?<=R?@VGhPaa[nvT5ngzmVQ]h@,nTScaZcP5vs[gMxE4b8lq[S+W;TBNRdY.v<GNPIG@Kl3j9x]4?)u+boyddTwX<rvkXHQ[jbPe&mLmeMC9BYtBP*#+=q3aM%#6u1#w.y2Jl9=Cn.3:!Z^$)4)MM89p[ViS7.!aw(g_q0%.y=o>nCOlsa9Sb70xW;QVhILA;Z#(qLRg%IG=t%IVvE<u;00Tof2_m4NiF43XNL9|4xB>(sVwiIKe5vX_5_JQTTk^2w2?o#&e..@|XLsf*R9uV_C;,?ld7($rl8JoAC6vVJ,PxijR.+p(;D"⟩]⟩
  | .u32 => ⟨camusNat% ")!!!!H1:(E17Ql3T2H]1YFUVT+Rdh^x*dq8#o&]L&)!,GQ8<?Dc(Yvj+1d1D5)Zv,D1S+LSepLV>2ZQA(vHo4%ZB9gQPR;Xv=IWiD2L|heS4+9PE_^f|[mK=L:n+Bbuw,E&I$PwBZ#WOjGSL+jXugkd0U(3LDF5O#5BZ.i!pwzQ=WcJvhLup*e)w3hJCYPpU1H#SeP:(8E0qTkS;m>NHo2fSczVGYGo(4:WLa9o>MpC^pm;[Hu<dIacSNYgXv9RpdmxA0[)g0#&UeWVCRS&E@2VUw_UH1JlLieg=Tv|OC9n.Eh|?w6HThSyNEK[v&F;,K_oF8Ov.;ah(C5WO#uUs%lE!e,d#D.$4cCY<Jq%#j<*+;u_4p>|5MFMT[f;V0Z[pZtT+Y<h+7n4fPYwmTW9bn](Q[Aibx|6Yg+sLa:yoKz9|SQc.>lKwl;QJxUP6)Kxt?F[+6!3K<LMcfj+%6ol4)QzHSG(sJ0q]Q[mjD@q%77ld,ZTru51_Dnw8hS:GxR7U;%yG[F6x8dpC_@oNA<R4dcFdV,3]1B1wRxEDPq@=8I#mJq=4(T<s.AXb9EM",[⟨24,camusNat% "!1RV289R:=b3hurbVp4to>m#<67L8a?ANh)4Hjo&d=7kdEN4tJ+gr$p1kGv73X=5RpuYvLKtC0m(pI?$e%|]aIJznQ)!_ZMPBqS68WICrade*80D;4K4ebam6n,I;W2A6@]h1!i=L5|Eod:c1dC85iP&!o8:GdQQ=ErDticEqffai+m4gUY[?(Ald2[ghEn7cDXjoB?uv,;qR3J,Ws5YR]<NAdkOITHJMa?]Dj&t@pe.>v|L*5G>ebfw;Cheii%+*ur:jmtjE$QU_meDQ43WT;FgqcJsrW)Ar3*baEr9OQ]^b(jX5WY^B0l24U$_pL:pY!FO0i6o;KB,+:d7tOsmq!8NDeomys&sdBg4x&)C;(p@5<hEV[)T$e39KT5nJs^nPV.y.=L6S,,rd[gnEfx1pDvc29DJ&.=?A!Vb;RuuGdgPPZ=R8=>F?)OP5FN;CTs5e:Hdk0%aV7oi=p8[0ycl)C*PacT(+b&3vXj5y)Q0+jn@)Ci;PYA%|.xF^G$h>90HnKTIMNC+NnR!r_g4,St0o=%6ws2y.H,qz]BmyGcIw)=:bj0FDHbt2bAt1=G"⟩,
    ⟨305,camusNat% "##1dhl>Va8HR=G.n,%zUA4ok091B6^BJIcv+ww[FAoE!8wlBUXT=?U[xcI6MIRFa[enSnV%#1E,.S6#iKe9d9cMU13rDpJCNdx#0yA]e_jUg&K!1ZC.KYKKi_.FMf[9>G*1&>k$<qemh^,G9tu@3uLG@n<t6y(,+9ajzRAmI5I#P@ix7Rr@ql&f|0rkQtUiiCmj*SP3#ZZ|3sl]GRK(YHCt6nkbwGKmN<+h@?=?n;B!Afgg2)t)^obZ,jue8LXayB2B)WN;il^_C;++E;UT1PzjVa,u1v,!6OT6baiS!2[Nx*WkI.4C6+%@5=TL5.bf6qjbgl=G&jS)]pGk1wT!5k]VKSX%elJd^vu)IZYJQKbUbA4c9zLST7cL5bUF<$9Mb5)!L6JO5RyxfKG|rZ2YFxwA%wz&Ud3S5G)%,JiKQrx;5b,|5iK$ncPIj&w>h1&nQS^:[@YR>=Y*%n%mw2&q(!7ofQNfHg*MgLc]yTy^77zVE]Pfg7YPg1aRmyANT2?&es(,HdO%nDBoR$]qE7|3roz_*NKmz+qB|cWFJuZ)f:,WdNeRBMJm,@JOu|mP"⟩,
    ⟨788,camusNat% "%!!?gaaTc|=V:o_K8|wJW0LI91I3wn*FwJb403r!y5*dE6kvucQR$$f9G:H8@s2ti(dm4RbY$?#<THtD^I.W[B;mvcMp0F*Gdh;SyH1NL07c]oDG#Spi_aJ@VA&Twvr7Ftl[^BN;QZ>E2xF!L*pbO*M.;*hGlb,3Xv[CgsMU!0@jg!Xh4X)gLnNE;()iAG1SnK=Le]oW0H4135k9TQd7S$p0p[8N:C.AWwU4JD#(c]Y%wKE13&)_]rx>pADn),|D=DFs,C825>d>SrIdf*|P*hbrpGTh.>3K,.Wq!L3=gL&0Y2u.^|=Pv#ly2<lYuSs%kD#Dn4]zh@5e1M:dlTG4,9>%s!+jJVq2?wAU>&(+C!rqsH=vIFFKb(njMv)*!%P>L]]e*>Bc]#e]Adh,FtqAJCM$*b4^]Xn3nx6oe&x5r8Nq|$+IjAh#_oPn4c,;c3V7eC#GNLvYACIQv+!JM)^xpM3^__tAm13vmQ:HOC2[%.hCSc=fuUfvM*X$1:x;T*[i?@ITY+@+W]8,G#nvYytI+ACn&b|Y2O8L8H9YTrEaTpHsbKB;!$KWRT4*iR&"⟩]⟩
  | .u64 => ⟨camusNat% "%!!NCWtCBy9Pu&Du<h.@(*hU+<($7|=@(yHk.AY#;Fz%o?G:ih_0_TrZc91fJC7<t,say>HGaVcLnC00K]w?a;qOAc3!U5i2PN.,H8J?B*el,VOCbgmgLz,d*wW*]qQYF@l=TwdQC>5xscl+mXW^TWJ.ktP[i(=@w7W&OR(GaAZFt8td;Lt^_3^!l([=<&K<EY3;m$5&QAA2ZVEQHKFHv|stZiXo*K+Zcm;mN+Epg[sMRZ^_(1?]kXIOAcG(e?87!L&Q9pJ4.@YOT@&6*YqYDf.:Y!gU18kLMs?#QM^I%4s9VBS0jIPlS38sk_!jcnM<ypY8bVdM1e&%2!(?S!&828A0#RIB8PwR?mjGtI$pU%Yq!)U6m<d900I_]F,9c1t8riR];<kQlBRT)XK+wRA^q(YWr4GCrFd#C??$sl%!,flMx2p[NWm2#tpdSTRqi[VEgWI)V7Blr]t8g0zfCUoZD:#0vS,,<4y,s>#A:X4H02|ODO!*&NyE*;XFhJId>pB0lA&$Y>pJ0.U|o&>OGnT_?n%j+q?$69e_+B4[:bckTHU$<ckzEo$!IV@s;ww",[⟨24,camusNat% ")!!!#AOVj[v?@5eK,iTUAX?:!v@XH*1Xr[b*vP#(XS43sV=u>4MH&QbuLdbjo1(9ASr!0wXr6=,M$_s3k8soHCe,LIP!QRz<RC7m3_V4&DHXxN9T*)A#qiPUau>Ico<zVa5Q@Kwao[l42[^*jw,InSu8?1ka4EI((,@ys5vboH3)OwwA0C8cXYTfB0:r8bYM,B8R::bOMQv*(h$QQv|MQNQzutZM6SotG_GQ)rBS9cs!6Sh#+rp]V7$,^UbqUA1(IwK[$+P$|bbXzYIcYzX1IOv_?7+L7VD7digB4#*jg0252_q);vVj(e_QWGTy+Y3,pD|&mc5L]H)nLNsIvpy=>Cfr8(6;ICDKF_J,C?(Ar1c1cI[3i6W)&gS?KSTnjnlyG|Tq;6_bWn#G(rev5e?aRlON:Xx7zv35Giglq.l8Bg^Uy*71ipM|QpyZ=MFpnY&.pYytC#H>+9(UxbURBhV5NCho1q>grk*g2XmRTLM.yNgJt_U,J2||K9YT)]5ZtJ$JOKB)ub#nbqjOP&#FaF3L0:^BcO:[p%;&LWi1(3)lq=>%(DN$m55uZ?b#_$zhoJR?"⟩,
    ⟨305,camusNat% ")!!!!5&3oXyw$7=PZ?X>+gqCK,>o3U(B63)>$=GJw1T<5sYrcWctV+&fhH.Gu![05RJuJb2(_BSb4uSvrrh+unuTRPXU2@#xG8z&Xlk4X!X(nst3|Yx(=&l252;1I0HxfgNl^.QZBndgpp,42]PYyoe[.Ls0.NYwnpG(I(m79PqZR0[IBO2=B=GTw_OmH_qiCV2fd>en=dp|I3YmBQ|&F]<VIvB1+PDp$Q0Gknuvp!ejC;|0|0@8+vczArM5Ku#BblDVrb=6ov7pIT0hI*cC>WFrqKmqMkQcJpXHwEs|?=aR%Fa.wb6o*nQi)e&bGY_%OmT^5.vPQ%,OM?uSMBwg>]L7J?t[er[l#BAyjas;zXdaHfxivg.0+i0INl]InKY9N*aYq_6TDC!txfaF6K[pa5+>?2NJXd4DvTgHku.aKAC:3l!&$Q,;d#SXPuGR;$e2>CB%)kf>Er!s=0nJ(Y@(7RNI50Hu877tn.7(|:U(_[CdKSS:0:_:S3P9$yr0I9nKg^w61Emqx+lTW<Y0^x9lrhOU^gRHTS8d8LSCa7>O&,;GU]KWuSWs!,E2)H%n.qZ3"⟩,
    ⟨788,camusNat% "!.t9_D(5n!YL$UhFk|CFu.s11)bjFxo,]=:0.oSN)CI_Gaw#FLd9MZQ13J2!gpOgU4..@(Nl>g7vo&l$*^a5a_,T*V:biVvW[%C!7Om5yqZ?oau938xaXKBda0vB7W_=aYr)E|lA6T*5^3vA0PvXKoL>f5YGOxZcEhhEYIh@z(|miP0jF6Lc>3F&D*5qs#=]xdWaRfy%N5Bxb5P_%Qq%p1b#9[*jm.Za_)oLO)#>#>D_rqs@T;Q8vlx[!j6pnxdGtjvsZF2D_1p0efs4l5kGdSPT3NQnf3]43nRju+2N;u2#,OCWZlpw#dY[o=zL,Y^gV+yu9pPAnBSTaKMUtcTjfXDXUx@kb[)[O(.#_USM:qnd@8BP>wMNAKb;_AqKS.6Fx2a9h@X%myLwD5|&(LHXkS?Cn&g32!DWktHyD#0tf5OZ%oOZ$^W+y3:3S1vX?:LaMZPxm=[MZP3k<RJy3HhaT<Z_ieloClpY!UUB6BjvvSqe8@XL=lO6H>yMdi;qU[)Js0SM$)GUGu#kL;$[_qRRe@bbmfO$c>T0#,gD8O(1l$*,1c<=Re%[Y@+U]&K"⟩]⟩

theorem match1 (u : Owner) :
    fits band1.scale 76 (band1.sample .weak u) (rule1 u) := by
  cases u <;> decide +kernel

noncomputable def band2 : Band := ⟨51,14⟩
noncomputable def rule2 : Owner → Rule
  | .u16 => ⟨camusNat% "%!#Y.|d^T+PYd8qyfPm|hdArp65f11V:0([|[qIGJVU8*N_W!r6r>VM4K6z_+iBNlQ.WU*[Dl+lpN3Eu($:FKYqA%AA!eaF%bg>7aEowsvkHF6PZFJSkKI:X*OiXkkl9[QAn^1_iCbbqii.L:?ZL;!h9L*csG9dzXL+&xT<a2^C<7]mG]<kFl8)?h0t8Cx2ue!;hN61JR*Z>noFJrm)WCYYiqP;RP;E6>KR+?2a8ULXsF#HInV9o1;9Aw7cd$hOYf1ZZ7[5A>+T;<WVY>xN<Lx,Cd^+mM0bo[=T2#%afkDAp1elsTS1=pO(,9;p<<x1L.0|&y%^rBj#itKJg7RD<@*u)wW,|xTXWR20w)m:+,;qw00MgOfM$$U3mc099SvKe:%L3_$C7vuC<P%[)wnb_|4Q#5M3Gt*:RIJR?&H&Yzo@8IebLa?ctWk)g>S9|J%9st;j<^dj[uqpmMD?pzLk%@r%HgYU?G%UF7(Dx8<7T%d&cMS<5gly=b%(Cd#oQ][X[tZqDl$%GOVAAog?ysfK;=wy:*ZpINGnfYxTW3^|kPU>1ulmMl",[⟨53,camusNat% "%!#44cbQOE,.Xk_ih@os($$<28pV.M[Vem.1Ul4T+*ureM*RCLqotIG.,.lW;BZpJ.E8jalpoIl|I>Z#+=9I3,$4PFo9;Al]%wVc.HAz%wdxNpbs!1X<k5^%@5N^A&e7rm<=E#%kHe!&$ZSF>|Ed]q..Ae4eJO20nH|vkSxu#rHy8(;.+|uZti5p9$HpMdH+kl[ja!#Z1;ovUre>H%.!<6aP8kGMiOjQdoT)wdCSc)#|jpalv+MH8nPWV#(KAB.TBaxCCCp!0?kuSfSX.drw_k!wJ8Y(28Os|6j!Q;d@JIV1vx3KxstE;Yn*!h(TT;M!Fj%jPYOz[0O(5vI.=0(_PYX,MZLI3_@$qKoGg)B3Ouz(Gq:w4M;#Y59(otE)^j;HQ3ML)dZ0qm9tpd?,A7%.cGa$C9Zi$LW^om(SaOJr.0]YgDGqG?IL,3IE%v7s%HppB@^AK#a#QmZEOOyz:MP8(D3$6pJt#)IDmmxGr!&Lm7_ZkE=]W^C&LRMcpe?hNZf&<3k8,,P*lZxM2]8Keeftt3xT&Lz_4l_!TJ(yDR8[gUp>rCOs>+lnr="⟩,
    ⟨348,camusNat% "&!!#.7gK=sF8t:h+=&u)2_I*bZM.#9DNVmkc1:a$!3q2RooU&]@m<;wLDG*.m$G]]<cn_vV*RTx]1UwK6=s@QT0p$Ul#T6!R<X:JA_7hwI;2L?h!z@7svVF@G2eTe2R%ZUtf41k:vImh=c^?Na$_pwH:mI(7Y_1#KW)JEwF%xmH<JFFtB;OJD@DcVQRo4+llRgBMp]*t7>C0y4f8*(6Ot(]NE)+OcZ1lJKt%7<1nSLz6f9M?BrQ^5v>R*9u,^D&(WD&,NBneH8&?!;&EbYrH*c1SvinR)U8qWyl0&U=>11Bx0r8OUf<*h;=Z;V4DB_9q5Y,x_.Uin;;6NG&d%g[eWC7s@gwrIazwxBUM+UWEe5v@[9!x:EQViqCN(DT+S92!4*CB;y9#c?8CLb6X#:fyZg[I6Q@YyP3Ala^O7H8uqbH6GI#Z=1!RWeE:!7%woK1*PElG*ESH.21%s0@:eL&A*=;Lg+c0ho>+LxAjuzk$:gN5lJ@DO:X,*)nwi>S.L:#B6VFpV&h&3#t.:w3A)?muYQst27[<^b]ckNk#kj[wo6I>74viMXN:B!"⟩,
    ⟨801,camusNat% "*!!!!%<kJ]?V9+r]E>Ht$Y1Q227RK1itk+C%s2cLy9ix0<M9r:4[oi%KZN$hCsS#mgQP_?%3;BauC#)i5tda2eO*(B<Ql<;3#C&=T7:&Jz3!=NFk_D,l^F!YQeWhD8#L*MNml2NfK6==q9@C!1pX#kNnEk73Pkf[!K;aY;BbR(>]GCJyJGt+0VP*1+s9Xcboe^h>Xm!2ziyKTBWc_B2$@^2wsYC2).DGu#8gd3yM:;Of=FcrLBBHIi5P|8+lhH.@l[Cpp8i!>)Tzd%%X_;DuTOJ:%*6jJLKxjtp3H^_OK>!K$jI|$si|gO4%aC_.i:=Lm%)+ExXAwzdV9%MV*UZj_8#g]9.&G_VFq.knt0F;8!qy,6^4g+Od4Eg^Y]]8D]SW%M+g31D4tWxPVC_UnI4?m>0eSh[@m@NdvCcC|Px>k_AFW73?Lr!cgH*f<@zi=Q6A!mE)liMe,VA@CQ8EY4<WA^jSlRaF:!MD)?bap0SlO:aCy(JoMAhh(dh6z*Hxg@8@xwPKdnQaQvH:96HmwKkvD_V]w)vkOZ[T2a$4Ka!bCZ.m3wT?Xb&^bx"⟩]⟩
  | .u32 => ⟨camusNat% ")!!!!>WdZHE[q=7:Ga(2;Ef36j_KtD;^X6a$PKlZrV%y.E0s^b!LyV8=$aZqv7y0IhMy;o&^mUR$m$by6T>>3&Nc5aE%v:aC47S1UZiKH7l|D*I649do@yjX$#IKjQa!ARd#8|j*STrH9.7TXSc$_jZ,u]SN(x91,lRXx+aSVqy,+)z6$G_QR!LZ8|+n.>(NYa4zuzR?B$r]9E8T,*IeBbf%Pk<f8?55p[n!PE=.,GeIG>Tm:?PjwRDUCtD9,WJd:Q*2P=0WIbtEz!o?1l>(UQh>Yu$r7SsqtgY4cQAb.X8VTYl>2b9&A:;<KrY.;7_Wa&<=F9,v[Dk>FKajp226R3&(_.Xf3I_%4U!o1K^j4[a7xFE:6!16r9*J@5yYRn2J_.F0#$3T(4Zz<jn*;23s4gvw@Y6:|2yvb3<zUvX1ZB>+TPKqT_6dR#UYvMJh8NCvHb0mbtj1@d+D6Cf[1Um2_ON!$8=sm9zJ6F,]r1Ws.,s%tPkFCh3:qfEug9uyZ|V(bZL[Ny,(PBcQs%9tfyfeSS9S7c(8!h*D_Whyhx;3k*F_R!tZFq|qlb",[⟨53,camusNat% "*!!!!#rDSZ2gGb1M_smX&jVF0Yp=Q^ShFW[2T?wjM%7)EviWZEChp@UE92%i2Wg5)$76TjtWLhxOHPbSSJnfE>hqr^vST%6k@]g#Vx:z!kk5i_NJ1IudBRFMGC?Y<z)orwFk3>)NjsFswx0=OV5a!C5mM?4kVWue3wdfa*oND6c,uynT8IT:2.jbR;Ed:RfJN@db](mAf3*B^$A.<x#gf|yv^s3+HnrkpiEm0Bl*%q4_vk2)g+F7qi:ke2SD<r(AF$fgWo[:m(Hu?;>O&PN.^Q>8$gA?qYx[$B+GnQctk1EybPgxcS(rm:iY0>Xulfdv%!xTI;I3Ka>vNkZ&0_4AD*1l?9vhk8k.Z8DWBn*<p!B*oN>[F)Aud4PML:^*2aPm8olq;B&gXKebQ<dylB&RlpneYzL1Qm4Qh$bGBZc+vH#PAQH0S|8>C5x[]aPua6[rjn6kstF6iU@Y*:Qa6h+^,]qPOb=lv4W[+lDbU166:S9e1B)K#a*OM8&7dmG:%G+;cAk<6I&4;)GbjPl!x9sBErPE#L@aDg);tn+o6cN>O1t3js>e%7M@g3V:my8"⟩,
    ⟨348,camusNat% "#$tfgAcW7I>9i@JF!GAd0iNS#8cbD7=V6@[2p6.u0CJKStvI9Kaft;zr*af,dCW?bd.^XElFeAR<XQiRjKpT%b0#;C<xpMd=C+rrf?@gR*.UNV)&Pmh&u|pDB4EGRr^(9w#!uU*8wR@xXmyk>X55xh]Y2]Jc>9%Y<;i6vZo.n1wj%Fzu).(:N+3JudZXp|t1r>UHqUR%SRMu0Ln,1Zo4X^MtC>pKKay*(GJp@G>00qWQROtp]vMQP|%flrZfzN;$3*F:;:Dx@Yl>w!8AX9fM7PNc.m,H]&QI$C2W7RMSLGTUG3crToFJ^i=$uDS^2.yjH51U(>GOX01%jA|WK@O@vAe?m?.Q7Ab2v?;[Du;4wg3Q.L8_&eZ#Y,eQQ,ebJ<tm1rAM&ZiCx@gBfL]do_b!_q+noZc20ErHFwjASAXn7VIZce5carU$1fAzo$hV6d:O7F.n:ml2rsAQNX5mnwqdF6l3X5|i4h+MXC!IO423WoZ3tWk*Hn$NYeEkK|C^+5Ax0_5&0Q7PwN6<q?PJ@f[rM48CiXOg$3.VNSZgV<5:QbBkF#%7b63ka)"⟩,
    ⟨801,camusNat% "%!!:FgJs)>[2GLUu9P@x<ieN?#ZKR4&2*IpbVUB@wR+3azGvK:8)n2PDY0ChleyJR9SnOntnho%T^V(U73$@gdrP6S$_3E>c=jT59VCMoXwMN1xPF#dj<IID<?j|Zk6KK>LAumV(3O!Ou(b|RLD5hz=XuOu^OIF:S(xbdUtJoMeCF29E^U7FLU]N%7+?M.,R@r|o%)K+nSJ5HP3]cwSnwOw,?o|o&b5c)vXwoJ8oHleRX]s@ftCSnnXO|c0(2k!D(bO%mO384m*aGNUv@ugu&,1MC#Xe^QNi;bL]lILA#cgM3:&#77D^Ie_0cWtJ?>7WU4g(p;ffq<#6(C4M*SkoNNyhcnI22CNurvK#5<vEyBr4zc?eL4tNEEp2&Mg2!f6a6V52u2je?(Uma?BTF2..MZS%zv,uzIqcC!CX%caq@qRE,]TX4nE!%l4yAFp,RQKo$mS:ltx5j+Wh8czA4r7^Zq2wVuVRh=10|0r0b=3s1&BQ]#2Aol,a2wl>LXRwM2HDsRVg2U_P(gr)dJsD@;+i8DP.Q^*AuP1o&:uDzo$JUlr.Jsi]Q$F;1|"⟩]⟩
  | .u64 => ⟨camusNat% "$!&[l,ulPq$a?kFHayGp.(e=jgHgi#e(b)J^kJG#0>TDPm:8w_#L^uyOmcqP.]3nw[K25,yeTfz^.$mis>%FVN,ZKB!(G[&=h2Wv%jnbHUi[CJyDs4*OV03W4AtqW0N|r@:+c.P9>lDl(IF;e5Yt>,dNk<?8M=[N%:#L0e361*&7dDU6(T?,Wq]t_7fxAvEsu[3%r03:Yc*09NkP921H(CSnI]wYxFY(,sjSxJLFNL6$#4VEN$|kGGPT.6!>9Q=dnlY2m^]@I+SpM3]:e_K|D|74%,a5ED5>y;v3jWB&k7;S3RW8ZB=pj$txyM_^.|0BHK9E_l>NYf([SdbXs*Ys^B2m]GAM*EES5gI,$=<CIPB_@S8o[MBBIq]RD[&pnDGbQ1hPLT@CZxmE%83ap4ISQ[rdM@?MV,6w3$%pr*husX?]j,(uyjt]aq=w8HfTrFZ.qCVE3W|sJsdo+J$g.;>nmpYIH[nTaRys4.LiUZRU_F*qGApMoQ!4P,X?Ps;]TPacn+3niY0l]?,TO#cBfY2+(]QOtQPK>32C(kcM4@EXB+n^bpx)Yg.<B1",[⟨53,camusNat% "&!!%%;=+WcXp#j^K[J<yn@;dIMS0Zlz=[PZ#RmTS2b,)+h]v%xs%.QDhrv;fFd8#,2d$J$MH2*rrmMILV%Ij|HPXJaU]Xa#V$9LB6gw>F_wn&$c6.t)7<ZU7Pl|Tts&?l,bSKQitMcI;hC%I[Zd.|qUc(1?hhDKTD6vVw5[+$U]2(ppEqUkV+pf|J*?(,f0$z^=iK;+iZYAD?;Y2,Y^@k)ZVVxSa]G>q$3KX$HTm$P#H;Rn!Q^8I*;kA[yGZw%n+5q2^01m7rMRY;_2Afy1A=d]CFIT!@^#Ep@0H+U&k#ygudH,TJL9Rr[=<RyXb4!oJk65mwN5f$bQ(|rRD0_wJi5<[pr$,%7%t>84nv1cb#V)V@HocPdp@3:tR<oy_KSA9Ud0=LkGrK5DJoY,owruOAhE]v):.[NE<!x,O)66_Rfwh<4<@lCUIjFGV#]p$$sL$rlHrmzFp,fR*Q;$GV>JW$O&NIpdMU=dQdB@.=omQ+O_$3L)_1D4A^nU$QO_+aNsTa9gXl.(ev+!w]tZG>.MxUD?=ny7s2P!i>GJ4KJX.z@Q>1I3yNkPq9p7xt<D"⟩,
    ⟨348,camusNat% "(!!!*uGJ78:+$lmJ7&6^@X)$;E>CqKjII0VF[:_qixdua.jlyjgBrwhFG=Qc3=:*x;gUsjlwy0f2Sb6a(dIUR+,FE>kY2xJb2@s4@pi4nCna_08pqV*Y3xttDCREXZx&)G:,2h%J(G)UTFTGf5)D>3*vJszk=Fuww&:Wlpq2p||ke5&C1Hxh_IPAd;E<^65QRCU(B7:B9L9ab9h&%NH<Olp<kZ37e1UOL6n6ygLVr7H.9)Z9)j%PQbZ?[UgCZQ?gocD^X:im;pA5Fwo%@gu&1zOM9Qz_a[&a2O$5SxPtmA:x1^vT:Vf8PGmuH)K%tLT_$]cRi3L:u2xV#fBgDps]9vkOoN3(7QJd^TvLPR@KY7Q9xLwDaSaxng.Y&Lv6XO8Q6y<5v&#,U3I9#mm<jDh!arL=f%UfK^U+dNF[=DeH1@pzhKsDE=80:Kt6NmkMEYeIG6i#z(6<Rc#Mlk6cp<_IQy0hvlyr10J;_5r[#M=PI698]p&52*0fDUA]k3_lKqL6p=<Hb&IV^FoZem=ek]#fHM0Dd0s61>$!zmVqnP4o]u*Y;olT>>evO]!K<4C"⟩,
    ⟨801,camusNat% "*!!!!#^g=d5io6D4oy=lrW5:y:Urz=ORz:lO,rF:@QV%+!gi%LLMEnN)0A$ztAHhD1&$oIlJH!rQ(RZgB0;j.wB4gX=+<(hmI6NTxK%,+&C5[j^!?G1+5(le)ADsMK,;L0P8IcVV)a0:a>epv%rYK1ZDY8BY4|zWVlR.iO*ZM(y4kT=vi?(N3G]Jzp:w,=r3&,SP=<*tH;9TGGs*vLGoRya+ut[^jrI8)@cUk;!@iLk5R64Omf;,.Yj5s2PR#&>E&CVvYn@]xtXRCWkT=Or_5OsKi(uGPlq8e9_lxR7PL7Ug7UAHk]OPr6EQLQx#CPmwJj6xiBY2(!9!HG^xfO#4sRVd7B>BST|Y4(qL%X>uf0bO7.>%7!?hh#Nbg%z|$)nt,q.8z)P)zA5G]w9,tTSemy13=RDt^SDv]MA)Kx,1[|]>.Oj5z6Fj;+4F%uZDFgLo&|4[tolja$VhKHX:C6)@3KL:Gkaxf$IcNYrwrnM!CAdjkNs=>ZnCWge&E7$!Z.<,QWE=eFNzWMy%MzQ#:ha<f=*qmZA$f+?YudN+PUQg8K:U)xM*$&7[_MX3,rW"⟩]⟩

theorem match2 (u : Owner) :
    fits band2.scale 82 (band2.sample .weak u) (rule2 u) := by
  cases u <;> decide +kernel

noncomputable def band3 : Band := ⟨65,15⟩
noncomputable def rule3 : Owner → Rule
  | .u16 => ⟨camusNat% "$!%7w*_e(@qOM:q*JZ@p#8%gv0?ZVX^_J(gU;o=X?p^vqu_<>F+5b<y?,y4*NPYH;w]3SQfGtLc[SaB%Wx%W_5wAtcHJ<Vj0tO=#E4g7tZ6xJ>2v6iLZoB0I;6K.?MNwUkUww*;JG[Cv()R<%3[]E0298lX:V+bB3$bz!HidLc;t9hx<s=eM0^Oh46.;%Kzc4+yFqQ$@y_@|evZpVAd@Avo0_DU,X*C$.3vc*rzfrhs*T^Y_bE,>ErnQg#^;nEejE<Fj2.P@T@)&oBTV+Net2OMxqvo)Q,r>1+7wiiC?c7FoNN);s!:VpHdjB1hcEByt8GSZcF+Zpi4ChKHj^nfg[[a3=s:!cBF>UaC5PcJVsC+;|pf8y|P$3L4KWG;Oy42*TCrH=bl*x@CQ8aBZ83cRaU+XOZ>J5u+u859&;ipb>lA]Q.T^Cr|ke6=jve5NmMsf$$MK=b2fA>+lxaLtnqoJE!]16=8Sb|+NorPUUm9a)&Zo3N6f?Scq)j_1UcYv(_&g8ucv4SMW]*O!S9h#rbyH=#H,V%;OtD=?&QUD.uep<[E7",[⟨13,camusNat% "&!!)G1[wT2g.sKEgD[$edUZ+#)y19JyMA?@8_o#zpW%qnsd.L*j?44wc5dQQpUQwUtgeT44S2mh,8i_D|?jj!9;,5I$?eh|J_oY9JijhuXp?rnaGho*c5Y2%p:9dD0,eO[)q,$,VHH=H[ZYJ*aU!mbR.s=S(:GGM3%3lu#feXf3A*9kP=#f5n*vFtKsv#Wz,!4b]c*aSqfDVbwZt@O5+;JbE0HH>IK8B0ey)+qiFtY>[U%bPty*N.J;eVzm8o7.*Rr@R^;MY)MmJdwNXO)xV7e+fj;>L,qr1AOGXK?m@1oMq4rDX61QbLH!YMckS*9eWdX@;m7i|bF!#8ilUXf>^%ri65<*8nVw$!kmRB65MQ1]cyxmQnj0qN!U3I;ex?(E$_TwFL8QDoo1$Q@Y]2TWYBePQNF<IBi<,%z8cqHg%O77)xbov?n;;OZ%pm[44|6H67xn]|eqsNBz$ULpikP6I7h0)b)W7e#1xVbZHY^Y^X+ru;RF%6IF:y=k_B,<+f>o1?KiukRJj^(t&P]Wo0370dkw2YYvy&8<5:<3||[z[Q:]cm4|2G"⟩,
    ⟨269,camusNat% "(!!!5x03JI=*]h+7(_p&DBw8aGQ*X,ViNoQF;o.hRjni1xgBUFQaz=gQ<ODytsjf2?s&N)J?]r!^%u?mQanuLP8h3;D+&I(nE>wipk<n2Z:#c!wGWg_3EdIlwZdSF+t):cMqtO@Rsr64vqR&KCg&&9(_5;WcKCAiNU$dYbJV7EJP,4@,tvlr38Wp3)eRpA>PNwe.<v9aMF.CF,Nrt;Fw+u_ZC>T_a#Sk3IMfJP=d02?_a6%vY&Ip[^YIFWOcUz0_A@pl%Zg=:$=RWz=d#wpNW:94xZ$>3PY;ZlOA|Q:FRe*1G!9oM<EhKWXh^9Pe=zBjbQd?_[SqcrDLH=k$+>BL]g:3Lp#r;Pr(;S2,@Og?>>tMV1fv2O#?n=dBPnJ!:?OAxMl!dO0_=0J4B|b0A3|_3&=%Y(3J@C9XN+N@7@ACWQvXY<B^Vts5hUAHEU3jNqj2TNbDlPD]$Zxwb3,fPS)EOR!%14S1+(5wqQvg3OIE+X>hX^nBqxFl?Cu9ulpiEGL6%,a$DishIcm,$c<vOIT(QvNqs]?sp2y4EmH|AJOd^rbU:*[fI"⟩]⟩
  | .u32 => ⟨camusNat% "(!!!(]UDDW>Jaaz:giCi6TCrr7YiWEFy$rC.DUiFR;d&LOg=,Kdxy]%!(>Nx;B$j&_AypW!t1w;FN8O7NgC,m*V06Q%pa>S%md<%,u>q>:Xd%Vhhp.q_gpMTT0>03TosUOTPwJih&$M9MeK3ghks)stv:AV70&=N$c]T=C%ews4tG9tVkF7nS:+*zU!XK)C!isa4u[KODbF]W@%?rIkDdTaK4L?gMT7Lim^L1L%h>@%K[9FXvMXr!4TZlsVkHVBiLH>A76#536j0L7iJ#SYL@:=vUG&l,sw?yVq]+$pH#wek:?$7%k.R]]NI6lg86u_CP+E;]k%|JFoXd]vgKu=#Y]nFET1q02ca1bL$n>n<&>0fJ5*Xyz!N=sR*wT1Ic@0T!J.)NoCS&e5>j3a?234bf80+EFH+ivFJ;Pv*<si.ME7Kb1)kx?T!_cG^uddpMBG%+?KS<4!GZlhfS8!=EA$L[xVM<BR%INb>3dNetAoqi;igM0$%KBCF:tjyWV0s=)_4KcJM)T%f<x1XOjheaSkC!L9nkwgH)%TS3D)QbW0Syru8lZnl8",[⟨13,camusNat% "*!!!!#R*A&yI|m^ID%T4h:+;=D93**&ehB^^@n@9B)f8a9kO6<d<;7;W2b*Dd1PZN]E!vX|iK2IQahF?ZRP+UCV)Nx>Z>;W50bX9ZHF:MW01|d[BU>mkrLh<u*Sf_FoT|+)iepIwN<%IfW<W=.[Hfl>C?>D995MJm?dUTDMK1),pmdXY#Ro[ry&%_Cu5u]&jSBPw@Sy.?Kl%3?m:7v%uo3Llu&f]0f0>9QT?=)VDQb)#t:Pq;?h5WrHIfV:cH>*@)P:DonEef8j)cS,Grn)^NETk]x@<.*#^En![O$=gnX)S[Ean2]:0vtj^|MHzYus>QE|t3kJYA|6no.PT>]NJh^.Sx?#JH)W%Q#w$S7Dv)G]1amcwAJ6x%j&dlDI+1c28Asu&]zKWnR2huQbbyF=P2,oq@7l<JRN(.6cFw.L2aEs]*k|K+#l5#=VaLKtz_V[fjq?EZL(O*)d:mZKw0c$>dD$+XHcYM*A%&c_AYZSYJ9DrS%T<xu^NCoT7_y%z.7UkF;MBeBwn,jw9%uM$$Rf_UYUAcu,d7H+sQx,z,k]P>TYDq?*R0H#rnt"⟩,
    ⟨269,camusNat% "!(E]|<>r@>IbDow>>f>]vV4jF4*[0|q3$*rQb1MY_THT|SZvL6GuM;u5?Mv$PMkq;<Oxr9lCeOv_]EU]O96<HY[P7[r*k5;mB1ym1kMxXgI7v>f,woUycb4CPkaMQKm0L^Jc,#Lai##W_kmHNux%xVJwvOu1TiP,CV.<Xpe&xi5QR[pv)]<IfA&nz*ISsYaXv*(_2m|>r#z+7r&s?&BszZ$<(bu@]$qBWqvoC@*AP2tR<tXi#jDD8pq_LD@wP2TG+Udu^s@G=Or>CUKIoLjX_!lvzjDH^x_Tl9ROqm|#A[]y#8INVNx3cbDi0ptRrusq7mUS7pGP]1WM^lGHeA7_6,UQW>hrN%;c55rtaX=@0uM5GYrsP:=Zrw]i<nsPGbD(>0:CY.qLynEfg+)lftO:?zTed;Rf<|BZV>SDB00&|]>du4f1$esRjuqvPU)XvD4Y)h(Aueqh_<TFhcyZF]n6ULl#txUtjF9D7^K+0?50KKx72MhYZ]b6k!OS@p#|*V|&LypI*iCBkPE[9MN9y2qpZb?xcOYA|kez2|EKDvOP<=m]bsRYu"⟩]⟩
  | .u64 => ⟨camusNat% "!,JxfL,,As5S:hrNY]x;<Phcs.OG:eGxb9iC?yA*ACBO^RF#F7g%NL[J@tTyl,ZyFY9qVa^4I%ZC;=nje8w+X@!ix4qScIFNZ)3G)R=uZr3>8+wK?D9mdl1@]6g>i:ia#p6aW4ZqxTcMf,h>TUHalDqDaVI5y1);9jy6p,K]%3;aUU(H]PplAc,CAZPGCttH^CQuZ8yP%IzoXS60gy;bXWW.*hx0j0Omp=GQ0bfe6.<CTzS]DIrMi#[WP(m]$P4%q)ISrGbh!,j4Ps|P),]F.>zJ4lFi!DgrHfY^sqA5xYwz3a09D.Jgm59E8,A;R)afo4DYL.1]7fxj8TOs&i0<yY%y##CpQT7dlQ4bBAkfbo@J6=@uczvYJdZ5Vdn[08K.U39|#9=I9igs>a%;1uM+infF0p3QkI+<aGb^Ps2Ck%VW6fD2I&zCBb6xHcE3C^k*@(zT<r.UaQNn]^nJfGbWjXK)@im1o12$LbxZZ<1>jeh9]IOpP(u!yOjtt9Uu(g,ONoA_OF1]IjQx!N8WB5LH&1z92x9[b3gA<CS83WA1:Ii:(%RgG",[⟨13,camusNat% "%!!Ctjh@lY#8bReNm)d:Lex,r.>K%kFI@,9f<Z2abA5q#.C<lJa:2w*m;9|J>w9wTOI4%u88vf@0&<WqXbIpv2d9FD3s>Ctee^6=?^RmRjnzqs|2eH*7[56wSD%^4B1WGcFxN;natg%(zDAG+N!(nc54O%6uZ(Pzs9e@.Me%Qoo,5SXP#!SByVT.SYLUz#vj9|$;s)tn)3QnJo=@(C+uHyqNG>+$?s[)WKLJH*2M$(JuaskoSlS^!a]:Q(8X^7M8PdI(J^#Skc!Gg+*fWX@K5RmKF#=SXO,EPV&0j5fnI=DSL<L[#<T4k*<uCJTzc(FVT.VY+<nZPNhgr6uQak@HrNuqZ+nIvjhX7MaH&ULzg[.ZVV:QdoR385Y3Fr[h#BPrJVngP4?R8=%C;DoV2%De7K3)$g5K?]qaPqWm>kmhmF)(]@M7&BdgHkZp45pJ)1vJb3Als*:8mbUtI&VDFyJV3g>A[.5xX#9,eZ]aLUA*NVyd=Nq#B@1|c.x^6L9[^&iUXw;I4NC<R+mm(moFTwUn:r%MLXA]#12Xxi_BuAx6mCZn@Z)Mk6K?qr"⟩,
    ⟨269,camusNat% "&!!#lEjFpa*5nXqe=L,RL2<t*?:wVP6w5Ahvj$mH^kHa_dt*]5q$y!Nctgc=GP5P4Q=*1?Q_xo;v?+jBuvzD#XN+g=8J:0)c%&w97DgI+)(Ds$I_PX6f8N>cMnLMC1a3Y4+.cXTV=l[zVu])_Ka8Hze2$Z@fQjev<IbLrlF5?[+DbU?kqiWa8f6miN,_=?^,bD@NuB*&N+Gu[Pl1VW|(BR!ZI,z.1ut#RTlItqzW;F<9#w2csj6hrtNb>=490>Q($ael[Q6tm@HtURJ^F9kC5R9&=_!r6p0Ta%G*H2o3Txrva[Ha&wa!L?P&EGZ@Zazif([Tn^P>&8*1Z<XRIE=8*60Cgky.5$eSssLK.>=!y#NhRj2Ns24gtrJ>^ib5rhA2unu1]]ag(ywxWTfT%slTW&wYwZB4haP_F|Y;nW$YN_c$[4v?n$D|PCU)xGhB96iMcQVP?df&E%;dwEx]+4u&x$.NO9N<md*IIGWI*=7Q|6?*=7=jB<Cdf<Q32>*w;2Bh:vEjtEsC_aC[@_kI&!gN$9&%]%>H3*MQogs^v1:.HmC7UA&hkjG|R0"⟩]⟩

theorem match3 (u : Owner) :
    fits band3.scale 84 (band3.sample .weak u) (rule3 u) := by
  cases u <;> decide +kernel

end AggregateMoment.Weak
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateMoment.Weak
open A156.C4
open AggregateKernel AggregateShift

noncomputable def schedule : List Scheme :=
  [⟨band0,rule0⟩,⟨band1,rule1⟩,⟨band2,rule2⟩,⟨band3,rule3⟩]

theorem schedule_valid : ∀ d ∈ schedule, d.validFor .weak := by
  intro d hd
  simp only [schedule,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel,fun u => ⟨76,match0 u⟩⟩
  · exact ⟨by decide +kernel,fun u => ⟨76,match1 u⟩⟩
  · exact ⟨by decide +kernel,fun u => ⟨82,match2 u⟩⟩
  · exact ⟨by decide +kernel,fun u => ⟨84,match3 u⟩⟩

theorem covers : schedule.flatMap (fun d => d.band.indices) = List.range 80 := by decide +kernel

theorem quadrature {f : CostLaw} {p : Model} (h : Applies schedule f p) :
    charge .weak (padded f) ≤ payment schedule .weak p :=
  calculate schedule_valid covers h
end AggregateMoment.Weak
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 5000

noncomputable section
namespace AggregateMoment.Strong
open A156.C4

noncomputable def band0 : Band := ⟨0,36⟩
noncomputable def rule0 : Owner → Rule
  | .u16 => ⟨camusNat% "#!CYgn;wHaHFKF6KV9|b7TR,j>UtIfH7JqkYt#&E+QRSo)@s8ti?dR^)r]t!aHvkQ6#Q7pxb<pJ8K13YqZ2#F[bg@(<h$+LYEcSDM_<!&Bqr[kaT9>XGlR.U>_MUrCEKWVpAI(tOj8L.rL_9VXKf_<GphtVc,oZk>5qIdZHM=!c>g#?73dZYM%L)B0K&3@no$>zBb0)i4m55O#>.meL]erf[%a#1,4t2+AgQ%=i=XDZ+tHdZFk^L>N)Kw3^D_+?,89^r:=kn<v;HXUHwGle@arTz080_,Ae4KXQp)z%0w&bgxSs.hIk1=559;_C[2wf[bBlQ@#D#LGDAZmbRGo1D*#Rq&QZ3N_3fuX9]s:u_<OqoYeF@?zuIQPQN$dwh]:]hQ9sV[CW$(GTk3[qbFs2EP2@yOZcKFwk@P%t#>NfnbU10$;Df*ot1tZLzoPHy]py0$:BTu_R[A,6jBROOd&v#5!z_#sanxKGXud+S97xP7(,]|uQoRWZil^Xm$03%LNhwc[#4I?f6^45Kdop+]hK*I1.Xc!KE9sp3q0T_(SCst:kF&F+6M3vDtW6IUOv",[⟨475,camusNat% "$!*B%zOUTb;W$FTdNd=NrAPx.nMO)(cfSBRb:x](xG&y<]:qAdtfPU1w20*?SobT?k38a._QX$.7[?ggVH9AL!9*l&de3@z?LX*GCC:l4Ek0!qL0vyQ%;<4)d#uOC?3)u[u9|,eHhx(KqP)Y_<^3>N0]7I[Yxw*iN^u3a^B*o&1?cGUObp9&ka_O[6]uJLMBlB3K&]fM[c)3yTc416s@,)gbpX9LdlAm51H6mgir%>w@ISuEX=$S!,kF9<JqE6=rG7$AD7e5p(&8:V.<EEXm)&:QFFl)itko$T%xYX#xOLqm%FBz0%m1LzFn7XTV=O[AS;mbN<RD++_)cVhYd;2c#@1(i2:0<__+qX&9=0i,B2ZMlTVZ0lE?lxp;3J[j)G_FGw*f]sSuXlA2=GrU04rVrdH7nI7uwePz;NvTKf*E[)AZ(TQHU;7q?R.2Jk:6X9#r7%&7$x5#2w79Rv8%R[9I4It5<Cop1jviXOBnHRMDVRVpj[Q|@0pG6T(k#,Sx?|wU?:EUE;+T3N2^W%vP(9mmfeh]MS4ZP#!T9|MVq:)oHRLLe,mIL71pr.[62wqmOc#6"⟩,
    ⟨1071,camusNat% "%!!xjHIl_.lC40]6Rx5SiD;!a&Yz#I#K($!_m5wa=1]ErLWH=TnU[060$<B:Ueucb9e4#!U2jw4ERmv],?6;Wqryhn>.s[|956:P9IIHTq^>yZ4h4M1GfJKQ95>FHt0zAG+oD_JjOgh]]M^SoR[lo7Qlo!T+V>L!b(ISd8EiJvUE!pJzcK$veZHHR2;WU,w_tsz>Zc(IkUsWdh[tH767yX.]Q7kHYJqETe>9K0*8d44N@P*5loDzvAV+1eUi0%G$xJ9gfj1[1al*azz?aC4tN#;d.cNlP6]>WQ=%LqVqPsk56_3UJVc>28F41uek8l(Q[>na<[p<Xk$]6+J>Tp*aT;^HHv3;]g5acs68eqUgXL&7EgkMd5TaL>Ui<@)Xlp+(;mT(]1fT4tpu.gXdT.MaR*e*!sCET%V5;sj5h<#yGR$fEt,Id+,EHIW[T>KF0aqo,FE&gM#4gI|)5Xtg;mfxf$^gSx&gt1=A7DuQH1bA1feX8J!TU<YdO=3l,%@_T^$,u:Ghp@x*%7EEIYCwGp|fx^N%pOhTA2Q5UKdti[,r|Oc;*@&WuK_1=q^3|LWmdsKo"⟩,
    ⟨1680,camusNat% "&!!#N<EnLrnD]e|7]TK[s4[Zg%:f=@$l!i<Xl;qdwF8boDlkmX[)QOJo>?$!_>.W2M&SzA;.5l_Cc?X2REr.8zMTRjK$Ca&BL4cM*lGwKXWI05;:znkrL|qwovm;b#3#n,<db?xx(WL=cZaD(7fHQ^<.i:cswuQ@<c>5JN7i#]Jsly)6uuyv6FmScy@n;5v!=kW.6mGyl)+8Ea%lzr<Uq#25=C4^?G>bv4^;m]Zh,>T93[GAH>8m*:R7gIz5myK+]&R=C_6q!x5xRe8^jvxeh#gYU4&+V1H*R0&0AIIl$o5oT+X!a__[c1WF2X|X>hS4*E$([23(!L=j4XDKFkZHO_GWuprHOAPXmNechdfMYr,E)Wy+!q?(=[v]a4+5S$t)W1+d612l|PEGo+jQX+EoJ%<DznzJL|cQF[7H$XCw))$*:9K1lob|je^#Taf6AUZDQE5MzH%pp6d!4?_rXN+LsALIE@_G_Nh@l1lOOQNaSA|:npUQptE3^>3e0?.d&F?0;gwNaynEd1AS4LMwU<g]h%p3jWcB$19E^qZ?AuqQatlReF9:Xp(URGw>JT0gh6(d"⟩,
    ⟨2353,camusNat% ")!!!!6WV+uo$x#@iXjPJ;qt%wX%a9#_56<4iJ[#7esSudN]r&I,Dn|3l+GCaak<WSb3&%]a&xvguG^;8%OqHN?%s6?B7L%Zvs8MOA)OYjz_?qtOOclG(.!_Jbk+kigHLCJe5WbiqJ!isx<%m:lj]2X5=i8.Yl_(q2ij|P&ZLy6DYkEEyh(61t3c|1s7p)K|D2hQ2]tLHv!gBXZw]Rmyj]v.?SOMi7))(|DiC1(vG*5)7tWPhKX8g.>X1.+<m=1oy^m_Hr9G#2nV.udDg(OX?k5inj4DBe(9rR8Xi:RC?<)e[JO^EkZ?809uVD@tMJ^wAT]ejL=Z,K:jQCT^>e9G$am0YVL^1YoLrBzokRgTCHxi&:fp[(+j(=@NZv0%KLUBA(+(IisL(1&2q%;QnP@.ByYESYer6N:$;ZrfXlMiE6nA;QpGEK_U>Bs17M?!..l8%%nDwRl9B_d%pX]nHcKmx$B[((5R:*T7^Sa5PZ:B7|>5_U*n5P]uc,facoAJp5cXHw6YgWh>R)X<kA8Ki,<w^EC=dH9#5vA=C)>g@z%JPCh###!Z!4Z3]W_;KmIMaJ&9<"⟩]⟩
  | .u32 => ⟨camusNat% "*!!!!$P.(riSzid6l9ZsPXHU<so3Mur6_0?*1lKtk!+<E_<w1c2h):b,#;CKa<u6dxlY)(2@o4ZZF_|@vjt=58e9(=jo!2B&T)JM)dtgo%VNrP7^rRMZKfqALS)+fCm)oQlmYW>N?$iQv(mqOE:g6q$)3Ukd#FH2m3mV.Ese].gku>?4]*L<r+2*1@Ygh7Cj(J+>9Dxp)Th,KNgS#<Mil^sXR%V|1.WJR]Y1V*[MJO(?NHuYD<pvt_aibWk]&.[HadqC*5Z;9%J8M7542$DWaqO@IWj8x!EMUNwD^#r4Gm>>BBF4jdidP0wwl6!xS2YAIt9[w*p&iCYiId#g[hStU1L?VIsDcF(X)(UNJm,FHo(Fh6GGa@[bmg*(,F56=nYL_CrWj=#cWas8nHuT35&3ZW@;[7F;D^5[>!bx4VLU1?N)2_7N?;fPY1!2ff^oI*[uV6)[<CbsQazrH,+yjnoU]^vJ1sbbPC|hdTqb|pO19T$gaCo|@k=0$>H:+^u9utZIL:^bP$^8(:[HBcp$*HVkbm$?^?=,e]V#?CuUls@,pHq_@Nj>pM!!S$@tU&1Vjjcg",[⟨475,camusNat% "#!Lk30#LgE#80P#SNz](9j2hdU6|zP7G,(5*<]kD=vV*x%_7CtG;,DtnZ0JJLZYanUmVA![XYc!#)T$PNe0d)6$E1xo@LJc6hOLZVQ*9gB6X$=P<$;nYBtTjb**;_OKr6Vb9i.P(ZObSsHQ|TOav8]p(b5v7o8*U6:T.$X@KW9!cbJliKkCF$Jt!$?t038O@aKhXx?>Bz6j%Ij3^rQz<7&d8hj;c1Pp0BO>[kAJ$H[_gpCa]8Y,,C9L]|oso$i|5LhtI&Sq;%oM45d:T4+Yr5vgSlhg45.QEE6CGq]l5WFaz[F|J%[d4t0YvRi%h34vYFuaGRo54sSsv7S7ETdp!iVHV.I_=?^+aju477Lu#pv3^Gh3>2hreut0;YD4nuEMb&|GlYns7o!w8RVg9aqV,Z%COVp9Yvhf]Laaack.%K6i,fN[M2n[8%e05u?Po11F|uRUOvuD(VJu%G<MXtFbx.LpJPVPj$V]5do!nSboMT*_cfrm2Tj1mkY%a?w@XGQlg?HX,W@79eUM2jAv>jZ1)twqw5;HGH?v^:T59RPavbr?#QtUH[x@JgJsqvBEnNeuc"⟩,
    ⟨1071,camusNat% "$!6!OLb9a,:[cLpDQ@N:y<v>wO<zZF,I[3<oq371PU8J2l[M=JJY#G4L]X|CoVcAjNt1vC#MgjBJ84OTr>[ofX@T,;fgnO;Y(mJ#slK4<$_LL0kVV:_3dbtv*=9Fj=c9X:N2)stGQz1TS&QRO%+I(C|>D)!c=6QtChJf!BI5Ir]M)vhz2Hkg4elI8v%RF$t$FSX38@UTc:&HYJI(.]][fUs1TvL;_moqV(gz^($MH,d3LhFD%EmiCUQY&Ty!:7G60[3[e@qe<1#%&d2?5]QFZLI10a?JSma%G^WT[&p@Q;=f#cF&,%C[!s[:,EouGIgZxqqncpjoAG%Y<?9.?fiuzR9%3Sm^!sE63Kte.aSqf.smP=:d=_U,B&D>5CxW|0eW[5,XQwe6l^^C.lZIL,tuu)9TXkZA4G0<T!xmb,=pV7b1073_1*3P*27o$_6_XrZ^J[S7^1X<4>yatK%Dd5l6!9UbN%pw8IkZ4MUhpW_aBrGR87cCAA*:tf<OsFsgQZocdYdKZqtbNbi0OyT*Nl%]I)M%A4Ff.M<o(m$WFD6<0zOj($HVBN_UB%g0>I2[y@nq"⟩,
    ⟨1680,camusNat% "%!!tw!abh_tVv_XhO!#80S0l4cccBF1(sEwih(tSleq>V%5F<%h2mR+fPXxH)Odk,3[VA[^JpFhDDaF]H8^GRSiHZtgn6$.1+wjC4jpoEKdFEL+G?V6M6]qACilCM6WR!|d4?;U*Q__b8Eo=n=7?j?;HPJk|GkoW6OQNTl64wCOi,:V65gV.P53CArJ]Aw^03Ztk+zOtMGLWf&[[v*a>0:a1T7D3&kkJ90c;gqucQhgPRfT%!LdK&sP=;>e%1X6nB>ZC5BEv=sUc(I%Rv6N3@,Ekh4g[VHLX[<!$[OTGgomB92+Wb$mng|@C;F]2qL$tuAoe&YeiI]LIlF8JQklh?$i2;hjRJJKCeT1bP#9X*Dc9hlYlq%Q)(B!)!4ayG?J12.LRTKy[x9;*mJNMpdwyB(4T:#]b=T81)p6;P&ntEN+vM$O2x^u60?<!2!7=v+p.JceD3i?C&aA?y.x+sjT.xft79?0I;!xBf&@qnh>z!Ua0eV)jIs@^RnQch0y!cNcR:i)Q.3iS$_o,&S0&^6rup*97(hiq$3L1l.x.sI5vi=N>0;HKp8Oj8]0_KuZgrgk="⟩,
    ⟨2353,camusNat% "(!!!J]A4Fg#V*YHb_n9mQD+gpu0HqC=2i!_)u&twK1%|kDToY0%tz;R$i&Vp;N9E_Z73IwB7hDzN^d;<*8wry>#)nG3jN|YD[2NTt).2T&s*i?],,myYXZTg17+Z(5&q:b6pnrz:(Sfxp[HT,:[><tBj(krP7n|H4Z?lb+uuUoC@+vJ4L>HYNnSW%VRcK.Z=)5@a7WY<^3[n|A&P?6&d&lan[HXEUx[+KXgf8>(B4j?_j^GpoEoh&t;xNnuO8FPplc[l[Cnbm73bx1uaex(S)FM4uMt4dWvSuu3*HcTG<iJvXh,XV<J77Ph7Ztn]fakDNbhI2v_E.[YtXGg@?I25Cce<ww+|dZP4iL1]P^Lup9>OT9D71#W>?Q*%f>R^8WZS,?UNHxyK7x2pRC]MefAt<==S1z_b?#]b(<9aT7?,,9)^>$es5xCH!eRYyCZ|n$axz[?>MCK8C!Y_[q_i$=t;Dx*a#+P|wSTaPONSu,.6Ntn<,#7n6E7&Ks<XhP:NaC7THJJKQlHns2nzFFsD:3YEgF:G$z9JJOx<xnM|@g@bH2E@&IZZG%j2HV<xZhqZ]b4m"⟩]⟩
  | .u64 => ⟨camusNat% "(!!!65%Pv;d,!6md.)P1ALE0kM_4Jr.XF9S#%>.dUpFyB[CXqO*OfID=aT%KrC>oJPwet07KIp7*YuEHwQVi+LcAHi4KxQWmE|f;()tK122rL6pc*4K)1U=tS@C;k_Btf!6_Du[=kAA[DbO1vS=VZ9b;pH:|73WV=S)knHTp^ZU%zh<hD@ZGafbx(BY&?5a<&oCug5F5bb.>)sKoTda3E0gWG9WUGXl5J!Hoj)[5MnBeF<0=r!@S(.E]la1NQN5H[;LWEvZebF[xShOY5F;lJS]!AAw]Q<X7oaAOarTjjIeHB0Q!881B|Clm:i6#?7&d@Vd3+p>gD05V@cS6@x?hdinPW>4DGtE[TNyqh&1,cF3W=s8_NxHnekb*OM4<T7HtFC031US#s*QlPkulKCJC+@CX4uoVeD)dmTs%><T#33wNv10=y;I5Cj53Q>k0A)DD7MP&$nvs4Z!<2*DNFLilRqACf6odwML=eUVMv9PpC&0,*e=Sho05?DI6@[v7!5l$K5*ostS>pMKFkKdwM+]hH7.b$Ar,>7QY3g++Nb|r!W:]_*0cMg(TF<uY|O64Jq[2",[⟨475,camusNat% "#$Y:<26n>2AZwpa5#W;e8wyP[fe.oxL%;++t?qKA<cwY6s39AB6f^lxG4O)d9WP|Uf^00W8!8]ppU$2YJ&h;R3Yc1dO^8KyDc_Wt]qCE%yGUg$Pfv(N<MPP$o0Oa?UV@So$u9=I&L0@LhkD4pj@,@@N?JZiAhTCru#A3R79VFJIdk&ZP4E*:25kwfkjBlUpHR(qT3;zI]&6QYa@Rd)k.+RJld%Kvs^g47S*02|v;m;>b(tVYEg[dcpCx8o%C]jCyRF_>Vl2@w[&8Y+%N_:6AYi&=iG]?$OU1|U3t9eg:vNf*0KQvvV6Ojkly9u+$>b[hn+87JnDo5Z#%rzP.XW=xo&;OrqnOa+mM9l5$WM83:kNbU[:4NEbXcylW,vqS_MDWAh4A]nOBlH9*FoPxst]6]<[97&hSuIPIAbE$sY4ZUUU%YckL6WFk=wszI;;,oux3@pMw6dTV*nyW(IWI<%>p|gj026Ad9cisp7vOMh=Sa]W^bvzM!+snSdmBby_5D42>$|f^)zBV]8$_mdJ?F@Pd<1t#Ty7VF;>HC<+HWhASk?GEeK?;0TqC@kD6kbE%L$Zq"⟩,
    ⟨1071,camusNat% "#%R,lsP_uqmdLefADl!njmxc070eK!MGG_1Q6&=$4(<Lrm,L&9frjxhR8Ai<70xKn0>+.EnTzc4Iid3oBJbiO|r$kY>>.;a%!kOVd_*l%q8gEl]>^EQ]MM42duMmX]]kooIv2F0eV<oH:is%!(u(#i4NQcqwCEc8#D:U;4R[[a>B:Dodfh*cwmVJj%!9rWncG%_l4sEYl3aj2&M5w|8L.d1bv!CxXucy<9KrCA&LwXY?TQ$yx<^T[BCE_,6aqgl5o42A7AI8Ck%Vd#^R!6F.d@eE)SLI=^22OLjiv@6*SH0%%.Q9.apFNVEF;&!Qgc+F(uAp)8Lbc62sDL@6r=sy29WM8lgi1v*dJIW3lGekQjnkKl(GP2lW*#|@TIcS0,=yy+Lq(W!qV_[Ix9e8xv+@Io;z,e5b2:w!w%>@v(x|f=S<fSGr|OR>Z4L,>RBc)U!TXp(cyj406]l|j_r<lW@l8dXDzTevU^f*]:BF*&<uI5mW!rV=BaTl5O=V+|BPm|AHJ!j6aq]Pj#wf7Xf$N6r4Gey9:(:|vg5x,@mC+p!#;^Uy.qQ%,3]%%Wg&r(<vq3ps"⟩,
    ⟨1680,camusNat% "#!UKa5oo3!V!o^TrwzfrcQ946iM;$9HWvi_8Xi$vG8MV||m*sERs_jl[F4%LMf<R&#LMIH%oix<5K+bAbt1J$G8d:DJ7=f.OH%7gkN3)=5>2^*bjObgM16n]Rk$D;v6%SNOfYoU!C]$$^aTBYET(K#6&1D])P=m3A1o=^HuFdZ2gJG=.;Fa4oT6o@xXJHwKTv]ZTxf.1*92ix3k,iO$seD#|THa=Zt27uox>mV[r(|jt650oPEnPi)T|ZAXx.[[oHXLNhiQ@PYo^Pi4G*J3*BG7Gx]jy.F_Cnsi7f[1Naj$[Q[)dabC*845Kyz%jT<RJ5.^g&17|_&6ZvB0=WuT=[8INDzpHlFN#Jvqe>7X>jJom|w&B$^IKwXwwCAI)RZ!spg@Xb?<_gXp^8)ia0:bhIWBd3tQoZE<b$G,MTx_+:|t|Nd?#:T*[1d28KNN(H<DJ*11c;J(f+>L6aN>p=j=0yq2>6w*.8!55WXy<kCIo#$d+PeJntHwoc.,pf9[0_;gN66S7:adMfZELBq_=GxH;uXcr!bj4uVx7m|feJ=htc_!)93)PJdm]:g5e9ok0fKyT"⟩,
    ⟨2353,camusNat% "%!!wF%lm6qy*I)>*FC,hVlDw&FF[%i<%2bX:?YQzpYFz?HfmS0zNgF|GETUSBReIX,f7cf?j97[CxAE=dJP)yph*lSaE@U07[*HA?Daoa@l06+S@gc;b7SW@Ksr3ta1tgwJhh6qm@U)Po[Wzh))$*GM@.R2<ll>g*GdG7?lzb2J[rnEB8x=E!rvV,sUaM*GYw$uLmG$S.gtfveQN7TW(b3Kv*QdBwgn+imB7Xnz!Ja;&)jY0BBJ0u%kckPWc8Zxs7RiRX1ejpwc*;$Xlw,bmTM=:QPv+7b.ALlrXKd#Wm]zVb73r$aW<[XZ0>;@?5iWTwd_ZPvA%9yvgLvIU[mA|5TAR;;v;mehrzqA>w28B^<L7r0v4Vmt+6=ppvrq^wHYzAjZLwPCaG<vb1[.YeR7K75QhE^gwkEq@I#B6.GY%eNmw1gtbBT$(LrOQZB!BYl+*Hh94Ep&m%0@nAERJ5Iqf9?)E|%v9PAA#bS3]XQ.,G#tU;LQ50XXF(.(>tYR,wihJ.vDRX89G@sB5e?ignXB3UCTuRY2]<0!&xikOe1hoT6Db5JQz[6@n0bQV!Faq(b_3"⟩]⟩

theorem match0 (u : Owner) :
    fits band0.scale 76 (band0.sample .strong u) (rule0 u) := by
  cases u <;> decide +kernel

noncomputable def band1 : Band := ⟨36,15⟩
noncomputable def rule1 : Owner → Rule
  | .u16 => ⟨camusNat% "#!Q&RG;v[T]EV1OCy3[R@ZnN=yU+#<5v<c=Ll.HTeikZZ)+K%>)J+2mOQ0za!srlV[M:TWv0EYO]QR.=w2tMYt8f(<oY*R05R!i2:@9y.<ZH?xy__1q6U%V&q&s3$2]1M1#A@J6OD4I:fVY*RQdYYj*EzHi?Fm.P+&Vo*bo<jA[@HG*VOtOR?OV]I5[S9hqO.>Ff]z<|:Nj@CndsDopc?9tVng<pBlX*X<:jbC5r4G6@6iL8RYHHMp3FlC#Y:2jR,FTs.:DNpn[t^opZovWtvK>=9F9)Vy>)PM.Sz?PX$ya@px9hB)f_S*13b^tybGH6GckAOV6m%pK+5DAVlkWUMu>B0pUWYs$k#h@Ii@m(=o_J!=m1KCkx%*dGGygIaZWnhnMmhXK_K!M.UmQZQEEwT^T>Y^=w**g#:9Kvrhu|9e$X.!1^K,NAKZ>Z$>_A5k8BO!@HI6WQGbxvW+.IpgE,|a]5mprg%mMFZu+rj+M)]5^=.KE.K8M#=Cv?|t:P+M^]GlkS!5wvbo*$DGCDp:i@cb;.#e(gGP2Gf2DAkxx4rKDxtGzCbj6f5a",[⟨24,camusNat% "$!$Ya(QD5dN0#kkgW9Ph8llzo^jZR0#Ll;IcgbL;Vpy5VR_9KO8s##lg7Ii3JqB??)@6y_;3lQl+lJt0|#ul:^YPG4aY8t5#X<NpKo&)H_#E4IwI4[.x](a(i^G^:EgfRA_ZnTvLONI+^N=^;6.wxDidCVaiL$?*^f*(kVVNVgef]UsF>83,9v&12#)UC(zHL!#H1N99|9OH1M$Fqm*&@B2#Mb!.,k07Q_e[ycG%FeBoV;u5EZqsiVq$S!p$?d9rx*6uagHuZAR5PR4Zt?XK:SSQ%DGFyxvV2bh%|d3O=5M;LFA)rc,[l8R[3d1V7UU6mWL)FU#=VVew]@IsODkDaP(G#T>A&0?dYpiIh#3I5Py?@:S2M4od);yHUUO3kXwp<vo;eahN_#!?6E)6>m=29JJSxn?a$eeLIYf?6F)]4jo4+LR:vA+9UuiKjI;PFfTG(alf9wL#B]Q*PTV.g@[kw+,mU^ap?%$_9I@,&nLP&oP,@$HQRvYUZ]QR^6NdjoY5UWLMuIBiRH(qmnNyVnX5=ESRt(6:;j*7tu@;]n5jLK|tGxd|xH]14IRZ:8w"⟩,
    ⟨305,camusNat% "%!!2<^Hv>zGgyf(66p<(.LAiB^uZsNyKM1E3]7^$d+hws:h9%[|RGzbOe1taR!K$rRXCYx(4KVvq=gS,(jsaD&^!ZlCbFiSshoEaw+LY=dik8C7N#@vQ;*7p%jzD>Usx!]<eN)zlB4@Zb^w,eq+APP!f*$+#(VVQ]+FjV5TZdjgf0$xm5u+^,oIdbGRpFuE#Bph7_:2=_#J^Y;ZsLw7s*QM)ZfaHyfC2qx,O@Zfj4X*%5,oLHJM;Rt)%IATJdzjFczgpNQMAt|22Ktm0G66nB<xUMs@>Jn,zf4$6P[y)]yGh%0zHg]u^mNPdH$k5t<P;W=kw]clAN+[>Mi)7Rf^;A)=_M!cCdkE=j.8K;7b9$nV,FF_qYIFvV#+hGtKIn4AESV*aF9Du)[kuDP;[XUO)]kxL$!dv+v+%9d=VgxsW=P^#>Q9cWDs^F!i_JwB7oeWF%fpXZWjn<HnaP)_Ipw7jR<i?ITQIhIQ^l7d81vD]#SE9;Xl&oU65(rNx=Keg|R>Czn&xX+nj$v#,=pl%7(?okW>=3C=rfd4jn$AN[aH58^DgKkR)0qlR1:L_5e#"⟩,
    ⟨788,camusNat% ")!!!#;1w]S@AZS4y]TPR4!j<Me?58w3[^V]srOI*of$r.j#UGu>bsmog.(u&!h6vKJIa|!uU@<)cF19ER^=0iM:C$$QSD9s6a&uHL(uwJ?ikbp*Brzx9OJ,5ie;k(0i_:1i$fYZO:RqpOY%(E@*#jutqw)at.p9e?)H([HZrfw?[9+mOXmvks5GjvD>a@8ops,hJJ3yb)bD1Cm:Lc3m>?MpwRi5Dy3>xo(Kzn)i1L=[ga0zlk!XC1>.RE7+21a8LhwQVfRJsa)<#J7|H<53f7dh!.nCTB^HA)J+<_NU@BRi|oDNNj7:?8CZjD98<DK@h|,NW[89ExfGfslkJp<sb>)[Y2VO=%B$vYTy@v5(c.)LXS_luJ,Y_Pc1J!LgzKhj:j704aFIj5bE,nK1jrJTCAG?[jC<0rUK1VKfECm%@iCLdgxCmOjW+c)z:y,@9GPN*m[RCA9#ns&btMrWfd3!SdsCHJ&E)^:o&7<GmRX4>?+%1YBch:v!15tVwL*B02s627,0sdrs%uW<A7Xff*1cR*J4HRI)qrGT4h^h[U#:VQAwFqsTmxax:e]1&*.H"⟩]⟩
  | .u32 => ⟨camusNat% ")!!!!Yo>KNtkCJQ_.sPwoy4.GFY#VwJZqs0FHi.OHaB(6&suh%WdPj=cdy)on<&bhg<QYMtLE2Se3d|Sc7q][Vy..pO(ShArQFeKp3]sNEQ8]P<svq,nFXAViKbo1xEhWx^)NUD(>6M9BkC3i.f5RR>kMzjuFX]nZqsp;j@jTfT.,E+[I,N1j^U+)cqsNp^P|bJaW:ByV;ky;|MyRg*=1uy9^:AK(d&(@gQ_2lvN;9>d%DqC1G[Xz66XY;9=Nq%[rtB<UbY@(*Cs+jlm<2bQC!@B|FW82[GI1<M!45TwZ[SU=g]#OX^0k9v:1?h)9,I#ijrHs>WQ;tly)[i)2>v:Aa|6rbdq>!lgy5^QSPVEO(RW(B7YJ)97=ZdcE%;ew++zGoOdIaUX|OTRejZ|yS_vgB#*e;[CY@AI,!6,%MwUSwql+JqPMn[B>;G_:XkieR(]P9U*$EPqEGriZB3ufrcQ44Lc^5a<CEkc1K*9T66neXe5C=Wn&iNJ|>7a^DIyTFkELANYE=c|)=+Cn*xb$o)C[|kCjS@PtiJN+J<GY.u_uSBeUu(f=s:HCLg#!?v",[⟨24,camusNat% "!;nqF4L0TjCnOM|Y%L%IP3D.Y3<l2I4q6NhKhrq|PQr7XO+6LgSqQBR*Dei==B<ZB7JMdYUiWb)4JgVBqBmUHe78uRzQm=ulKZvp@UPRLF6GQCZfan]JJtgx&>KV0ockR7U2=$((bRClZZeIR2sd;$9.Gcv_l#><iD^P$rC$7J!:1w,gllyWn:b5:eYwUe@^cpTUMKAg1X*!vs2buagXhUc1eSqur]s$YXa.(rE^lM%*7i9(zOfOPte40UHv=#smy+1r&rH7&NaCkh!ps!s7w@#>pn,yDRwm9m>&h^UvL)?2l^uh3U8TeBU%V.|mp#Ien2*Y>wLIDwgC2DqgHQ9bB?zQO9t7_xXy0Yz2l.Z0bpl+zS]p_=%Y=*Z=xucwORJ>T#,K%b3A(%%T4[uut#gxW=o@z8sx28S%eP:@NcioXS^xfZ.Vi>:zf2Xr#EsJL3Ie6?]*>d$[1OR$n(MZbYg?zC;NKN+AiK2^NU*Uu?x@97IMN9!)Z%xqF2v2si%F1|OGU=mbx^O^>NBZy%qep;BWeI0379,!(C4I+s4s=TrSJdZEE9^&r>+w4519xJv"⟩,
    ⟨305,camusNat% "#$$Nk5?E|>wP][>g&hKR?7ytYyQ[R:UlhX0!lL)FiIo7I[Q7Lcb!dmwdosmh%&g2XevnY]MkM^Tk35_Ltult35;Nm5WB2I)x,jQhvVT(Hu@IB&WsSX3f7[PSzJacj3kV*yt5D#+m7@lcOHsE2L^3z25_W[n0aZPvYt!^^q8WPk,n6pb7rA:XJ77M$k5!L<tC8k:2a9Zdgu]]+h**:H4FbLIigeszqcxyY<aZIkx<=]!0RbUd4$BG;7>qI$<wtvFwVmA[.NL5UH$qMb&r_n3wsEl(ix>:jO4^r%G#(^NP&tjuP#SdLFjTUvzH%9sWPE>HeK.>Yk0!w:Ze^!t@U_iDp>F.I4!,b,ylqpEN$o@7lf6+I6*!1Z4C9iWro%#&A%;z1Ao,vwMpUf^N#_@68Ph+7<E_IIMg@WU*puH+5(1LuJsC#3z!4!x:V1%?X[!hTK1X#1&(#fi]^p;rCrLy_S_ICJI%RFMdG;QLR)pWf#$[jQ$:[WX_@AmEa<6x:eiNy,|WBW(Yy.H)RaI58#X%^b3:U?_Ve@>*7C;^_E*d=!&UyY,K.n|nq>31lG.zzg|"⟩,
    ⟨788,camusNat% "%!!Q!z6p1yZXw_KF6&qB]U0_MaUu)NUrGN9Gl9QOe,?Xb)m!xqGlslc&A0tg*J<tmhE)MMhm;_Omy!yQ_5nN:V^8cB?u9yz7FN;Oy.pVegQNJw.;MUi+7bTT_lE#]EjLAw2>%phypFFD9j%*jBafJ>EBb5wAn,$f5bHe<f,*qP!&Gkk(sL^IJOnLf^jWKj[1$nQeMB7J&QJ7ysdtU6WtzTSfEiBi9^Ahb;R,fd[#NK,w[EJjLxUgT?4fzAie(t]9<kJtAt4vN.kB@@6b2rgM^m$rhGfqX]5+AM^UT8L2i9A]hvJnsK1(EK6hYY]wMKBAYMY!DBlez1H9XRo6c,CJ[do*k!N+35CJxDvd=x$gG>bcQodH;qY,J&!b%ylh%mc(oGLK)?E=<w9<WB8qn$:+E>Gs:YM[1v5D,$h0JRlpRMhFlh=cd+Qz?|7H1>n<Qq@=tJfeuikneiVV5[If1xgUFJqat6#aFKiJonPp(NefOvn%jPvHvE|Ux8tm@._bWhdT4&s)Wg<b.Ma*:pLCBYJdXR^t5KS_mJ^bG?H:KK107F5KoSSZyK$guxt?@g7"⟩]⟩
  | .u64 => ⟨camusNat% "%!!e$7R1|@jks@hmXM#a(8W!P@gD$.Qn+F$)i?A3GH=>aQA*&<*x^Q)?[m;C+=AkK@a4zVrMFMb>y3vPt+ecU#BNnO=rRZKzK@T61@h&7S>F4+6,PEqPh0op,bcN()BD%;J3D:7=4gQdv0?a|U440,jLEo>AxN)oIh<]Q5n3+&f3QfJ3i$|H^%m<*cmMv5FUP@o%#XNp&6VxcD28Xgw6|QU,fm$%,8L[O&NUsO60Ax4e4p[0)X[|2W)DD?,*NdJ@Ks9QUtQ1|$_foTXrAC.MQpsVLBiL*AYngBCX;pL>k8mX3bE.jWoSMr#L8nk#*mrJMwf;H=.3WK#DtqOf!56yNnT@hZ&d=d)bQv;g!!%?W8be+py,4I<b(6Tvqn)ZjM3nf9k+pqUDz(T^Zj#A$%&|I!0FlpGO2+[u#dK0d:)9zMc!p?q?XQkDiU;[Z^#R;JCIekD==xG7P@VYU&k8p|4DK@>9Vl]oazHgr&CrAYiRjcPQ!k=g?:s$zLf$dmsU^j7d:D86ECsnvp%DSa]>WFY2R7$+:hgLqGT4!1:7]Y^j7xPYxG]W@dCRvMl+FYa",[⟨24,camusNat% ")!!!$IlcxmULUASyaX[ttZC2Dj)0XOMo8E8Do|]4htK!l)m0(Nx__lG[EwXg[+X%;RGo<z7tQq6)gShnjmgcF]3w8BH@;Vy[.rIrQ5T3j;)lv=uXM!KMxB8C_H6ErXew31^MjntKlimQEwZGkbnn2BX<jgrXq*l)*RZu_8;[?2VU.HIXgF)Pt@AG3LNorCu;qb::jL7Kg%Nv0LB;mspY19e!HqhP+u;hD<4IO!$k0f(EpFY$tqj.KSY3.^1QQtWTPZR,8F3BacTC2w|%hU.4TY=S65K[@G?A2T++)fD^#!|i!vqTg%w6@V=2?eaUWTSUT>$UFxRB1@?Ew*Z%%,5tfoRdq9U7yqN2A2A+pQg6Pkz7#.)0y7>y6aqAWkr1Z0CwVp+;q(,>^TGj3yCmj!BuI2[v0T6rkt!wFjTEn.C&9TUV|#6ITK_VuP^TEsa8ZQ!kK6:@Ceg@Ov(??$[EnhM(*M|4$h4tUE1@N5Fp(&c*4Rlc:!Ep_Y:8qov(OP]3fTzmq_DesGGH4@WHJ>Lz++H]+2&qCG%Q7a;rlVt:owyTa^<:Ys1bGMbqs(_+i;E_5(;^"⟩,
    ⟨305,camusNat% ")!!!!A6BOqv]<v!Mp4c$DK$,T5,E@wxMSR$:O$l>csiVmu>8BGZ]BuqBf#18?72a^dv9@Q#KF&(xB[;#GRVnp!N;@?lj;(Ffm;749P1(ec?nG4T=S14aq,j4nc.AtL!1lljm|OpY[jJ2Ut:aw81]YUm?$(HCT3jj%0mouD;0IcIWd:9yFHQCPZ7>)D;EYT3tTK|>cT]<e*z<FVJ,;dlMJm9_5>hQ5iXKY^[g*<_SS=nI+0cxdh;kM)mQEmMFT;e]KVRm=(njfK0SENZC?YTQ:<ubV@Hq>N:p!=|M(cyIkG_UdP|xVl$@9dBX(dURF?Jy@2s.O!P^$IF<fkGJ8;yLl&QVkOMjpZ?P5wR)oc<(_!xy]vhF@)_&xLx<;9g6eh::7eplW(^B!_%G5v+Ev5y29W@?Mfs.t>EwOpiEvJIfuDso?!dA_Q@y&ISUAT&yb!XgV*dDE,NoS(FL0IK!ed@_9RiCP$9+4hf8esQ^&9#c]r5OVn,lfbiEv8%(Z(!LH4n1i@sX[3$G>3ZqhGw$V<qk9Jd|k>W36Y66J_I2qGb2SyS8q+%]+CwL1I+UHJW*[]$s"⟩,
    ⟨788,camusNat% "!6x3ptnP+:f&Y?zN$M!w0gKhHduxc=;S>@=i$ql:P@6R3+9s|Oea5jXWm|!l_]15r$#WU%h%6_i$Kz,QiR|,oJWfb[B(5FEaYB)!EmNCJ)+ox_C4$.fK;$sj.ms;B7=<HtOvqOa]_TxTvJ]Ch2%]p:OVaXA=Z(KnO.Jerv1bKzi(e0PsV%zf+>h!Qi_C9qSo!VVc2i,!p(qIjU!%%zXV*]pOq6z3l.klAd_=>Q|x^rT9l*vma*Ii.v^u(v;oFC%jbYDu2>Kdoy+f=nQj0+h%XgFWc2]H;rwW9dlrI!Aqn,nzY:4y(3^kr.SM[+zKUa0BLdO6>)&&lzv:)jbbeDmIiFWPEr[=J!)NIheUEGt^u4sgP*o7R*Lai0Z$(E2&8)CkN.fKE)#7M+v,H&e]=eO$%y3zeM2c_KJ+4gk&]sat2Zs$YUa]!RBu^QJKq]ycdXrEa8MX;p,Cy1>)y,f):::DFFbvlU(w1]AGo5,tEDtL<6mxP)PLSA:.Ll4)kD&@X7K]#,EC*aJ*CZipO%k5d9SY@IUOE?HSr5VCu6y*znpYYgTt0O<]6JQR[UCZ3Cl"⟩]⟩

theorem match1 (u : Owner) :
    fits band1.scale 76 (band1.sample .strong u) (rule1 u) := by
  cases u <;> decide +kernel

noncomputable def band2 : Band := ⟨51,14⟩
noncomputable def rule2 : Owner → Rule
  | .u16 => ⟨camusNat% "$!#|s[9mvAc?$j|^4(?wIiHse8Ar^_BrGQc,9m20ZkcL.dYWCrXHcsqoYgcIuEhjOA&+M0NjFVLIol,poa5iUvq6JA2x^M3DN!y:$rEQtl55LZcO>EcT^MJXkZI1+hddS?@X)UNCxp?g1rG%Fe;<pj]7:p2J.[Kw>IIDNRBX,YA>5#6bt%*Gjd04dbHJ0stvu(knUh@:FFUWaEJ58e=lcm|j+by4x._Wte@JNY24W$h0+asJULevh;og7*hq*n);Rg5nyVLws=tB|5#G9Y4r]]qTOJp[|=;|6sKL|pDSwk;vRMrnzTubgpJbXxo,(k1)3_I@gw3S;>V(3wl6of!4K0#2HdC3Z;tnL4=(5UfjgKamt7N!J[O_SygYHM)<<XB*X=IN]Y2VyZ3WoySEt%>%O=9Z%|j>o=G(D=bGuKm%(F+BNh2^10HXow5H^v)O]hZlpcfrCcYiu;tr*x>d6Noo)u|caP:$JU0juVed(ff6hOvM$1@yT@OnMNIojq=7GH|iReOZtq55*WmF2TJ9B[R9BJ0G3YivX_USph+Rk@.&:#@kv=&.=",[⟨53,camusNat% "$!#f$3dX8^XEi<Lu(j@,.*:%]2I!ZP!SgWC0+V>fYkYaw9D8[ZQ>v%y<[w(_Q4m:F|hx<+@If+O$WNs3<iTHG+.Da_IKUC4uTGZ3d6iG++3CK>Du4>x|6X[8UGHCju.lT3NG$0bISm@;)$1;;lc.1;L0eot^W0G<]fh:^)aBvB(51BaKorOd^Spsb!k4y=0.n9:)s+[N(t8yt|W]tC,@9SYc]$ht[:[:UzB*D48KqsMGSMf|Z<c%Q$4&!c0=OcgJVut<Ex>Q>]JlYVG>#Oss.7pviN.Fqa&dyE&Qb62|axkvkj$axB(m]62q(Y?P$<qiDdZrkjvk(BYl6eb8%5,3&J=rxfy6anMFstzuUR2WN<<>0|,]ewiwH0$P=6#[3vi8^4Ns2S|?H(|5b*<94Kw9,trS[7gk;2[U#wd3%E?tu<YaW!8y;zPi;mMPrw;z[iPzk)_w(XHVv]3LTdpHEMgBp#^d02:iNviEfh^>9XYzZWT]1w2PTdDiCNyAbhwcO#H@KdVZIwKJNijigIOIEK*BO1(s?qbaQZ=UW=I#[oZ2=S%k#x9y&krORh"⟩,
    ⟨348,camusNat% "&!!#W=dGGFgVKE<U[QF(,@i^8smHb230|b(Gm=$6*+E4[EsG8R<.0*Dih0NuJI&w!0WP#hnN6;a=2b;XLsyozjFK0m7A?QcWMMxp$kazuix!G)=35h@gKU4>^1y2T<iyE<w(UbV0hLQg*9baYBj<&%8MCT9YO0^m?LkMb!m@h0cgF;5aSMld5u)m6d2$+,Hc[GM2s8XRHCgUK&XtO4sTy,_t:ewwYPtYhg=D*0gk8Ap3FMhjjw$GJtg.5C=V@?Fkh_Qio*s<Nh6$62w]X!4MO4vLFx(jyVfZV:O*Ui34+t5TQJdYl2jUCD0)7MCr]UAWc^u5s65Zt;3k|w=!@.eMeu%W9E&^425rXAy%!cx3_NWoT.U(I^nLNc86H?zF3tus(NHvW:JfKpc9xP9gX[s]HdC0DMPJv91s+JvS%IcAJrv3z7H&)MgtQiDClc&uuaQgRDtsGN|GqTY8B8XbTkSp*O2]lLgY<=v_wD(WBk90bwfwBe3R_D$%0pehsZ3JUzth3]<xIr%?<qupR0GSPyssuD>t+7c0KGyaJZ*UnLxkzZD$RM:HMBJ0>i"⟩,
    ⟨801,camusNat% "*!!!!&Aw]BD!hVyfw^*omPD?Yeh#o<Em]zj0?rx,@t&sj^J?;GyT1l#kt9eO0MJ,%lq_ZubwQ(I@Ptte,r!qxCuNr[Ad3uZd.O_J$*R3gtD(THPDvHc%8qj#ArnUnYsHhk:4|YwodbgYs+hZTf2BRgdevMg)WS4]#FJ8Wkv*w_H0:pkxxsM5oMw5FnH+z+Ji@!3)cIo>$vTm<[,2PiSpOp,:QRSqoeb8e.B:BwMIcN3*6eh[_tsy2|NVs9z7d].jDZlrG^[=_njMs$$5P(.KO=q:OZ$3.B[U%<:DHJJUI+HTALx*AYK9af%Th(kfX=apYKRZ&^!5J53U%X]V(n.OG>6k+DO>Lz^X(u>aX@xV$bNa>m*W!D>4^rSJ6.^)O;@ry*!X>^kX5%<dQi(A9eKn2uT9Sdd>!!)84]sDh&!blX2xOKw3cFWrj?W,skGnicMPvZTm]$QTgB<>%lA|Cz.]F+AJ$.kESN7She@X8wj4_Zk56!,[f:.B+m$[^[jHU;I0APt=ENY!%D:R|Ig]+!CuO85>mRjYaIZO*;y9Wp%^Hbnf!?4ISo;xv5"⟩]⟩
  | .u32 => ⟨camusNat% ")!!!!DYFeOFv!%y(4[[1B;2hlstPsie4ru?+M(Cwvjp>@PaZ.k*2^+8XauwbFq&0_<tt&Xi&+sOj2a+D6$hCN?=hRhZIt5jyw]c7c+v<3t0DL3t]rW!z0d#E20ng&>X*k2=l_f4wWluFMM:k.K5H?dx$ntOfq)r+C83;FE*s2lup&G#nt5zkS]3*ZL3ZFQ6>+&!Me5hDvo3,G73zR!QeSS>^_$(*K>bUjhMr?0nfHvt9mLXf[gmTy4SEG;GbxfqZQ%.JUUSaYln#@UVL(WsuHOD!+HqMR8FFY)@ao*E]SZ5juM7:JddQrHtkS[!]_fb.tmZhGjQ:zuWa^miesgx8xoPC<mZz[kMnw&PF=A5!M&PO1+gt[n6w#Kd.#)C]EMuzxZp?NLiZ#jaV<K@!+U7_S^sqcqVMpk.iw$huejL6of^;P?9TQP*l3_ns1Fwn)da<iVOqMkISY(O52W)?G,IC]^BS1rC@rkqYhacn&c;Ww<@VT4#F73CI.4L@3xVY0R(44.#yVNomh?qA.)BGrP&N_PK4QUl9aVO4lp?e[R6ZqeS7gk709uaRAh",[⟨53,camusNat% "*!!!!$k9jhP>?XYmX&]wD7mYJa!8mzREi%.)Nl$R)Lp$,1.uZl!W:NOtej>[$6%tOX$DrYOvWISMER4yu@HD7kRh8llbN7eC7cHX_r3%P7t5|?lN40pklv%XWw<bEnEivg!&?g,g5y9^WRWi<A<v!t*t?X$*6zB^TB,pS:?gnC++Kg|1xc7QAig(@M52t_kuHl_wm[#LZ^$[.c%_xo2Blj!Yt3j>)=J%zIjW$SfE8.8]sQQZhZHZ[OuSGbj0(V9vgiv)B:G;xIg8|q|OHr@ne?|C<Yn%:,OwwPocwAy@M7=L!r)vW,!#c6]qsevzJXBOLR=9x*sShgS9$%u.oRwU;D35xN*OF=#HzN|OqVaGm:Y?jF+3Y.d%yw%a@@px1*#VCp.l)!LfwdXx_xgNAqr@)?^HL]FJ2P?aEM(ybo>1^+$5:bgo0NlKWE%Khtia:K)h0v$f$$TnnY##Vtybwj]lCyq7M0,kBu!kQt#NkpM*]V8]3uDzEfhh2e3K$beox*P2[4ePZY(T#v$hZq7Z;|eZYY?EaM;>Me4J2%6$(Qf7#!%lJtwAWC<d))rxvG5"⟩,
    ⟨348,camusNat% "#&0zf!&QiqultYiYf[A_So3L9QO0y)3e2=343d3oFK_;dGgLCQ:1AO?O,fr1|75o)N)Yw6B1[]$17EyaaH4.lRt?|YU!^H+fJI!UID]C!<bxhM05z+!|:,Z*6xGe&+dUaTDG]2bmcE#ZF.<AlOmH^GLCF^q;gCJ>QlVT@h1XZDh[k;EXAGc@|Ajq,[,fxHyC14>4o5krR[B?43)v%_:iz=^*ELaC_+o|c>TbI^jU[7_Sa0cjs0Alt?L^WJ4=]lk!a5ZQrKAitHf^MeI0cB9;q]tJyO>LFwlMf#aVzvJ[eivfThABzsmmn1@G#U)&tw<lAg.3Q5kf%MV;c5o:f;acXe)*I+wElc*X[EeHhj(!L$*0Zs24frX_bc+ZPlC<04F@Nhl_S<V6^|EGIo:A[;kmc#5ORj.k@(##ooYfwEKXX%EZ00xfi.^0NZ&dmu?tL.*Vt<[[>ew(,N_%_PoIF_ZqYD#bTz%g2Jp:RIT=E=2|sxKXD?XJqHO=3Nb<W,UAD#KqIlTrTm)1TD4s.P!oQWL[2DCn%G4W(rk.uz)Zq&_@A]l8[0b6xMu=.G"⟩,
    ⟨801,camusNat% "%!!AB!o^1NyR4S<ek)lSMSzTfOUYVY])?1k1j]n6sEE=S.hdI&NrT=%=W%Li1go;inl91@p7^R@8X)%!kIPlh^(|5ZKYN]^5!y:BbT..i1g^n3rLCP*4gyg]_c0!Lf:MWDV;=:<(w|(I<i**pg:tvL)2^A_b5l1k1<VyUc2E&[?BH8Uo&#,em$@mpeVy8zQ)sg*<M<7_,Aa:#>e!zJJ.Dz![tW9Ur@bHXc%_=A9;TTN?T62DCQW2#P4W!mD.2|l1+quV(d@l[ACRm1VZ&z&jr.;>dC]nmwJj:K|J$+RfgAFduXf%J<CJlEu+g7jfDuwgx=1M7rZ0!$Wlz&$;FPZ3(Qq*1HnbKWE.$9$|$_QUHiH|v8;TDcc,Lqll;(=LVf@+^hEZ$pnB&)M:]C1iQ(z$Ay&YR[|Uxbeb+c0=vB<*9ajF1#SAV+xoBY5?WPiUw$Q[f4ADKQ(zIzv4];LU>E@MhucoiV.(6L2a!,(mcA>Ra_.R]Ea:,%3(gQ9cB!vy%6?:uZ0It0&tIT[Z!3V%Ze0dap]Y4$=Pv[E,XgjqUWWZQopmiwVD9DeKts"⟩]⟩
  | .u64 => ⟨camusNat% "$!(gdV:xprRcmCiSl[w*^dlBhD>eRn71y:=PHu[_TO3_ZG(j|z5!NAZK4,1&N35GH8kK9R9O_[6r!SN7RiYu#z%HgDtqU(kb]KpDFD#TK0A_U@MP<A^oD;9BV)otvFmyfw]@>OtwvgmZ?1|)nEg?mBA(X>kz7xxuHOOgsm9AhoCBbPd<w?znJwaM|4%o%GdFIl>0.0W:Nm2*G^RLh_gR(,<yG,52O2d_BY<AGONYB4+K&Xxx$Y!^Q9X#:zY2ByMjS:!AYPx$+V7?AT!r.HkM;?gxk:IptYaTemJF8DO%Ngs<w0GkuBA40rAZI;R(!2PW|2vb;SYN_V8*pw3e?IirQvCYB?us>Z[xj](,J^v2&;S4>OaMRtoY53[tLb=%@jdiQ01u98zE[RCQBa7YD%fYMo+mAZt@p.!2=kT:U$f=?_Vqz3%[D(n0s=9)tt8ommf,c@?hDL9m2J@;PKVb;p[0XpSM*duF1HatB75aH$ote:L!RnE;D??.WgzPX2.zDAu)>_^2]fl.uA(!si2cu;GUoP$!]0w8rOlN0veNF#5[0i*u@iVr&I$#.u",[⟨53,camusNat% "&!!&N0s_L]vC8A8FHWKxjOrzq+I0oiILrp8S7=x=rUBmo+,(%l#2NK;id<:MRffb)Uy:OX%Ag&gNU.^Ks#zdKyH&rnS>|XDIUTP(!8yl1L8d9?T(RItGfOZpQ3DxoqMS>97!0)P1mN*k39:+|+nOPY=ScY:QhViKoI(X0S!>D5fm$Gg,@GkcTIjLu6xg0kzu?f>t>oQ*C[gn[3a53V^Vci1f]Cl8t[T#*knoBxCCmD5<G7@@HL.K<4?0M;n#nL00SeUY5vJd,zb[;3,+7QJbr(U_$%zj([&%lYK8iKDUrQW6_7@f=9LgdnU!mb@x9(OP]nuC7?n;vFbccxR!kdA,5>>U[W%i3c+Be52my;p=%Hq=Hq@1hV&ag,[&2AW6:IdVO>e5+=q@ORrl.IJR9Fk17oq[26iIjO02pwsF+XO6))be,AVtg3su@GyAW,S>xQF]wR9N>#DOtwrjFR,]!9INvzNK.5+u]6o8R,e#W2Y+#fIl%5z?ubK(8_+j=E4>d^ys*&O2ZH[Er$BOST[R,_gBov,+7rf@fFuZpm%]?,2t,]clMGmM0F7=ef^lp^M"⟩,
    ⟨348,camusNat% "(!!!09@mgc>F^J0*1!.h6SxrY3:LK68qrd5%7e^;YKWC|FjUcc(THE;&Bs%.=eVQRsDC6y?xtrw9<9:r>F4,2jH.K(ep*|ME5TOG7nZKKCJfUaO$%NvmYlqR:(cFCEHo61|HkA6JL&dU?qBgtzdl!qebWhS9Ep[CJ*i*Bq_s:+Y5@^|MG8kBbO#eP_+2Yg]UZ#:*5(!w|w^s98$FI^8>h%[@#vY$TM@DNJjwKM2pa7*R@.v^B:Z#0)tOy.9^#)TO8xvaRlL^DoiE5(SpuH]VdH(>O]<nUmq)BxPq%|=v%=O9v4;w5(ni0GTn[a,xG|NnfAlcs[OIcHULKP;8(OX06Tl|7oW!GwC7jRu8so,xu;c.vX0bWhGH3D.S7EoKj=AI)gsUC(:)GW@mnPM:q%[lKMPM.^Gm.+Vj$,C,ZsXsI>0R1>2L?Ibv.PfSiO2EIBExXSO1BZRe9Wf@JV;.lXNIY0C4I!T<^on^>OH1ou<w*obB0hl1*sSqqmjd@[>Un60s)RtI9vAUy)PW_B56jeYo6M$^2I!V.)mQ!baIgV??#n3Go3)d.&h,S;#PCzV"⟩,
    ⟨801,camusNat% "*!!!!$8nMWs<!:plf^af4UX^%>;Fgh@W&Ac@[Ac:x*bo2G3_FKz3[6NJ%<$6lasva2e2)7#QeH:^RQMH_qfr#?9on_lY0LKTcl4$+%.qpzcgw9Q(mRD+O_f4>Y#W]eI2zFPgay3aKuV?@euG!jb&2:x^7X%;s9_BwayDtUIn?(t6p,Ro:pj)M@uB+VW;%ahG@5h*Dg!d&jQLfdPZ1<dl*KE4cCQ@:lju8F9&PlFr>I!Tj8+H.5g2Gv25w9rLh]TQd=rLGFdNP;wkyFo7Zn>g$mP3,[UUuFuE4O[SWa@bJdv*F?V><aJRh+d74x_I]Ryl*a:*xk8P:|Ha*4ufAp(PG9kBmJE6yQAY+Bvvkq2%&>*;>(oT_p@D!+r#2Te2FZL.^zvH%bARzwNVuYPMYZ^Yl#D@9KGaItM$soLk2BKCDIls[qP:zXzfuD8qMD2Q[fwPe:HOtTVn5L6Hbh:0_1U;M$LqO2FM(;$gJc.,^+;f#fS@uos#@wYY@^qh).dn^@xAJ8oW_]O&!vQl5mdt><Hy7f,Xd=|wuJGZRrm:KW]ZYN1HAXijoK0O(K&lnFq"⟩]⟩

theorem match2 (u : Owner) :
    fits band2.scale 82 (band2.sample .strong u) (rule2 u) := by
  cases u <;> decide +kernel

noncomputable def band3 : Band := ⟨65,15⟩
noncomputable def rule3 : Owner → Rule
  | .u16 => ⟨camusNat% "$!%L;:2!HHP6P8q+%_U?TlC_]$08g2X9B<@k=[v2@ofVaJpM&jhspEWH9k$)_TkL[AP#!R+sD&,n,vN?+Zilc[x7h>,Y,Z||qO*U5fyu%?esKjD=?B@qXk#I)Oj((@@&,|TldK].MDOJ3QacuVv.i;=s4+c$dS=wPAVM@=:YpMkXhb%hIKR%M6l><CTZHUj#_W&Fg;UgS;#Mg+1)Mjm_.|;=okf,?QJF4j8e1?x6#MsPIt0]VENA>Fjz,1,iky(,NI[iI._C%qn0oY(3[fPH$b?sC6nq!tH_7V5=Ble_we2UxEu:dix4;+1Do)FI_OWC*tS=Zw+c>TePd$Ibf#V0LlRl*$SfR=Pk#>cAL+xW8bL#?PAP]KZBgg&u4ff!Z:(B$7=732c;LX_;C?OLhfbAL])tfkd<EhvU8m9>H1Lzb];E8jE,o2Z)kRN1OXV;RqS8,a[]MYAWs3^pLpUiz^;1NVAuF]76Qa,>WY%,950WbV*VFj+^@HM](hSv3HvX@;[^w870#ZXbi3nSQ9QXU(:SX$e8(c#ockN14$R_xXP<CYpR",[⟨13,camusNat% "&!!*i5pDEheKgdrdRvkoN?T>4TlYL0p^28a93SSP#jP]5yrV#((.EIy9jNk7uGXn*9ezV<7.@*cV;jk!.u4#jHP<1yfX??Gz&yKtvi.NZalf#)63SUgI?A:y+.*?oRGdd$jkB3iMDAeM@or#_O#os1hMcxjpk(m?pTRUxzR2z$uiJ=qNK5?S^3+E&JYq+$&#|A(6Tq.M*dew6js|+#eIXft&swDh>!r]ra?wn.lt69EXP9kM2$|jFWe^K(%[RUkTgqT.GCFdz^TOUnCLVprYTw]QtD5L92xR.KmOc:d01Po=[N4z_$lD(%I(xA%NRoqh+KvL&*@WT@8M.Gu>Wwa]Kfr3r=!W^;=Nez0m8T,,g+^q;1^Jn,Z^0WT7%H+ac#_yv>)!|yy0>d?7Xklg=c5s6qCUaxybwe)_N#h*)W@Z&_TXEeB:@:29tD9:A383Cw3;USS$705787iX+vh*[wN7i02cB+66NlH%|oJ?:95;+r,?wKSz#2W#g@8>Z|]_|0J7cN8#Y(lH|5hX*ItMK6:X>fC?8^70_kqHG+9.qE+&jVfiDvKcY"⟩,
    ⟨269,camusNat% "(!!!90ZUq$Q$.oBvXQbOr2:skxrDKQ)k&%C(Oh$&xZm59O)0vU(t)Ta3IRd71d(.avDEiy+2|lkzWhKcT79BeDGZM(B7p_jDCOXiLf455_JE5b@<lBRw$YT2z:KERM])y5&.,t^RQ|C<M6Wf<G$be.SqC+nb$tjMqJ]bVJh>07k=HF#RMK]#q@QEOo(0Sms&llJZxz=sFa09+%vRJ&R)guS3KvHk5<s1THFB(%L6kzt,>_X5ApQWg7MVuC96oP4D+nkLVjW:5HgDz$raj(>4lpBvrH739^JaCij]f^jL!P$d[6=]NbJ*aoQLRH?mM5i*GX:qDO8(7816Y<[#<Org@=5H8;=XMCu;)5%bszpKvGOk=ZU]Hoqvt$<4V+iFEgnu6*]6>0mSgf_*+!6cKq%qXDm=9oG4H2:Y6q+.D1.hiu;6;c#KV25EtAqGXxjYhV5Ik&WFnF;2*V96?+YPhXVgc35y(aOMQB7#lTIoe52zI#cPeN!wDd;#W@ZoowP@Bz2i9LjC]S8[sfqIBjo9<TQk[xpL5#F<,*b5r5rw:dsDk*id?zTTs"⟩]⟩
  | .u32 => ⟨camusNat% "(!!!)+aMiZ>cd*R<&|orL.+*DA8M1%drhShqJOJ,HFj2b@X2hH7DJWTiwR!SjL&%cE_3oeRDkn]q+Np0kTS;QpQXJmv2D#(sL*(7TUJ%)ncJk8O;SE=p!*7!&r0)kfs3EUbrsi)fQ4v.#@v8m11Dvlee0C:HMqzDRdI@_Sy%^MhTQgj1CX6@.8uU)wT||YzX!EjDNMr27pZsw+5Pt+w22yVIL|F0)EaS)JQOWh*]==2Ol=?F].*^DLUpm(Q*qmt5,Ssp^XDfA5C=yY9q3ONnA*DLJpNP>1Q%u@c@y:24nXLKX^[U_ItHm![!=r^|A=QQfX|)aweyFfak9$O3skSczr%cty)=N8!uk1zT(&#xH^xk0W+rbVGn6jwl)qy6e64*<!Y=+|c#Rn0uq*<s.TqwX<i(@kM]v<UyskC@xJdAz*#QF_v.xemTuY7ba@HkH1]F[)0X@W=F=a9SNPO%0?=^|&F)L<kw2Y<I=#qsI[lz?!QNXegXZZc8%IAP!F@.CH=+3P.!50_c*=][]#(pKUH4^l;0;IgLF_L,4sKrhsO8(+C[Z0R,X",[⟨13,camusNat% "*!!!!#oJ,&c0=b6bJH#h7+=hPMX<MskiQ?5a)z7K9XMI[GTuv5z%d+__huyEl*6q11%g#Nl+(qN__<sq*K<:%xa&5&*X=c]D!:].ik@z;?28mo$gKhJPb,zp,%Q3>*L!RI$SMHW)wB5km6S_aD!cD@nf[Ui]3@]&#X3XbbXH]UJ0z2#PJ(&$ur>=ie&+?Z2h@q|F3j#qDIrUepM|2cL6ag<Dp$F4QdhQD+K>f$@gqKG?Rk,lY5o)(HcyE$2fI_XEh;gf>po#B#_yAy1^KC^OKJ,1^hFLS%gwCDu<bf.08]OHfE8imuVl[)Dq&4:[(kFuW0=LtFVaf+y5UXj=<d@2zcq>Zd5zoZ7WeYSic)9>bN)];pn<KpH.nMMd6),de>LubJ!qX;JN?xter%78Wv^9p7UCxuqpPaG$d.%K>h?=9Jm|Ui4hm>PJQNjT]JPKe_QE>.i67*.FpBEV^GxI1uC%&Rx*Pq5kwG#5Q]#2EGnOH@ygDAHHnS&8xfe1[5UT63HQ,lv2!utDjI#I5[PWDBF,p?L|EQ:<r9K9winya[:wCG7_!TaK&gP&?b"⟩,
    ⟨269,camusNat% "!)E^+K*ctm8cUOu!v*<WP9W4O1HO0$OWE=?Y*4:A0B@]@aDkCc4n41^BKFg[kZ)UhufMP$up!+rrgF:gIkOgmfYzfd:eE6vu8cvfz3T^B[b29:S!(KLX^+|[Hf=(GhY5.2UfunAFZo;LBTu00JaYCC&XTgT02;=q[TWlt?Zu]aMrb?SD]%n>@,Qj)sw,qcSLs=rX<>mNm0(tnIAVlfh8o)bquGq;7,N^^YbO.l*5;hoJTN6OUb<8_F0]0veDA0If?XiK$48(F#(_1t&N3ju5gloq8lt?tIc06QcF.B?yy#z>|;^uHH5.]V#U!zchgc(<g4d8)P:CoBp^CK0|R7HZ5_+F]<>:RD7>_q|hI1xtdI@#=#eSL)qs<CXMVuf8ng7wXTmx6DV(bVhN.kfQ_k?Cfp=z;)PTOx:f;JZcY]nCQg3uvw[?m+fjUIWn^.MRX*,^twMLr>Gy;ZyJX+fSLfW*hrktaz<T2]6A@+s@EFC6Zp)XGN=KT5HHiv^U,70%KjUp47]7C.R9=3$Z1XiSq+XG*UW|LFZdmH.MKpR?+2oe]oA?Staog"⟩]⟩
  | .u64 => ⟨camusNat% "!.;.0R]jBH(W*jo0<yK3RbmiKx,Vhpm_NzRG<=62lt<majnFa:(]Pc_x%rN0XN<inm1q%%I)4?_I+yk8jvx16|E_f+kM&g#tx150B&GT%JI+BCYn8y5CUgSeiA>bvyW]qm|=_ntmG1VF)2$k0uIz|p0ic&1GhBhh<>KHa>y3C4yVomtp17S0[.4814KRQ(y%0pC<Q3Lw.q0D7_vTLrw*^5N|swdob_^vYI!29hM1R0vn8Krn:N[7x,<)W@H=B3Q@NO<MOl5cF|1g3xFE4;*AkZicb6XVil&?p3o*c!*&W*4<FS9SQL%Ac9<?%1d,>m:wI<<oq4Mf_IH1&618$>W[)$<Z.dOZOwrc1FO*hg<$D_E^y7wB#Tq0SXHP>9FWB.tu42oRjjtu)Kn5vEw@8Jv]E)6QF<wFVwCvAwJ:yQQk*T2ZM5O_i*t63ETep3h?tB]i..^9;XzG6:jfFvPK.THxa+E8pt^(&)?rv0hH>Tf>:0(<^eu7+z9m00A#m03Xq]A7&|YjhYxmcJ#k<_:hk4NO1BiP@%t@Z<HUqWvV39a#B:1B21mwl",[⟨13,camusNat% "%!!JSUHKxlPk<9L:2!eE0*2h5P?CAx7GgHJM8eFL5uUvT**@3a889)S+0g%qx7kIfgPKc<t[,%NHp>b0kqe>^TwqtM[e21G|[:(aZ:I&@OcfGD3cM4kkw(dn;UFx?g1os8+q0:j?W>[0|UNAsnvB+(LVhL5f7+[[m,t7<$L.Nq8+=iL(p5IuXv_I)eCz:myAmKV&l??MZTwV_[mgZ(oow5E0Yu&z$$yLdFH3*<7gC%#dIE!!uvgmyu>vQo66afa+?3*j>;3Vm4wh|H6j=NLGJxXJF9qjAKTKIFkGU^[,<dc;T[VYAd+Tr[:ETT#7t#X0Z%Wn6U0=&h.)U(&nUKP(dUz$b8_=5ttoJe_EbzSf@XT73?aNc5JHDS8,BpJ0X@kOeiB<AA]Q*p[yhm:nT<#Vi1t,]ud!uybQ]j!f&$+eVRk2j2RL9MvI.&A]t+K!_O@_TuiojWQA2t2h.^8VYRPK72=UWzR0#ONwgEQwvV1LvIZIwJIzC4IHQ[pG7NG0q2De]yu@+gYS%[OV9p7C==4.zkb3w&acp,ckz,rD|a$#><yB$t_aL(.=)Q"⟩,
    ⟨269,camusNat% "&!!$17a.u*4RBTPTv5_?JN.l%KqGg[*r!<fZ_n+dcky|pU2vXVvI]bExvsGlZP>%k7GcHyYGd[>95ZLsURP|sN80hQwusdymdrhglGe*+tGi)b^xoauzBKV:kYA]&sCXdMV(5hAi#BjSb2X;@kwxnE?@[dU3jzlxnksh_t6OlTlKun%R3nPko*EZ;Z_RAEdYLK4u<[@+go2AzhHq4VTc_PRBbng6V73CXa;uDo1w4#ESe=)uE,=bCCg!,lA@&d$r99qY$)^aG$TsNqDY:n2TPHt18pM7QM6>rEvc,=k:ZsErVgaRu?peJMIu_s@$G[baNaB*s[JR|GcT]@y7YZS,5D!!kc;cl+DVN$]fQIA%XT9j*AU_s.CUncO%MpWVsB8ekrO*EZ5TuXn09]TX;e1f4[VOxz8fm<2Rr4@4%X8L>OXpa$vBGa#*3K6UsbK(d]Lmg>qHzT[$U+pFN+j:i)NWY!3v|X]Pct8R5R_D?Oa%=Glg?VczAILk<7I|+FIkf2P(!iUC]L#z3QIe6K?sSV2VQ$;BOC8i]RPtn;hgbdG#G4uzu#c?6g!Q,c"⟩]⟩

theorem match3 (u : Owner) :
    fits band3.scale 84 (band3.sample .strong u) (rule3 u) := by
  cases u <;> decide +kernel

end AggregateMoment.Strong
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateMoment.Strong
open A156.C4
open AggregateKernel AggregateShift

noncomputable def schedule : List Scheme :=
  [⟨band0,rule0⟩,⟨band1,rule1⟩,⟨band2,rule2⟩,⟨band3,rule3⟩]

theorem schedule_valid : ∀ d ∈ schedule, d.validFor .strong := by
  intro d hd
  simp only [schedule,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel,fun u => ⟨76,match0 u⟩⟩
  · exact ⟨by decide +kernel,fun u => ⟨76,match1 u⟩⟩
  · exact ⟨by decide +kernel,fun u => ⟨82,match2 u⟩⟩
  · exact ⟨by decide +kernel,fun u => ⟨84,match3 u⟩⟩

theorem covers : schedule.flatMap (fun d => d.band.indices) = List.range 80 := by decide +kernel

theorem quadrature {f : CostLaw} {p : Model} (h : Applies schedule f p) :
    charge .strong (padded f) ≤ payment schedule .strong p :=
  calculate schedule_valid covers h
end AggregateMoment.Strong
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateMoment
open A156.C4 A156.C4Gates

theorem weak_comparison {p : Model}
    (a : Applies Weak.schedule AggregateCalendar.cost p)
    (b : payment Weak.schedule .weak p ≤ Tier.weak.alloc) :
    A156.G2.Consumer.ExtraBoundAtFullN frozenBooks A156.G2.Thinning.B1.Y2 A156.Frozen.gw :=
  AggregateCalendar.finish .weak (Rat.le_trans (Weak.quadrature a) b)

theorem strong_comparison {p : Model}
    (a : Applies Strong.schedule AggregateCalendar.cost p)
    (b : payment Strong.schedule .strong p ≤ Tier.strong.alloc) :
    A156.G2.Consumer.ExtraBoundAtFullN frozenBooks A156.G2.Thinning.B1.Y1 A156.Frozen.gs :=
  AggregateCalendar.finish .strong (Rat.le_trans (Strong.quadrature a) b)
end AggregateMoment
end

end ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
