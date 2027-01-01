import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingEnvelope

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_8aa3fc03c80e7213
open ShrincsGolfCandidate.M_06c729b1d916a1af.AggregateRing
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_06c729b1d916a1af
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateRing
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4
open AggregateDual (active cap sum_left eq_sum)
open AggregateMoment (pow_amount)

/-- The two tilted coordinates form a closed subsystem. The discount
can therefore be applied once, after the full sweep. -/
noncomputable def Price.tint (h : Rat) (d : Price) : Price
  | .compact => h * d .compact
  | .clean => h * d .clean
  | i => d i

noncomputable def tint (h : Rat) (D : Field) : Field := fun b t i => Price.tint h (D b t i)
noncomputable def tilt (q : Nat) := amount (200^q) (197^q)

theorem tilt_pos (q : Nat) : 0 ≤ tilt q := amt_nn _ (Nat.pow_pos (by decide))

theorem tilt_mul_inv {q n : Nat} (hn : n ≤ q) :
    tilt q * invTilt n = tilt (q-n) := by
  unfold tilt invTilt
  rw [← Nat.sub_add_cancel hn] -- q = (q-n) + n
  rw [Nat.add_sub_cancel,Nat.pow_add,Nat.pow_add,← amt_mul _ _
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)), Rat.mul_assoc,
    amt_mul _ _ (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
    Nat.mul_comm (197 ^ n),amt_self (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))),
    Rat.mul_one]

theorem compact_price (u q : Nat) (c : RootFee) (s : Start) (hn : s.n ≤ q) :
    compactWeight u q c s = tilt q * (invTilt s.n * directWeight u q c s) := by
  rw [← Rat.mul_assoc,tilt_mul_inv hn,Rat.mul_comm]
  have v : tilt (q-s.n) = amount (200^q) (unpaid q s) := by
    have eq : 200^q = 200^(q-s.n)*200^s.n := by rw [← Nat.pow_add,Nat.sub_add_cancel hn]
    unfold unpaid tilt
    rw [eq,← amt_mul _ _ (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
      amt_self (Nat.pow_pos (by decide)),Rat.mul_one]
  unfold directWeight
  rw [v,amt_mul _ _ (mass_pos u q) (Nat.pow_pos (by decide))]
  rfl

theorem tint_blank (h : Rat) : Price.tint h Price.blank = Price.blank := by
  funext i
  unfold Price.blank
  cases i <;> simp only [Price.tint,Rat.mul_zero]

theorem tint_plus (h : Rat) (d e : Price) :
    Price.tint h (d.plus e) = (Price.tint h d).plus (Price.tint h e) := by
  funext i
  unfold Price.plus
  cases i <;> simp only [Price.tint,Rat.mul_add]

theorem tint_sum {ι : Type} (h : Rat) (xs : List ι) (f : ι → Price) :
    Price.tint h (Price.sum xs f) = Price.sum xs (fun i => Price.tint h (f i)) := by
  funext i
  unfold Price.sum
  cases i <;> simp only [Price.tint,sum_left]

theorem tint_pull (h w t a b : Rat) (d : Price) (k : Nat) :
    Price.tint h (pull w t a b d k) = pull w t a b (Price.tint h d) k := by
  have cross (c : Rat) : h*(t*c) = t*(h*c) := by grind
  have z : h*0 = 0 := Rat.mul_zero h
  funext i
  match k with
  | 0 | 1 | 2 | _ + 3 =>
    cases i <;> first | rfl | exact cross _ | exact z

theorem tint_take (h : Rat) (w : Kind) (j q : Nat) (D : Field) (r : Profile) (t : Tag) :
    Price.tint h (takeRow w j q D r t) = takeRow w j q (tint h D) r t := by
  unfold takeRow
  split
  · rw [tint_sum]
    apply congrArg (Price.sum _)
    funext f
    exact tint_pull _ _ _ _ _ _ _
  · exact tint_blank h

theorem tint_ordinary (h : Rat) (w : Kind) (j q : Nat) (rs : List Profile) (D : Field) :
    tint h (ordinaryBack w j q rs D) = ordinaryBack w j q rs (tint h D) := by
  funext b t i
  change Price.tint h (ordinaryBack w j q rs D b t i) = _
  unfold ordinaryBack
  rw [tint_sum]
  apply congrArg (Price.sum rs)
  funext r
  split
  · split
    · exact tint_take ..
    · exact tint_blank h
  exact tint_blank h

theorem tint_high (h : Rat) (w : Kind) (j q : Nat) (D : Field) :
    tint h (highBack w j q D) = highBack w j q (tint h D) := by
  funext b t i
  change Price.tint h (highBack w j q D b t i) = _
  unfold highBack
  split
  · exact tint_blank h
  have z (p : Rat) : Price.tint h (prices p p 0 0 0 0) = prices p p 0 0 0 0 := by
    funext k
    cases k <;> simp only [Price.tint,prices,Rat.mul_zero]
  exact z _

theorem tint_back (h : Rat) (c : Catalog) (u q j : Nat) (D : Field) :
    tint h (back c u q j D) = back c u q j (tint h D) := by
  have hp (F G : Field) : tint h (plus F G) = plus (tint h F) (tint h G) :=
    funext fun _ => funext fun _ => funext fun _ => tint_plus _ _ _
  unfold back
  rw [hp,tint_high,tint_ordinary]

noncomputable def untinted (u q : Nat) (c : RootFee) : Field := fun b t n =>
  if b then Price.blank else if n ≤ cap t q then
    let s := Start.mk n t
    let x := rootPrice u q c s
    prices (x .fresh) (x .repaired) (x .broad) (invTilt n * x .broad) 0 (x .first)
  else Price.blank

theorem terminal_tint (u q : Nat) (c : RootFee) :
    AggregateRing.terminal u q c = tint (tilt q) (untinted u q c) := by
  funext b t n
  unfold AggregateRing.terminal tint untinted
  split
  · exact (tint_blank _).symm
  split
  next hn =>
    have hn' : n ≤ q := by unfold cap at hn; split at hn <;> omega
    funext k
    cases k <;> simp only [Price.tint,prices,rootPrice,Rat.mul_zero]
    exact compact_price u q c ⟨n,t⟩ hn'
  exact (tint_blank _).symm
end AggregateRing
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

noncomputable section
namespace AggregateRing
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound4 A156.RowsClosed.WindowSound1
open AggregateDual (common common_prefix before_supported initial_supported mult tailBill)
open AggregateMoment (as_collect)

noncomputable def singleOwner (c : Catalog) (p : RootFee) (u : Owner) (k : Nat) :=
  let a := width u
  (dates.foldr (back c a k) (untinted a k p)) false [0,0,0,0] 0

theorem tint_fold (c : Catalog) (u k : Nat) (x : Field) (h : Rat) (js : List Nat) :
    js.foldr (back c u k) (tint h x) = tint h (js.foldr (back c u k) x) := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.foldr_cons,List.foldr_cons,ih,tint_back]

theorem before_divided (c : Catalog) (q : Nat) : Divided (AggregateDual.before c q) := by
  have go (js : List Nat) {x : Table Rat} (h : Divided x) :
      Divided (js.foldl (step c 32 q) x) := by
    induction js generalizing x with
    | nil => exact h
    | cons j js ih => exact ih (split_step h _ _ _ _)
  exact go common split_initial

theorem entry_formula (c : Catalog) (p : RootFee) (t : Tier) (u : Owner) (q : Nat) :
    value (max 5 q) (entry c p t u q) (AggregateDual.before c (max 5 q)) =
    mult t u q * ((singleOwner c p u (max 5 q)) .fresh +
      tilt (max 5 q) * (singleOwner c p u (max 5 q)) .clean) := by
  unfold entry
  rw [value_scale,← back_exact _ _ _ _ _ _ (before_supported c _) (before_divided _ _),
    ← common_prefix]
  unfold run
  rw [sweep_exact _ _ _ _ _ _ (initial_supported _) split_initial,
    terminal_tint,tint_fold,value_initial]
  rfl

noncomputable def sampleCost (t : Tier) (f : Owner → Nat → Price) (u : Owner) (q : Nat) :=
  mult t u q * (f u (max 5 q) .fresh + tilt (max 5 q) * f u (max 5 q) .clean)

noncomputable def receipts (t : Tier) (f : Owner → Nat → Price) (u : Owner) :=
  sumRange (sampleCost t f u) 80

theorem factorization (c : Catalog) (p : RootFee) (t : Tier) :
    estimate c p t =
    let h := receipts t (singleOwner c p)
    (h .u16 + h .u32) + h .u64 + tailBill t := by
  unfold estimate readout
  dsimp only [receipts]
  rw [← sumRange_add,← sumRange_add]
  refine congrArg (· + tailBill t) ?_
  apply sumRange_congr
  intro q _
  rw [shared_read,mix,value_add,value_add,entry_formula,entry_formula,entry_formula]
  rfl
end AggregateRing
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

noncomputable section
namespace AggregateRing
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.WindowSound1
open AggregateDual (sum_map sum_left sum_add sum_flatmap mono_sum mult mult_nn tailBill)
open AggregateBasis (put_cast)
open AggregateMoment

/-- Keep the same positive nodes but change the measure for the two
discounted coordinates. The factor is exact even at the lower clamp. -/
noncomputable def rebate (q : Nat) := 197 ^ (max 5 q) * 200 ^ (79 - max 5 q)
noncomputable def discounted (b : Band) (t : Tier) (u : Owner) :=
  b.indices.map fun q => Tick.mk (b.tick q) (spanWeight t u q * rebate q)
noncomputable def discountedOutside (t : Tier) (u : Owner) := outside t u * amount (200^79) 1

theorem rebate_pos : 0 < 200^79 := Nat.pow_pos (by decide)

theorem weighted_tilt (t : Tier) (u : Owner) {q : Nat} (hq : q < 80) :
    mult t u q * tilt (max 5 q) =
      discountedOutside t u * ((spanWeight t u q * rebate q:Nat):Rat) := by
  have hp : max 5 q + (79 - max 5 q) = 79 := by omega
  have ht : tilt (max 5 q) = amount (200^79) (rebate q) := by
    unfold tilt rebate
    have hh : 200^79 = 200^(max 5 q) * 200^(79-max 5 q) := by rw [← Nat.pow_add,hp]
    rw [hh,← amt_mul _ _ (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
      amt_self (Nat.pow_pos (by decide)),Rat.mul_one]
  rw [weighting t u hq,ht,discountedOutside,Rat.natCast_mul]
  have amount1 : (rebate q : Rat) * amount (200^79) 1 = amount (200^79) (rebate q) := by
    rw [put_cast,Nat.mul_one]
  rw [← amount1]
  grind

noncomputable def cleanBill (b : Band) (t : Tier) (u : Owner) (f : Nat → Rat) :=
    collect b.indices fun q => mult t u q * tilt (max 5 q) * f (max 5 q)

noncomputable def cleanPayment (b : Band) (t : Tier) (u : Owner) (r : Rule) (f : Rat → Rat) :=
  discountedOutside t u * integrate (points b.scale (r.all b.scale)) f

theorem compareClean {b : Band} {t : Tier} {u : Owner} {r : Rule} {k : Nat}
    (h : fits b.scale k (discounted b t u) r) (hl : b.start+b.len ≤ 80)
    {f : Nat → Rat} {p : Rat → Rat} (hp : Positive p)
    (he : ∀ q ∈ b.indices, f (max 5 q) ≤ p (b.atPoint q)) :
    cleanBill b t u f ≤ cleanPayment b t u r p := by
  refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left ((checked b.scale_pos h).test hp)
    (Rat.mul_nonneg (outside_nn ..) (amt_nn _ rebate_pos)))
  unfold cleanBill integrate points discounted
  rw [sum_map,sum_map,← sum_left]
  apply mono_sum
  intro q hq
  have hn := Band.limits hq
  have hv : q < 80 := by omega
  rw [← Rat.mul_assoc,← weighted_tilt t u hv]
  exact Rat.mul_le_mul_of_nonneg_left (he _ hq) (Rat.mul_nonneg (mult_nn t u q) (tilt_pos _))

structure Plan where
  band : Band
  plain : Owner → Rule
  discount : Owner → Rule

noncomputable def Plan.valid (d : Plan) (t : Tier) : Prop :=
  d.band.start + d.band.len ≤ 80 ∧ ∀ u, ∃ k,
    fits d.band.scale k (d.band.sample t u) (d.plain u) ∧
    fits d.band.scale k (discounted d.band t u) (d.discount u)

abbrev Approx := Band → Owner → Rat → Price

noncomputable def Covers (ds : List Plan) (f : Owner → Nat → Price) (p : Approx) :=
  ∀ d ∈ ds, ∀ u, Positive (fun x => p d.band u x .fresh) ∧
    Positive (fun x => p d.band u x .clean) ∧
    ∀ q ∈ d.band.indices, (f u (max 5 q)).Above (p d.band u (d.band.atPoint q))

noncomputable def part (d : Plan) (t : Tier) (p : Approx) (u : Owner) :=
  d.band.compressed t u (d.plain u) (fun x => p d.band u x .fresh) +
    cleanPayment d.band t u (d.discount u) (fun x => p d.band u x .clean)

noncomputable def payment (ds : List Plan) (t : Tier) (p : Approx) :=
  let h := fun u => collect ds fun d => part d t p u
  (h .u16 + h .u32) + h .u64 + tailBill t

theorem paid {ds : List Plan} {t : Tier} (ok : ∀ d ∈ ds, d.valid t)
    (split : ds.flatMap (fun d => d.band.indices) = List.range 80)
    {c : Catalog} {r : RootFee} {p : Approx} (hp : Covers ds (singleOwner c r) p) :
    estimate c r t ≤ payment ds t p := by
  have owner (u : Owner) : receipts t (singleOwner c r) u ≤ collect ds fun d => part d t p u := by
    rw [receipts,as_collect,← split,sum_flatmap]
    apply mono_sum
    intro d hd
    obtain ⟨k,h,k'⟩ := (ok d hd).2 u
    obtain ⟨aa,bb,cc⟩ := hp d hd u
    have h1 := Band.compare (f:=fun q => singleOwner c r u q .fresh) h (ok d hd).1 aa
      (fun q hq => cc q hq .fresh)
    have h2 := compareClean (f:=fun q => singleOwner c r u q .clean) k' (ok d hd).1 bb
      (fun q hq => cc q hq .clean)
    unfold sampleCost
    simp only [Rat.mul_add,← Rat.mul_assoc,sum_add]
    exact rat_add_le_add_ws h1 h2
  rw [factorization]
  dsimp only [payment]
  rw [Rat.add_le_add_right]
  exact rat_add_le_add_ws (rat_add_le_add_ws (owner .u16) (owner .u32)) (owner .u64)
end AggregateRing
end

end ShrincsGolfCandidate.M_8aa3fc03c80e7213
