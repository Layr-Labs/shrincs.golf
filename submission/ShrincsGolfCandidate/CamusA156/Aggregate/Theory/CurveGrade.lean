import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GrowthRates
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RootPop

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_b380035546dec2a5
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_2a1f8d09c5435983
open ShrincsGolfCandidate.M_fb8cd8213a763849
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

noncomputable section
namespace AggregateCurve
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window
open AggregateDual AggregateMoment AggregateRates

/-- A sparse nonnegative polynomial. Each pair is exponent followed by
coefficient. The unit for coefficients is 1 / Q192. -/
abbrev Series := List (Nat × Nat)

noncomputable def numer (p : Series) (x : Nat) :=
  p.foldr (fun t y => Nat.add (Nat.mul (Nat.pow x t.1) t.2) y) 0

noncomputable def value (p : Series) (x : Rat) :=
  collect p fun t => x^t.1 * amount Q192 t.2

noncomputable def along (p : Series) (b : Band) (x : Rat) := value p (available b b.shift x)

noncomputable def check (p : Series) (x v : Nat) := Nat.ble v (numer p x)

theorem value_pos (p : Series) {f : Rat → Rat} (h : Positive f) :
    Positive (fun x => value p (f x)) :=
  Positive.sum (xs:=p) (f:=fun t x => (f x)^t.1 * amount Q192 t.2)
    (fun t _ => (h.pow t.1).mul (.const _ (amt_nn t.2 (Nat.two_pow_pos 192))))

theorem along_pos (p : Series) (b : Band) : Positive (along p b) :=
  value_pos p (available_pos ..)

theorem value_nat (p : Series) (m : Nat) : value p (m:Rat) = amount Q192 (numer p m) := by
  induction p with
  | nil => exact (amt_zero _).symm
  | cons t ts ih =>
    change (m:Rat)^t.1 * amount Q192 t.2 + value ts (m:Rat) =
      amount Q192 (m^t.1*t.2 + numer ts m)
    rw [ih,← Rat.natCast_pow,AggregateBasis.put_cast,amt_add]

theorem along_eq (p : Series) (b : Band) (q : Nat) :
    along p b (b.atPoint q) = amount Q192 (numer p (max 5 q-b.shift)) := by
  unfold along available
  rw [move_point,Nat.sub_self,show ((0:Nat):Rat) = 0 by rfl,Rat.zero_add,value_nat]

theorem along_le {p : Series} {b : Band} {v q : Nat} (h : check p (max 5 q-b.shift) v) :
    amount Q192 v ≤ along p b (b.atPoint q) := by
  rw [along_eq]
  exact amount_mono (Nat.two_pow_pos _) (Nat.le_of_ble_eq_true h)

noncomputable def bandNo (q : Nat) := if q < 36 then 0 else if q < 51 then 1 else if q < 65 then 2 else 3

noncomputable def shiftAt (q : Nat) := if q < 36 then 5 else if q < 51 then 36 else if q < 65 then 51 else 65

noncomputable def standard (b : Band) : Prop :=
  b = ⟨0,36⟩ ∨ b = ⟨36,15⟩ ∨ b = ⟨51,14⟩ ∨ b = ⟨65,15⟩

theorem standard_at {b : Band} (hb : standard b) {q : Nat} (hq : q ∈ b.indices) :
    max 5 q ≤ 79 ∧ bandNo (max 5 q) = bandNo b.start ∧ shiftAt (max 5 q) = b.shift := by
  unfold Band.indices at hq
  have h := List.mem_range'.mp hq
  unfold bandNo shiftAt Band.shift
  rcases hb with rfl|rfl|rfl|rfl <;> simp only [Nat.reduceLT, if_false, if_true] at h ⊢ <;> split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> omega

end AggregateCurve
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option exponentiation.threshold 4100

noncomputable section
namespace AggregateGrade
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.RootCharge A156.RowsClosed.Window A156.RowsClosed.WindowGeom
open A156.RowsClosed.BridgeStrip A156.RowsClosed.Calendar8.Fast.Pack

/-- Vector of upper tails in fixed lanes. The stride is chosen so that the
carry of an exact convolution cannot affect the subsequent coefficient. -/
noncomputable def repeatTail (p : Poly4) (seed : Nat) : Nat → Nat
  | 0 => seed
  | n+1 => rootStep4 p (repeatTail p seed n)

noncomputable def tailDigit (a i : Nat) := Nat.land (Nat.shiftRight a (Nat.mul 385 i)) (Nat.sub lane 1)

theorem repeatTail_has (n : Nat) (gs : Grades) (hg : gradesMono Q192 0 gs)
    (m base : Nat) (gss : Levels)
    (hh : Has (2 ^ 385) n base (convTailNat Q192 gss)) :
    Has (2 ^ 385) n (repeatTail (compileRootPoly n gs) base m)
      (convTailNat Q192 (List.replicate m gs ++ gss)) := by
  induction m with
  | zero => exact hh
  | succ m ih =>
    rw [repeatTail,List.replicate_succ,List.cons_append]
    exact rootStep4_has n _ ih (A156.RowsClosed.Vector.tail_zero _ _)
      (A156.RowsClosed.Vector.tail_cap _ _) gs hg

theorem digit_eq (n i : Nat) (hi : i < n) (gc gh : Grades)
    (hc : gradesMono Q192 0 gc) (hh : gradesMono Q192 0 gh) (c h : Nat) :
    tailDigit (repeatTail (compileRootPoly n gc)
      (repeatTail (compileRootPoly n gh) Q192 h) c) i =
      readTail (List.replicate c gc ++ List.replicate h gh) i := by
  have hv : A156.RowsClosed.Vector.Valid Q192 (List.replicate c gc ++ List.replicate h gh) := by
    intro g hg
    simp only [List.mem_append,List.mem_replicate] at hg
    rcases hg with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
  rw [readTail_spec hv]
  have hinit : Has (2 ^ 385) n Q192 (convTailNat Q192 []) := by
    have ha := init_has (b:=2^385) (a:=Q192) (by decide +kernel) (by decide +kernel) n
    intro j hj
    rw [ha j hj]
    rfl
  have hhot := repeatTail_has n gh hh h Q192 [] hinit
  rw [List.append_nil] at hhot
  have hfin := repeatTail_has n gc hc c _ _ hhot
  change (repeatTail (compileRootPoly n gc) (repeatTail (compileRootPoly n gh) Q192 h) c >>> (385*i))
    &&& (2^385-1) = _
  rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul]
  exact hfin i hi

noncomputable def fastSeam (u b w q : Nat) :=
  let i := surviveNeed q (29+b) w
  let n := max (4*w+1) (i+1)
  bindN n fun n => tailDigit (repeatTail (compileRootPoly n (seamGrades u b w)) Q192 q) i

theorem fastSeam_eq {u b w : Nat} (hu : u ∈ owners) (hb : b < 6)
    (hw : w = 256 ∨ w = 384) (q : Nat) :
    fastSeam u b w q = seamTail u b w q := by
  have hs := monoSeam hu hb hw
  unfold fastSeam seamTail seamLevels
  generalize surviveNeed q (29+b) w = i
  have hi : i < max (4*w+1) (i+1) := by omega
  rw [bindN_eq]
  exact digit_eq _ i hi _ _ hs hs 0 q

noncomputable def need (q h w : Nat) : Nat :=
  let (v, a, wp) := packWeights64 q h
  fastNeedQSwar q w v a wp (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 q w)

theorem need_eq (q h : Nat) {w : Nat} (hw : w ≤ 256) :
    need q h w = twosideNeed h q q w := fastNeedQSwar_eq hw

noncomputable def fastFine (u b s q h : Nat) :=
  let i := need q (29+b) (span s)
  let n := max (8*span s+1) (i+1)
  bindN n fun n =>
  let pC := compileRootPoly n (grades u b s false false)
  let pH := compileRootPoly n (grades u b s true false)
  bindN (min q h) fun nh => tailDigit (repeatTail pC (repeatTail pH Q192 nh) (q-h)) i

theorem fastFine_eq {u b s : Nat} (hu : u ∈ owners) (hb : b < 6)
    (hs : s < 3) (q h : Nat) :
    fastFine u b s q h = fineTail u b s q h false := by
  have hw : span s ≤ 256 := by unfold span; split <;> decide
  unfold fineTail fineLevels fastFine
  rw [← need_eq _ _ hw]
  generalize need q (29+b) (span s) = i
  rw [bindN_eq,bindN_eq]
  exact digit_eq (max (8*span s+1) (i+1)) i (by omega) _ _
    (monoGraded hu hb hs false false) (monoGraded hu hb hs true false) (q-h) (min q h)

end AggregateGrade
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

noncomputable section
namespace AggregateGrade
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.RootCharge A156.RowsClosed.Window AggregateCurve
open AggregateMoment

noncomputable def widthChoice (u b : Nat) (s : Bool) := if b = 0 ∧ (s = true ∨ u = 64) then 256 else 384

noncomputable def whole (u b q h : Nat) (s : Bool) :=
  let z := liftAlias u b q h
  if s = true ∧ b = 0 then
    fmin Q192 (Nat.add (fastFine u b 2 q h) z)
  else
    fmin Q192 (Nat.add (fdivCeil (Nat.mul (fastFine u b 0 q h) (fastFine u b 1 q h)) Q192) z)

theorem whole_eq {u b : Nat} (hu : u ∈ owners) (hb : b < 2) (q h : Nat) (s : Bool) :
    whole u b q h s = (joint u b q h s).whole := by
  unfold whole joint
  dsimp only
  split
  · rw [fmin_eq,fastFine_eq hu (by omega) (by decide)]
    rfl
  rw [if_neg (show ¬2 ≤ b by omega),fmin_eq,fdivCeil_eq,fastFine_eq hu (by omega) (by decide),
    fastFine_eq hu (by omega) (by decide)]
  rfl

theorem seam_upper {u b : Nat} (hu : u ∈ owners) (hb : b < 6) (q : Nat) (s : Bool) :
    seam u b q s ≤ fastSeam u b (widthChoice u b s) q := by
  unfold seam widthChoice
  split
  · rw [fastSeam_eq hu hb (Or.inl rfl)] <;> exact Nat.le_refl _
  rw [fastSeam_eq hu hb (Or.inr rfl)]
  exact Nat.min_le_right _ _

noncomputable def score (u b q i : Nat) (s : Bool) :=
  let z := fastSeam u b (widthChoice u b s) q
  if b < 2 then fmin z (whole u b q (hotVal q i) s) else z

theorem score_le {u b : Nat} (hu : u ∈ owners) (hb : b < 6) (q i : Nat) (s : Bool) :
    min (seam u b q s) (joint u b q (hotVal q i) s).whole ≤
      score u b q (if b < 2 then i else 0) s := by
  unfold score
  dsimp only
  have h := seam_upper hu hb q s
  split
  next hb2 =>
    rw [fmin_eq,whole_eq hu hb2]
    omega
  exact Nat.le_trans (Nat.min_le_left _ _) h

abbrev Family := Nat → Nat → Series

noncomputable def test (F : Family) (u b : Nat) (s : Bool) :=
  (List.range 75).all fun k =>
    let q := k+5
    (List.range (if b < 2 then 4 else 1)).all fun i =>
      check (F (bandNo q) i) (q-shiftAt q) (score u b q i s)

noncomputable def price (F : Family) (r : Band) (b i : Nat) :=
  along (F (bandNo r.start) (if b < 2 then i else 0)) r

theorem price_le {u b : Nat} {s : Bool} (hu : u ∈ owners) (hb : b < 6)
    {F : Family} (ht : test F u b s) {r : Band} (hr : standard r) {q : Nat}
    (hq : q ∈ r.indices) {i : Nat} (hi : i < 4) :
    amount Q192 (min (seam u b (max 5 q) s) (joint u b (max 5 q) (hotVal (max 5 q) i) s).whole)
    ≤ price F r b i (r.atPoint q) := by
  have ⟨hq',he,hs⟩ := standard_at hr hq
  refine Rat.le_trans (amount_mono (Nat.two_pow_pos _) (score_le hu hb (max 5 q) i s)) ?_
  unfold test at ht
  simp only [List.all_eq_true,List.mem_range] at ht
  have hv := ht (max 5 q-5) (by omega) (if b < 2 then i else 0) (by split <;> omega)
  rw [Nat.sub_add_cancel (show 5 ≤ max 5 q by omega),he,hs] at hv
  exact along_le hv

end AggregateGrade
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

noncomputable section
namespace AggregateGrade
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.RootCharge A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open AggregateDual AggregateMoment AggregateRates AggregateModel AggregateRoot AggregateCurve

theorem round_le {v w n : Nat} (h : n ≤ v*w) :
    amount Q192 (divCeil n Q192) ≤ amount Q192 v * amount Q192 w + amount Q192 1 := by
  have hd : 0 < Q192 := Nat.two_pow_pos _
  have use (a : Nat) : amount Q192 a = amount (Q192*Q192) (a*Q192) := by
    rw [← amt_mul _ _ hd hd,amt_self hd,Rat.mul_one]
  rw [use (divCeil ..),amt_mul _ _ hd hd,use 1,Nat.one_mul,← amt_add]
  refine amount_mono (Nat.mul_pos hd hd) ?_
  unfold divCeil
  exact Nat.le_trans (Nat.div_mul_le_self ..)
    (Nat.le_trans (Nat.sub_le ..) (Nat.add_le_add_right h _))

theorem min_le_product {v w c s : Nat} {r : Triple Nat} {a b : Rat}
    (ha : amount Q192 (min s r.whole) ≤ a) (hb : amount Q192 w ≤ b)
    (hn : v = combine r s c w) : amount Q192 v ≤ a*b + amount Q192 1 := by
  have hd : 0 < Q192 := Nat.two_pow_pos _
  have h0 := amt_nn w hd
  have h1 := amt_nn (min s r.whole) hd
  rw [hn]
  refine Rat.le_trans (round_le (Nat.min_le_left _ _)) (rat_add_le_add_ws ?_ Rat.le_refl)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ha h0)
    (Rat.mul_le_mul_of_nonneg_left hb (Rat.le_trans h1 ha))

noncomputable def hotIndex (t : Tag) :=
  if t.length < 4 then 3 else
  if costly t 1 ≤ 2 then 0 else if costly t 1 ≤ 5 then 1 else 2

theorem hotIndex_lt (t : Tag) : hotIndex t < 4 := by
  unfold hotIndex
  split
  · decide
  split
  · decide
  split <;> decide

theorem hotGroup_eq (q : Nat) {t : Tag} (ht : t ∈ tags) :
    hotGroup q (cold q t true) = hotVal q (hotIndex t) := by
  have := costly_cap ht
  unfold hotGroup cold hotIndex
  rw [if_pos rfl]
  by_cases hs : t.length < 4
  · rw [if_pos hs,if_pos hs]
    change min q _ = q
    split
    · omega
    split
    · omega
    split <;> omega
  rw [if_neg hs,if_neg hs]
  by_cases h2 : costly t 1 ≤ 2
  · rw [if_pos (show min q (costly t 1) ≤ 2 by omega),if_pos h2]
    rfl
  rw [if_neg h2]
  by_cases h5 : costly t 1 ≤ 5
  · rw [if_pos h5]
    change min q _ = min q 5
    rw [if_pos (show min q (costly t 1) ≤ 5 by omega)]
    split <;> omega
  rw [if_neg h5]
  change min q _ = min q 9
  rw [if_pos (show min q (costly t 1) ≤ 9 by omega)]
  split
  · omega
  split <;> omega

noncomputable def charge (F : Family) (r : Band) (u n d : Nat) (t : Tag) (x : Rat) :=
  price F r (5-d) (hotIndex t) x * missPrice u d n (pop r t n x) + amount Q192 1

theorem charge_pos (F : Family) (r : Band) (u n d : Nat) (t : Tag) :
    Positive (charge F r u n d t) :=
  ((along_pos _ r).mul (missPrice_pos u d n (available_pos r (n+t.headD 0)))).add
    (.const _ (amt_nn 1 (Nat.two_pow_pos _)))

theorem charge_le {u d : Nat} {s : Bool} (hu : u ∈ owners) (hd : d < 6) {F : Family}
    (hc : test F u (5-d) s) {r : Band} (hr : standard r) {q : Nat}
    (hq : q ∈ r.indices) {t : Tag} (ht : t ∈ tags) (n : Nat) :
    amount Q192 (quote u (max 5 q) n (cold (max 5 q) t true)
      ((Start.mk n t).excluded (max 5 q)) d s) ≤ adjustment * charge F r u n d t (r.atPoint q) := by
  have hq' := (standard_at hr hq).1
  have hp := price_le hu (by omega : 5-d < 6) hc hr hq (hotIndex_lt t)
  have hm := missPrice_le hu hd (by omega) n (pop_le r q t n)
  unfold charge
  unfold quote
  rw [hotGroup_eq _ ht]
  refine Rat.le_trans (min_le_product hp hm rfl) ?_
  rw [Rat.mul_add,← Rat.mul_assoc _ adjustment,Rat.mul_comm _ adjustment,Rat.mul_assoc]
  refine rat_add_le_add_ws Rat.le_refl ?_
  have hs := Rat.mul_le_mul_of_nonneg_right adjustment_ge (amt_nn 1 (Nat.two_pow_pos 192))
  rw [Rat.one_mul] at hs
  exact hs

theorem direct_le {u : Nat} (hu : u ∈ owners) {r : Band} (hr : standard r) {q : Nat}
    (hq : q ∈ r.indices) {t : Tag} (ht : t ∈ tags) (n : Nat) :
    amount Q192 (quoteAt rootFee u (max 5 q) ⟨n,t⟩).direct ≤
      adjustment * directPrice u (tagHot t) n (pop r t n (r.atPoint q)) := by
  have hq' := (standard_at hr hq).1
  let m := max 5 q - n - (Start.mk n t).excluded (max 5 q)
  change amount Q192 (direct u n m (min (cold (max 5 q) t true) m)) ≤ _
  rw [tagHot_eq ht (show m ≤ max 5 q by unfold m;omega)]
  exact directPrice_le hu (tagHot_lt ht) (by unfold m;omega) n (pop_le r q t n)

end AggregateGrade
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

noncomputable section
namespace AggregateGrade
open A156.C4 A156.RowsClosed.Calendar8
open A156.RowsClosed.RootCharge A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open AggregateDual AggregateMoment AggregateRates AggregateModel AggregateRoot AggregateCurve

theorem no_extra (u q n h ex d : Nat) (hd : d < 5) :
    quote u q n h ex d true = quote u q n h ex d false := by
  have hn : 5-d ≠ 0 := by omega
  unfold quote joint seam
  simp only [hn,and_false,false_and,if_false]

theorem first_le (u q : Nat) (x : Start) :
    let c := quoteAt rootFee u q x
    collect (List.range 6) (fun d => amount Q192 (surcharge c d)) ≤ amount Q192 (c.right 5) := by
  intro c
  have ha := select_sum (List.range 6) (by decide +kernel) 5 (by decide +kernel)
    (fun d => amount Q192 (c.right d))
  rw [← ha]
  apply mono_sum
  intro d hd
  split
  · exact amount_mono (Nat.two_pow_pos _) (Nat.sub_le ..)
  next hne =>
    have hd' := List.mem_range.mp hd
    have he : c.right d = c.left d := no_extra u q x.n (x.hot q) (x.excluded q) d (by omega)
    unfold surcharge
    rw [he,Nat.sub_self,amt_zero] <;> exact Rat.le_refl

abbrev Catalog := Nat → Bool → Family

noncomputable def Tested (u : Nat) (C : Catalog) :=
  (∀ b, b < 6 → test (C b false) u b false) ∧ test (C 0 true) u 0 true

noncomputable def line (r : Band) (u : Nat) (C : Catalog) (t : Tag) (n : Nat) (x : Rat) :=
  collect (List.range 6) fun d => charge (C (5-d) false) r u n d t x

noncomputable def init (r : Band) (u : Nat) (C : Catalog) : Panel := fun t n x =>
  let a := line r u C t n x
  ⟨a,a + directPrice u (tagHot t) n (pop r t n x),charge (C 0 true) r u n 5 t x⟩

theorem positive (r : Band) (u : Nat) (C : Catalog) (t : Tag) (n : Nat) :
    Poly (init r u C t n) := by
  have h : Positive (line r u C t n) :=
    Positive.sum (xs:=List.range 6) (f:=fun d => charge (C (5-d) false) r u n d t)
      (fun _ _ => charge_pos ..)
  exact ⟨h,h.add (directPrice_pos u (tagHot t) n (available_pos r (n+t.headD 0))),charge_pos ..⟩

theorem coverage {r : Band} {u : Nat} {C : Catalog} (hr : standard r) (hu : u ∈ owners)
    (hC : Tested u C) : Funds r rootFee u
      (fun t n x => (init r u C t n x).scale adjustment) := by
  refine ⟨fun t n => (positive r u C t n).scale (.const _ adjustment_nn),?_⟩
  intro q hq t ht n hn
  let c := quoteAt rootFee u (max 5 q) ⟨n,t⟩
  have main : collect (List.range 6) (fun d => amount Q192 (c.left d)) ≤
      adjustment * line r u C t n (r.atPoint q) := by
    unfold line
    rw [← sum_left]
    apply mono_sum
    intro d hd
    exact charge_le hu (List.mem_range.mp hd) (hC.1 (5-d) (by omega)) hr hq ht n
  have hs := charge_le (s:=true) (d:=5) (F:=C 0 true) hu (by decide) hC.2 hr hq ht n
  refine ⟨main,?_,Rat.le_trans (first_le u (max 5 q) ⟨n,t⟩) hs⟩
  change _ ≤ adjustment * (_ + _)
  rw [Rat.mul_add]
  exact rat_add_le_add_ws main (direct_le hu hr hq ht n)

end AggregateGrade
end

end ShrincsGolfCandidate.M_b380035546dec2a5
