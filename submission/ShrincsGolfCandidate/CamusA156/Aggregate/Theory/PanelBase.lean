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

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_d5e4191c638e09e0
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_06c729b1d916a1af
open ShrincsGolfCandidate.M_8aa3fc03c80e7213
open ShrincsGolfCandidate.M_2a1f8d09c5435983
open ShrincsGolfCandidate.M_35c8e49272fde6d5
open ShrincsGolfCandidate.M_fbc3a77d81a3cdbe
open ShrincsGolfCandidate.M_fb8cd8213a763849
open ShrincsGolfCandidate.M_b380035546dec2a5
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

noncomputable section
namespace AggregatePanel
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.RootCharge A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open AggregateRing AggregateMoment AggregateOffers
open AggregateDual (cap sum_left)
open AggregateModel (discount discount_nn cancel_paths)
open AggregateCurve (along along_pos along_le)
open AggregateRoot (tagHot tagHot_lt)

/-- After the first miss the fee for sharing is independent of the
shared bit. Consequently only one of the six charges can have a premium. -/
structure TripleCost (α : Type) where
  miss : α
  hit : α
  extra : α

noncomputable def TripleCost.map {α β : Type} (f : α → β) (v : TripleCost α) : TripleCost β :=
  ⟨f v.miss, f v.hit, f v.extra⟩

noncomputable def TripleCost.quoted (v : PriceRoot) : TripleCost Nat :=
  ⟨collect (List.range 6) v.left, v.direct, collect (List.range 6) (surcharge v)⟩

noncomputable def castCost (n : Nat) (v : TripleCost Rat) : Price :=
  prices v.miss v.miss v.hit (invTilt n * v.hit) 0 v.extra

noncomputable def openCost (u n : Nat) (v : TripleCost Rat) := (castCost n v).scale (discount u n)

theorem collect_amount (xs : List Nat) (v : Nat → Nat) :
    collect xs (fun i => amount Q192 (v i)) = amount Q192 (collect xs v) := by
  induction xs with
  | nil => exact (amt_zero _).symm
  | cons i xs ih =>
    change amount Q192 (v i) + collect xs (fun j => amount Q192 (v j)) = amount Q192 (v i + collect xs v)
    rw [ih,amt_add]

theorem permute (a b c d : Rat) : a*(b*(c*d)) = b*(c*(a*d)) := by grind

noncomputable def build (n : Nat) (a d b : Rat) := prices a a d (invTilt n*d) 0 b

theorem lift_build (n : Nat) (a d b w k : Rat) :
    build n (w*(k*a)) (w*(k*d)) (w*(k*b)) =
    ((build n a d b).scale k).scale w := by
  funext i
  cases i
  · rfl
  · rfl
  · rfl
  · exact permute .. 
  · exact (show 0 = w*(k*0) by rw [Rat.mul_zero,Rat.mul_zero])
  rfl

theorem miss_factor (u q : Nat) (s : Start) (h : s.n ≤ q) (f : Nat → Nat) :
    collect (List.range 6) (fun i => amount (massDen u q) (paths u q s * f i)) =
      (combinations q s.n:Rat) * (discount u s.n * amount Q192 (collect (List.range 6) f)) := by
  simp only [cancel_paths u q s h,sum_left,collect_amount]

theorem build_ok (n : Nat) {a d b x y z w k : Rat} (ha : a = w*(k*x))
    (hd : d = w*(k*y)) (hb : b = w*(k*z)) :
    build n a d b = ((build n x y z).scale k).scale w := by
  rw [ha,hd,hb,lift_build]

noncomputable def reprice (n : Nat) (x : Price) :=
  prices (x .fresh) (x .repaired) (x .broad) (invTilt n*x .broad) 0 (x .first)

theorem reprice_exact (n : Nat) (a d b e : Rat) :
    reprice n (prices a a d e 0 b) = build n a d b := rfl

theorem apply_open (u n : Nat) (r : PriceRoot) :
    openCost u n ((TripleCost.quoted r).map (amount Q192)) =
      (build n (amount Q192 (collect (List.range 6) r.left)) (amount Q192 r.direct)
        (amount Q192 (collect (List.range 6) (surcharge r)))).scale (discount u n) := rfl

theorem reprice_start (u q : Nat) (c : RootFee) (s : Start) (h : s.n ≤ q) :
    reprice s.n (AggregateRing.rootPrice u q c s) =
      (openCost u s.n ((TripleCost.quoted (quoteAt c u q s)).map (amount Q192))).scale
        (combinations q s.n:Rat) := by
  rw [apply_open]
  unfold AggregateRing.rootPrice directWeight attempt
  dsimp only
  rw [reprice_exact]
  exact build_ok s.n (miss_factor u q s h (quoteAt c u q s).left)
    (cancel_paths u q s h (quoteAt c u q s).direct) (miss_factor u q s h (surcharge (quoteAt c u q s)))

theorem untinted_eq (u q : Nat) (c : RootFee) (t : Tag) {n : Nat} (hn : n ≤ cap t q) :
    untinted u q c false t n =
      (openCost u n ((TripleCost.quoted (quoteAt c u q ⟨n,t⟩)).map (amount Q192))).scale
        (combinations q n:Rat) := by
  have h : (Start.mk n t).n ≤ q := by
    change n ≤ q
    unfold cap at hn
    split at hn <;> omega
  unfold untinted
  rw [if_neg (by decide : ¬false = true),if_pos hn]
  exact reprice_start u q c ⟨n,t⟩ h

abbrev Family := Nat → Nat → Nat → TripleCost AggregateCurve.Series

noncomputable def panel (b : Band) (u : Nat) (f : Family) : Curve :=
  fun x debt t n => if debt then Price.blank else
    openCost u n ((f (t.headD 0) (tagHot t) (min 7 n)).map (fun p => along p b x))

theorem good (b : Band) (u : Nat) (f : Family) : Good (panel b u f) := by
  intro debt t n
  unfold panel
  split
  · exact Poly.blank
  refine Poly.scale ?_ (.const _ (discount_nn ..))
  intro k
  cases k
  · exact along_pos ..
  · exact along_pos ..
  · exact along_pos ..
  · exact (Positive.const _ (inv_bound n).nonneg).mul (along_pos ..)
  · exact .const 0 Rat.le_refl
  exact along_pos ..

noncomputable def bandCheck (b : Band) (p : AggregateCurve.Series) (x v : Nat) :=
  Nat.ble (Nat.mul 1000 v) (Nat.mul (bandNumerator b) (AggregateCurve.numer p x))

noncomputable def covers (b : Band) (x : Nat) (v : TripleCost Nat) (p : TripleCost AggregateCurve.Series) :=
  bandCheck b p.miss x v.miss && bandCheck b p.hit x v.hit && bandCheck b p.extra x v.extra

theorem band_le {b : Band} {q v : Nat} {p : AggregateCurve.Series}
    (h : bandCheck b p (max 5 q - b.shift) v) :
    amount Q192 v ≤ multiplier b * along p b (b.atPoint q) := by
  have hd : 0 < Q192 := Nat.two_pow_pos _
  have hz : 0 < 1000 := by decide
  rw [AggregateCurve.along_eq,multiplier,amt_mul _ _ hz hd]
  have one : amount Q192 v = amount (1000 * Q192) (1000 * v) := by
    rw [← amt_mul _ _ hz hd,amt_self hz,Rat.one_mul]
  rw [one]
  exact amount_mono (Nat.mul_pos hz hd) (Nat.le_of_ble_eq_true h)

theorem commute (p : Price) (x y : Rat) : (p.scale x).scale y = (p.scale y).scale x := by
  funext k
  simp only [Price.scale,← Rat.mul_assoc,Rat.mul_comm y x]

theorem covers_le {b : Band} {q : Nat} {v : TripleCost Nat}
    {p : TripleCost AggregateCurve.Series} (h : covers b (max 5 q - b.shift) v p) (u n : Nat) :
    (openCost u n (v.map (amount Q192))).Above
      ((openCost u n (p.map (fun r => along r b (b.atPoint q)))).scale (multiplier b)) := by
  simp only [covers,Bool.and_eq_true] at h
  unfold openCost
  rw [commute _ _ (multiplier b)]
  apply Price.Above.scale _ (discount_nn ..)
  intro k
  cases k
  · exact band_le h.1.1
  · exact band_le h.1.1
  · exact band_le h.1.2
  · have hc := Rat.mul_le_mul_of_nonneg_left (band_le h.1.2) (inv_bound n).nonneg
    rw [← Rat.mul_assoc (invTilt n) (multiplier b),Rat.mul_comm (invTilt n) (multiplier b),
      Rat.mul_assoc (multiplier b)] at hc
    exact hc
  · change 0 ≤ multiplier b * 0
    rw [Rat.mul_zero]
  exact band_le h.2

noncomputable def Enough (b : Band) (u : Nat) (c : RootFee) (f : Family) : Prop :=
  ∀ q ∈ b.indices, ∀ t ∈ tags, ∀ n, n ≤ cap t (max 5 q) →
    covers b (max 5 q - b.shift) (TripleCost.quoted (quoteAt c u (max 5 q) ⟨n,t⟩))
      (f (t.headD 0) (tagHot t) (min 7 n))

theorem tracks {b : Band} {u : Nat} {c : RootFee} {f : Family} (h : Enough b u c f) :
    Tracks b (fun q => untinted u q c) (panel b u f) := by
  refine ⟨good b u f,?_⟩
  intro q hq debt t ht n hn
  change (untinted u (max 5 q) c debt t n).Above _
  by_cases ha : debt = false ∧ n ≤ cap t (max 5 q)
  · obtain ⟨rfl,hc⟩ := ha
    rw [untinted_eq _ _ _ _ hc]
    unfold scale lift
    rw [commute _ _ (multiplier b)]
    exact (covers_le (h q hq t ht n hc) u n).scale Rat.natCast_nonneg
  have z : untinted u (max 5 q) c debt t n = Price.blank := by
    unfold untinted
    cases debt
    · rw [if_neg (by decide : ¬false = true),if_neg (fun hn => ha ⟨rfl,hn⟩)]
    rfl
  rw [z]
  intro k
  exact Rat.mul_nonneg (multiplier_nn b) (Rat.mul_nonneg Rat.natCast_nonneg
    ((good b u f debt t n).nn (AggregateModel.point_nn b q) k))
end AggregatePanel
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000
set_option exponentiation.threshold 5100

noncomputable section
namespace AggregatePanel
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.RootCharge A156.RowsClosed.Window A156.RowsClosed.WindowGeom
open A156.RowsClosed.BridgeStrip A156.RowsClosed.Calendar8.Fast.Pack
open AggregateGrade

noncomputable def partialTail (u b s q h : Nat) :=
  let i := AggregateGrade.need q (29+b) (span s)
  let n := max (8*span s+1) (i+1)
  bindN n fun n =>
  let pC := compileRootPoly n (grades u b s false true)
  let pH := compileRootPoly n (grades u b s true true)
  bindN (min q h) fun nh => tailDigit (repeatTail pC (repeatTail pH Q192 nh) (q-h)) i

theorem partialTail_eq {u b s : Nat} (hu : u ∈ owners) (hb : b < 6)
    (hs : s < 3) (q h : Nat) :
    partialTail u b s q h = fineTail u b s q h true := by
  have hw : span s ≤ 256 := by unfold span; split <;> decide
  unfold fineTail fineLevels partialTail
  rw [← AggregateGrade.need_eq _ _ hw]
  generalize AggregateGrade.need q (29+b) (span s) = i
  rw [bindN_eq,bindN_eq]
  exact digit_eq (max (8*span s+1) (i+1)) i (by omega) _ _
    (monoGraded hu hb hs false true) (monoGraded hu hb hs true true) (q-h) (min q h)

noncomputable def both (u b q h : Nat) (s : Bool) :=
  if s = true ∧ b = 0 then
    united (fastFine u b 2 q h) (together u b q h) (liftAlias u b q h)
  else
    let a := fastFine u b 0 q h
    let c := fastFine u b 1 q h
    if 2 ≤ b then halfFar a c
    else halfBoth a c (partialTail u b 0 q h) (partialTail u b 1 q h)
      (early u b 0 q h) (early u b 1 q h) (liftAlias u b q h)

theorem both_eq {u b : Nat} (hu : u ∈ owners) (hb : b < 6) (q h : Nat) (s : Bool) :
    both u b q h s = joint u b q h s := by
  unfold both joint
  simp only [fastFine_eq hu hb (by decide : 2 < 3),fastFine_eq hu hb (by decide : 1 < 3),
    fastFine_eq hu hb (by decide : 0 < 3),partialTail_eq hu hb (by decide : 0 < 3),
    partialTail_eq hu hb (by decide : 1 < 3)]

noncomputable def either (u b q : Nat) (s : Bool) :=
  let a := fastSeam u b 256 q
  if b = 0 ∧ (s = true ∨ u = 64) then a else fmin a (fastSeam u b 384 q)

theorem either_eq {u b : Nat} (hu : u ∈ owners) (hb : b < 6) (q : Nat) (s : Bool) :
    either u b q s = seam u b q s := by
  unfold either seam
  rw [fastSeam_eq hu hb (Or.inl rfl),fastSeam_eq hu hb (Or.inr rfl)]
  simp only [fmin_eq]

noncomputable def narrow (v : Triple Nat) (s : Nat) : Triple Nat :=
  ⟨fmin s v.whole,v.short,v.rest⟩

noncomputable def applyGrade (v : Triple Nat) (c w : Nat) := fcombine v v.whole c w

theorem apply_narrow (v : Triple Nat) (s c w : Nat) :
    applyGrade (narrow v s) c w = A156.RowsClosed.RootCharge.combine v s c w := by
  unfold applyGrade
  rw [fcombine_eq]
  unfold narrow A156.RowsClosed.RootCharge.combine
  simp only [fmin_eq,Nat.min_self]

abbrev Grade := Nat → Nat → Nat → Bool → Triple Nat

noncomputable def computeGrade (u : Nat) : Grade := fun b q i s =>
  let h := hotVal q i
  narrow (both u b q h s) (either u b q s)

noncomputable def Assigned (u : Nat) (g : Grade) : Prop :=
  ∀ b, b < 6 → ∀ q, 5 ≤ q → q ≤ 79 → ∀ i, i < 4 → ∀ s, (s = true → b = 0) →
    g b q i s = computeGrade u b q i s

theorem applied {u b q i : Nat} {s : Bool} {g : Grade} (hu : u ∈ owners)
    (hb : b < 6) (hq : 5 ≤ q) (hm : q ≤ 79) (hi : i < 4) (hs : s = true → b = 0)
    (hg : Assigned u g) (c w : Nat) :
    applyGrade (g b q i s) c w =
    A156.RowsClosed.RootCharge.combine (joint u b q (hotVal q i) s) (seam u b q s) c w := by
  rw [hg b hb q hq hm i hi s hs]
  unfold computeGrade
  dsimp only
  rw [apply_narrow,both_eq hu hb,either_eq hu hb]

theorem sharing_eq (u q n h ex d : Nat) (hd : d < 5) :
    A156.RowsClosed.RootCharge.quote u q n h ex d true =
      A156.RowsClosed.RootCharge.quote u q n h ex d false := by
  have hn : 5-d ≠ 0 := by omega
  unfold A156.RowsClosed.RootCharge.quote
  dsimp only
  unfold joint seam
  simp only [hn,and_false,false_and,if_false]

theorem last_only (v : PriceRoot) (eq : ∀ d, d < 5 → v.right d = v.left d) :
    collect (List.range 6) (surcharge v) = surcharge v 5 := by
  have z (d : Nat) (hd : d < 5) : surcharge v d = 0 := by
    unfold surcharge
    rw [eq d hd,Nat.sub_self]
  let f := surcharge v
  change f 0+(f 1+(f 2+(f 3+(f 4+(f 5+0))))) = f 5
  unfold f
  rw [z 0 (by decide),z 1 (by decide),z 2 (by decide),z 3 (by decide),z 4 (by decide)]
  simp only [Nat.zero_add,Nat.add_zero]

theorem sharing (u q n h ex : Nat) :
    collect (List.range 6) (surcharge (rootFee u q n h ex)) =
    surcharge (rootFee u q n h ex) 5 :=
  last_only _ (sharing_eq u q n h ex)

end AggregatePanel
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

noncomputable section
namespace AggregatePanel
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.RootCharge

/-- A generic finite cache. Each entry is forced through the defining
function when checking the cache. -/
noncomputable def save (width count : Nat) (f : Nat → Nat) : Option Nat :=
  packListCheckedFast width ((List.range count).map f)

theorem read_save {width count z : Nat} {f : Nat → Nat} (hlen : count ≤ 16384)
    (h : save width count f = some z) {i : Nat} (hi : i < count) : lane width z i = f i := by
  unfold save at h
  have hs : ((List.range count).map f).length = count := by rw [List.length_map,List.length_range]
  rw [packListCheckedFast_eq _ _ (hs.symm ▸ hlen)] at h
  have hii : i < ((List.range count).map f).length := by rwa [hs]
  rw [packListChecked_some h i hii,List.getD,List.getElem?_eq_getElem hii]
  change ((List.range count).map f)[i] = _
  rw [List.getElem_map,List.getElem_range]

noncomputable def field (r : Triple Nat) (n : Nat) : Nat :=
  if Nat.beq n 0 then r.whole else if Nat.beq n 1 then r.short else r.rest

noncomputable def cell (g : Grade) (b : Nat) (s : Bool) (k : Nat) :=
  bindN (Nat.add (Nat.div k 12) 5) fun q =>
  bindN (Nat.mod (Nat.div k 3) 4) fun i => field (g b q i s) (Nat.mod k 3)

noncomputable def position (q i j : Nat) := Nat.add (Nat.mul (Nat.sub q 5) 12) (Nat.add (Nat.mul i 3) j)

theorem cell_eq (g : Grade) (b : Nat) (s : Bool) {q i j : Nat} (hq : 5 ≤ q) (hi : i < 4)
    (hj : j < 3) : cell g b s (position q i j) = field (g b q i s) j := by
  unfold cell
  have h : position q i j = (q-5)*12 + (i*3+j) := rfl
  have a : Nat.add (Nat.div (position q i j) 12) 5 = q := by
    change position q i j / 12 + 5 = q
    omega
  have c : Nat.mod (Nat.div (position q i j) 3) 4 = i := by
    change position q i j / 3 % 4 = i
    omega
  have d : Nat.mod (position q i j) 3 = j := by
    change position q i j % 3 = j
    omega
  rw [a,c,d,bindN_eq,bindN_eq]

abbrev Bank := Nat → Bool → Nat

noncomputable def store (u b : Nat) (s : Bool) := save 208 900 (cell (computeGrade u) b s)

noncomputable def read (r : Bank) : Grade := fun b q i s =>
  let v := fun j => lane 208 (r b s) (position q i j)
  ⟨v 0,v 1,v 2⟩

noncomputable def Saved (u : Nat) (r : Bank) :=
  ∀ b, b < 6 → ∀ s, (s = true → b = 0) → store u b s = some (r b s)

theorem assign {u : Nat} {r : Bank} (h : Saved u r) : Assigned u (read r) := by
  intro b hb q hq hq' i hi s hs
  have claim (j : Nat) (hj : j < 3) :
      lane 208 (r b s) (position q i j) = field (computeGrade u b q i s) j := by
    have pp : position q i j = (q-5)*12+(i*3+j) := rfl
    have hl : position q i j < 900 := by omega
    rw [read_save (by decide : 900 ≤ 16384) (h _ hb _ hs) hl,cell_eq _ _ _ hq hi hj]
  unfold read
  dsimp only
  rw [claim 0 (by decide),claim 1 (by decide),claim 2 (by decide)]
  rfl

end AggregatePanel
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

noncomputable section
namespace AggregatePanel
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.RootCharge A156.RowsClosed.Window
open AggregateRoot AggregateGrade

/-- The four grade classes are coarser than the eleven exposure classes. -/
noncomputable def bucket (a : Nat) := if a ≤ 2 then 0 else if a ≤ 5 then 1 else if a ≤ 9 then 2 else 3

theorem bucket_eq {t : Tag} (ht : t ∈ tags) : bucket (tagHot t) = hotIndex t := by
  unfold bucket tagHot hotIndex
  by_cases h : t.length < 4
  · rw [if_pos h,if_pos h]
    rfl
  rw [if_neg h,if_neg h,if_pos (costly_cap ht)]

noncomputable def missingAt (u d m h : Nat) (n : Nat) :=
  let s := Excluded.nonWinCount d
  (computeMissVecSwar u (buildComb15Tab 10) (Nat.pow (rateDen u) m)
    (packedRates (rateDen u) s m h) h (missCompRevTab.get d)).get n

theorem missingAt_eq {u d m n : Nat} (hu : u ∈ owners) (hd : d < 6)
    (hm : m ≤ 79) (hn : n ≤ 10) (h : Nat) :
    missingAt u d m h n = missing cellTable u m h d n := by
  refine computeMissVecSwar_get_gen hu hm hd hn rfl
    (packedRates_eq hu (nonWinCount_le_63 _) hm h) ?_ (fun k hk => missCompRevTab_get hd hk)
  intro k hk
  rw [buildComb15Tab_get (by decide) hn (by omega),if_pos hk]

noncomputable def directAt (u a m n : Nat) := if n < 6 then directComputed u a m n else Q192

theorem directAt_eq {u m : Nat} (hu : u ∈ owners) (hm : m ≤ 79) (a n : Nat) :
    directAt u a m n = direct u n m (availableHot m a) := by
  unfold directAt
  by_cases h : n < 6
  · rw [if_pos h,directComputed_eq hu a hm h]
  rw [if_neg h,direct_ge6 (owner_lower hu) (Nat.le_of_not_lt h)]

noncomputable def rowCharge (g : Grade) (u q m a n d : Nat) (s : Bool) :=
  bindN (bucket a) fun i => bindN (Nat.sub 5 d) fun b =>
  bindN (availableHot m a) fun h =>
    applyGrade (g b q i s) (missingAt u d m h n) (missingAt u d m m n)

noncomputable def allowance (e _a n q : Nat) := Nat.sub (Nat.sub q n) e

noncomputable def lowCost (g : Grade) (u q e a n : Nat) : TripleCost Nat :=
  bindN (allowance e a n q) fun m =>
    let p := fun d => rowCharge g u q m a n d false
    ⟨collect (List.range 6) p, directAt u a m n, Nat.sub (rowCharge g u q m a n 5 true) (p 5)⟩

theorem remaining (q n : Nat) (t : Tag) :
    q - n - (Start.mk n t).excluded q = allowance (t.headD 0) (tagHot t) n q := by
  change q-n-min (q-n) (t.headD 0) = q-n-(t.headD 0)
  omega

variable {u q n d : Nat} {t : Tag} {g : Grade}
theorem rowCharge_eq (hu : u ∈ owners) (hg : Assigned u g) (hq : 5 ≤ q) (hm : q ≤ 79)
    (ht : t ∈ tags) (hn : n ≤ 6) (hd : d < 6) (s : Bool) (hs : s = true → d = 5) :
    rowCharge g u q (allowance (t.headD 0) (tagHot t) n q) (tagHot t) n d s =
      A156.RowsClosed.RootCharge.quote u q n (cold q t true) ((Start.mk n t).excluded q) d s := by
  have hq' : allowance (t.headD 0) (tagHot t) n q ≤ q := Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..)
  have hm' := Nat.le_trans hq' hm
  unfold rowCharge A156.RowsClosed.RootCharge.quote
  rw [bindN_eq,bindN_eq,bindN_eq,bucket_eq ht]
  dsimp only
  rw [missingAt_eq hu hd hm' (by omega),missingAt_eq hu hd hm' (by omega),
      applied hu (by change 5-d < 6; omega) hq hm (hotIndex_lt t) (by intro e; rw [hs e]) hg,
      remaining,hotGroup_eq _ ht,tagHot_eq ht hq',show Nat.sub 5 d = 5-d from rfl]

theorem lowCost_eq (hu : u ∈ owners) (hg : Assigned u g) (hq : 5 ≤ q) (hm : q ≤ 79)
    (ht : t ∈ tags) (hn : n ≤ 6) :
    lowCost g u q (t.headD 0) (tagHot t) n =
    TripleCost.quoted (quoteAt rootFee u q ⟨n,t⟩) := by
  let m := allowance (t.headD 0) (tagHot t) n q
  have hq' : m ≤ q := Nat.le_trans (Nat.sub_le ..) (Nat.sub_le ..)
  let f := rootFee u q n (cold q t true) ((Start.mk n t).excluded q)
  let p := fun d => rowCharge g u q m (tagHot t) n d false
  have h (d : Nat) (hd : d < 6) : p d = f.left d :=
    rowCharge_eq hu hg hq hm ht hn hd false (by simp)
  have hs : collect (List.range 6) p = collect (List.range 6) f.left := by
    exact Nat.le_antisymm (Word.mono (fun d hd => Nat.le_of_eq (h d (List.mem_range.mp hd))))
      (Word.mono (fun d hd => Nat.le_of_eq (h d (List.mem_range.mp hd)).symm))
  have ht' : directAt u (tagHot t) m n = f.direct := by
    change _ = direct u n (q-n-(Start.mk n t).excluded q) (min (cold q t true) _)
    rw [remaining,tagHot_eq ht hq',directAt_eq hu (Nat.le_trans hq' hm)]
  have he : rowCharge g u q m (tagHot t) n 5 true = f.right 5 :=
    rowCharge_eq hu hg hq hm ht hn (by decide) true (fun _ => rfl)
  unfold lowCost
  rw [bindN_eq]
  change TripleCost.mk (collect (List.range 6) p) (directAt u (tagHot t) m n)
    (rowCharge g u q m (tagHot t) n 5 true - p 5) =
    TripleCost.mk (collect (List.range 6) f.left) f.direct (collect (List.range 6) (surcharge f))
  have hf : collect (List.range 6) (surcharge f) = f.right 5 - f.left 5 := sharing .. 
  rw [hs,ht',he,h 5 (by decide),hf]
end AggregatePanel
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 15000

noncomputable section
namespace AggregatePanel
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.RootCharge A156.RowsClosed.Window
open AggregateRoot AggregateGrade

noncomputable def TripleCost.LE (v w : TripleCost Nat) :=
  v.miss ≤ w.miss ∧ v.hit ≤ w.hit ∧ v.extra ≤ w.extra

theorem covers_down {b : AggregateMoment.Band} {x : Nat} {v w : TripleCost Nat}
    {p : TripleCost AggregateCurve.Series}
    (le : v.LE w) (h : covers b x w p) : covers b x v p := by
  unfold covers bandCheck at h ⊢
  simp only [Bool.and_eq_true,Nat.ble_eq] at h ⊢
  exact ⟨⟨Nat.le_trans (Nat.mul_le_mul_left _ le.1) h.1.1,
    Nat.le_trans (Nat.mul_le_mul_left _ le.2.1) h.1.2⟩,
    Nat.le_trans (Nat.mul_le_mul_left _ le.2.2) h.2⟩

noncomputable def full (g : Grade) (q d : Nat) (s : Bool) :=
  applyGrade (g (5-d) q 3 s) Q192 Q192

noncomputable def highCost (g : Grade) (q : Nat) : TripleCost Nat :=
  ⟨collect (List.range 6) (fun d => full g q d false), Q192, full g q 5 true⟩

theorem shift_le (v : Triple Nat) (s : Nat) {r : Nat} (hr : r ≤ Q192) :
    A156.RowsClosed.RootCharge.combine v s r r ≤
      A156.RowsClosed.RootCharge.combine v s Q192 Q192 := by
  apply divCeil_mono
  have h : ∀ {a b c d : Nat}, a ≤ b → c ≤ d → min a c ≤ min b d := by intros; omega
  exact h (Nat.mul_le_mul_left _ hr)
    (Nat.add_le_add (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_left _ hr))

variable {u q d : Nat} {g : Grade}
theorem full_le (hu : u ∈ owners) (hg : Assigned u g) (hq : 5 ≤ q) (hm : q ≤ 79)
    (n : Nat) (hd : d < 6) (s : Bool) (hs : s = true → d = 5) :
    A156.RowsClosed.RootCharge.quote u q n q 0 d s ≤ full g q d s := by
  have hi : hotGroup q q = hotVal q 3 := hotGroup_eq q (t:=[]) (by decide +kernel)
  unfold full A156.RowsClosed.RootCharge.quote
  dsimp only
  rw [hi,applied hu (by omega) hq hm (by decide : 3 < 4) (fun e => by rw [hs e]) hg,
    Nat.sub_zero,Nat.min_eq_right (Nat.sub_le _ _)]
  exact shift_le _ _ (missing_cap ..)

theorem highCost_le (hu : u ∈ owners) (hg : Assigned u g) (hq : 5 ≤ q) (hm : q ≤ 79)
    (n : Nat) :
    (TripleCost.quoted (quoteAt rootFee u q ⟨n,[]⟩)).LE (highCost g q) := by
  have hnil : (Start.mk n []).excluded q = 0 := Nat.min_eq_right (Nat.zero_le _)
  unfold quoteAt
  rw [hnil,show (Start.mk n []).hot q = q from rfl]
  refine ⟨?_,Nat.min_le_left _ _,?_⟩
  · exact Word.mono (fun d hd => full_le hu hg hq hm n (List.mem_range.mp hd) false (by simp))
  change collect (List.range 6) (surcharge (rootFee u q n q 0)) ≤ _
  rw [sharing]
  exact Nat.le_trans (Nat.sub_le ..) (full_le hu hg hq hm n (by decide : 5 < 6) true (fun _ => rfl))

end AggregatePanel
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

noncomputable section
namespace AggregatePanel
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.RootCharge A156.RowsClosed.Window
open AggregateRoot AggregateMoment AggregateOffers
open AggregateDual (cap)

/-- A 32-bit entry encodes one nonnegative dyadic monomial by
mantissa, binary exponent, and power. Decoding can only produce
positive polynomials. All bounds are checked *after* decoding. -/
noncomputable def decode : Nat → Nat → AggregateCurve.Series
  | 0, _ => []
  | n+1, p =>
    if Nat.beq p 0 then [] else
    (Nat.land p 31, Nat.shiftLeft (Nat.land (Nat.shiftRight p 13) 524287)
       (Nat.land (Nat.shiftRight p 5) 255)) :: decode n (Nat.shiftRight p 32)

noncomputable def extract (w : Nat) (p i : Nat) : AggregateCurve.Series :=
  bindN (lane (Nat.mul w 32) p i) fun y => decode w y

/-- A history affects this read only through the head and total
exposure of its three remaining entries. -/
noncomputable def unpack (data : Tab Nat) : Family := fun e a n =>
  bindN (Nat.add (Nat.mul e 11) a) fun k =>
  bindN (Nat.mul n 3) fun j =>
    let r := extract 8 (data.get k)
    ⟨r j,r (Nat.add j 1),r (Nat.add j 2)⟩

noncomputable def nearCheck (g : Grade) (u : Nat) (b : Band) (f : Family) (e a : Nat) :=
  b.indices.all fun k => bindN (max 5 k) fun q =>
    (List.range 7).all fun n => if Nat.ble n q then
      covers b (Nat.sub q b.shift) (lowCost g u q e a n) (f e a n) else true

noncomputable def farCheck (g : Grade) (b : Band) (f : Family) :=
  b.indices.all fun k => bindN (max 5 k) fun q =>
    if Nat.ble 7 q then covers b (Nat.sub q b.shift) (highCost g q) (f 0 10 7) else true

noncomputable def check (g : Grade) (u : Nat) (b : Band) (f : Family) :=
  farCheck g b f && (List.range 3).all fun e =>
    (List.range 11).all fun a => nearCheck g u b f e a

theorem head_lt {t : Tag} (ht : t ∈ tags) : t.headD 0 < 3 := by
  have hh : tags.all (fun a => decide (a.headD 0 < 3)) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hh t ht)

theorem verified {b : Band} {g : Grade} {u : Nat} {f : Family}
    (hu : u ∈ owners) (hg : Assigned u g) (hb : b.start+b.len ≤ 80)
    (h : check g u b f) : Enough b u rootFee f := by
  intro k hk t ht n hn
  have hq : 5 ≤ max 5 k := Nat.le_max_left ..
  have hm : max 5 k ≤ 79 := by have := (Band.limits hk).2; omega
  simp only [check,Bool.and_eq_true] at h
  by_cases hl : n ≤ 6
  · have hle : n ≤ max 5 k := by unfold cap at hn; split at hn <;> omega
    have hs := List.all_eq_true.mp (List.all_eq_true.mp h.2 _ (List.mem_range.mpr (head_lt ht)))
      _ (List.mem_range.mpr (tagHot_lt ht))
    unfold nearCheck at hs
    have hx := List.all_eq_true.mp hs _ hk
    rw [bindN_eq] at hx
    have r := List.all_eq_true.mp hx n (List.mem_range.mpr (by omega))
    rw [if_pos (Nat.ble_eq_true_of_le hle),lowCost_eq hu hg hq hm ht hl] at r
    rw [Nat.min_eq_right (by omega : n ≤ 7)]
    exact r
  have hnil : t = [] := by unfold cap at hn; split at hn <;> first | assumption | omega
  subst t
  have hs := h.1
  unfold farCheck at hs
  have hv := List.all_eq_true.mp hs _ hk
  have hw : 7 ≤ max 5 k := by unfold cap at hn; split at hn <;> omega
  rw [bindN_eq,if_pos (Nat.ble_eq_true_of_le hw)] at hv
  rw [Nat.min_eq_left (by omega : 7 ≤ n)]
  exact covers_down (highCost_le hu hg hq hm n) hv

theorem certified {b : Band} {g : Grade} {u : Nat} {f : Family}
    (hu : u ∈ owners) (hg : Assigned u g) (hb : b.start+b.len ≤ 80)
    (h : check g u b f) :
    Tracks b (fun q => AggregateRing.untinted u q rootFee) (panel b u f) :=
  tracks (verified hu hg hb h)

end AggregatePanel
end

end ShrincsGolfCandidate.M_d5e4191c638e09e0
