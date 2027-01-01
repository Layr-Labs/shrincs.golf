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
import ShrincsGolfCandidate.CamusText.Tables

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_ac7a6ce3c51b6faf
open ShrincsGolfCandidate.M_f036f3a7685add3e.AggregatePanel
open ShrincsGolfCandidate.M_8a4e1aa34c73ca93.AggregatePanel
open ShrincsGolfCandidate.M_624253bdba3d15b5.AggregatePanel
open ShrincsGolfCandidate.M_d5e4191c638e09e0.AggregatePanel
open ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong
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
-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000

noncomputable section
namespace AggregateTerminal
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.RootCharge
open AggregatePanel AggregateOffers AggregateRing AggregateRing.Strong AggregateMoment

noncomputable def family (b : Band) : Owner → Family
  | .u16 => Chart16.select b.start
  | .u32 => Chart32.select b.start
  | .u64 => Chart64.select b.start

noncomputable def price (b : Band) (u : Owner) : AggregateOffers.Curve :=
  panel b (width u) (family b u)

theorem sound {d : Plan} (h : d ∈ scheme) (u : Owner) :
    Tracks d.band (fun q => untinted (width u) q rootFee) (price d.band u) := by
  cases u
  · exact Chart16.ready h
  · exact Chart32.ready h
  · exact Chart64.ready h

end AggregateTerminal
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000

noncomputable section
namespace AggregateRatesBook
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window
open A156.RowsClosed.WindowSound4 (Hit Line)
open AggregateOffers AggregateMoment
open AggregateCurve (Series along along_pos along_le)

/-- The branch tests use the pinned hit alphabet. All references are to
polynomials on a whole interval, with identical polynomials stored once. -/
structure Book where
  pointers : Tab Nat
  words : Tab Nat

/-- Adjacent polynomials share a word. A zero monomial ends the current
series, including when an empty series occurs at the first offset. -/
noncomputable def readSeries : Nat → Nat → Series
  | 0, _ => []
  | n+1, p =>
    bindN (Nat.land p 4294967295) fun w =>
    if Nat.beq w 0 then [] else
    (Nat.land w 31, Nat.shiftLeft (Nat.shiftRight w 13)
       (Nat.land (Nat.shiftRight w 5) 255)) :: readSeries n (Nat.shiftRight p 32)

noncomputable def Book.series (f : Book) (word i : Nat) : Series :=
  bindN (lane 16 word i) fun p =>
  bindN (f.words.get (Nat.shiftRight p 7)) fun v =>
  bindN (Nat.shiftRight v (Nat.mul 32 (Nat.land p 127))) fun z =>
    readSeries 8 z

noncomputable def Book.prior (f : Book) := f.series (f.pointers.get 0) 0

/-- The two series carry the base price and the initially exposed branch’s
full price. Retained and reset histories agree on their destination. -/
structure Entry where
  key : Int
  role : Nat
  pin : Nat
  main : Series
  deep : Series := []

noncomputable def Entry.toOffer (b : Band) (a : Entry) : Offer :=
  ⟨a.key,a.role,a.pin,along a.main b,along a.deep b⟩

noncomputable def Book.entries (f : Book) (row d a count : Nat) : List Entry :=
  if Nat.beq count 0 then [⟨0,0,0,[(0,Q192)],[]⟩] else
  bindN (f.pointers.get row) fun word =>
  bindN (Nat.add (Nat.mul d 11) a) fun t =>
    let p := f.series word
    if Nat.beq count 1 then
      bindN (Nat.mul t 7) fun k =>
        [⟨1,1,1,p k,[]⟩,⟨2,1,2,p (Nat.add k 1),[]⟩,⟨3,1,3,p (Nat.add k 2),[]⟩,
         ⟨-2,2,0,p (Nat.add k 3),p (Nat.add k 4)⟩,⟨-1,2,0,p (Nat.add k 5),p (Nat.add k 6)⟩]
    else
      bindN (Nat.mul t 3) fun k =>
        [⟨4,1,2*count,p k,[]⟩,⟨4,1,3*count,p (Nat.add k 1),[]⟩,⟨-1,3,0,p (Nat.add k 2),[]⟩]

noncomputable def Entry.matches (f : Line) (a : Entry) : Bool :=
  f.key == a.key && Nat.beq f.role a.role && Nat.beq f.pinBound a.pin

noncomputable def buy (x : Nat) : List Line → List Entry → Bool
  | [], _ => true
  | _::_, [] => false
  | f::fs, a::as =>
    if a.matches f then
      AggregateCurve.check a.main x f.amount && AggregateCurve.check a.deep x f.deep && buy x fs as
    else buy x (f::fs) as

theorem funds_nil {x : Rat} (xs : List Offer) : Funds x [] xs := by
  induction xs with
  | nil => exact .nil
  | cons a as ih => exact .skip ih

theorem adequate {b : Band} {k : Nat} {fs : List Line} {ls : List Entry}
    (h : buy (max 5 k-b.shift) fs ls) :
    Funds (b.atPoint k) fs (ls.map (Entry.toOffer b)) := by
  induction ls generalizing fs with
  | nil =>
    cases fs
    · exact .nil
    · rw [buy] at h; cases h
  | cons a as ih =>
    cases fs with
    | nil => exact funds_nil _
    | cons f fs =>
      rw [buy] at h
      rw [List.map_cons]
      split at h
      · rename_i hm
        simp only [Bool.and_eq_true] at h
        simp only [Entry.matches,Bool.and_eq_true,beq_iff_eq] at hm
        exact .charge ⟨hm.1.1,Nat.eq_of_beq_eq_true hm.1.2,Nat.eq_of_beq_eq_true hm.2,along_le (b := b) (q := k) (p := a.main) (v := f.amount) h.1.1,along_le (b := b) (q := k) (p := a.deep) (v := f.deep) h.1.2⟩ (ih h.2)
      · exact .skip (ih h)

noncomputable def seesHead : List Hit → Bool
  | [s] => Nat.beq s.free 2
  | _ => false

noncomputable def label (hs : List Hit) := (findHitIdx hs).getD 0
noncomputable def slot (p : Nat) (head : Bool) :=
  if Nat.ble 49 p && head then Nat.add p 3 else p

noncomputable def loss (inc : Bool) (i : Nat) (t : Tag) := min 4 (i+(t.take (if inc then 1 else 2)).sum)
noncomputable def hot (inc : Bool) (t : Tag) := if t.length < 4 then 10 else costly t (if inc then 1 else 2)

noncomputable def Book.tariff (f : Book) (b : Band) : Tariff := fun inc i t hs =>
  (f.entries (slot (label hs) (seesHead hs && (t.head? != some 0))) (loss inc i t) (hot inc t) hs.length).map
    (Entry.toOffer b)

theorem proper (f : Book) (b : Band) : Proper (f.tariff b) := by
  intro inc i t hs z hz
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
  exact ⟨along_pos .., along_pos ..⟩

theorem label_at {p : Nat} (hp : p < 52) : label (hitTab.get p) = p := by
  have h : (List.range 52).all (fun i => Nat.beq (label (hitTab.get i)) i) := by decide +kernel
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h p (List.mem_range.mpr hp))

end AggregateRatesBook
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

noncomputable section
namespace AggregateRatesBook
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window
open A156.RowsClosed.WindowSound4 (Hit Line feesClean refinePair)
open AggregateOffers AggregateMoment
open AggregateCurve (Series along along_pos along_le)
open AggregateModel (penalty DebtFits)


theorem retain_head (j q h m : Nat) (hs : List Hit) (v : Bool) :
    feesClean j q hs h (seesHead hs && v) m = feesClean j q hs h v m := by
  match hs with
  | [] | _::_::_ => rfl
  | [s] =>
    by_cases hv : s.free = 2
    · simp only [seesHead,hv,Nat.beq_refl,Bool.true_and]
    · simp only [feesClean]
      unfold refinePair
      simp [hv]

noncomputable def canUse (j : Nat) (hs : List Hit) : Bool :=
  if Nat.beq j 36 then hs.all (fun h => Nat.ble h.offset 1) else true

theorem lastShape {j u : Nat} {g : GridProfile} (hg : g ∈ gridCatalog (kind u j)) :
    canUse j (hitTab.get g.hitsIdx) := by
  unfold canUse
  split
  · rename_i hj
    have h : (gridCatalog .last).all fun r =>
        (hitTab.get r.hitsIdx).all fun t => Nat.ble t.offset 1 := by decide +kernel
    rw [Nat.eq_of_beq_eq_true hj] at hg
    exact List.all_eq_true.mp h g hg
  · rfl

theorem hot_range {t : Tag} (ht : t ∈ tags) (inc : Bool) : hot inc t < 11 := by
  have h : tags.all (fun v => decide (hot false v < 11 ∧ hot true v < 11)) := by decide +kernel
  have h' := of_decide_eq_true (List.all_eq_true.mp h t ht)
  cases inc
  · exact h'.1
  exact h'.2

theorem hot_agree {t : Tag} (ht : t ∈ tags) (inc : Bool) (m : Nat) :
    cold m t inc = hFromSlot m (hot inc t) := by
  have h : tags.all (fun v => decide (costly v 1 ≤ 9 ∧ costly v 2 ≤ 9)) := by decide +kernel
  have h' := of_decide_eq_true (List.all_eq_true.mp h t ht)
  unfold hot cold hFromSlot
  split
  · rfl
  have hx : costly t (if inc then 1 else 2) < 10 := by split <;> omega
  rw [if_pos hx]

/-- One interface for window prices. The parameters are a word, a loss
class, the capped hot count, and the head, in that order. -/
abbrev BillAt := Nat → Nat → Nat → Bool → List Line

noncomputable def faithful (q j : Nat) (F : BillAt) : Prop :=
  ∀ p, p < 52 → canUse j (hitTab.get p) → ∀ d, d < 5 → ∀ a, a < 11 → ∀ v,
    let m := max 2 (q-d)
    F p d a v = feesClean j q (hitTab.get p) (hFromSlot m a) v m

noncomputable def approved (x j : Nat) (f : Book) (F : BillAt) : Bool :=
  (List.range 52).all fun p =>
    let hs := hitTab.get p
    if canUse j hs then
      (List.range 5).all fun d =>
        (List.range 11).all fun a =>
          let test := fun v => buy x (F p d a v) (f.entries (slot p v) d a hs.length)
          test false && (if seesHead hs then test true else true)
    else true

theorem bought {x q j p d a : Nat} {f : Book} {F : BillAt} (hc : faithful q j F)
    (he : approved x j f F) (hp : p < 52) (hu : canUse j (hitTab.get p))
    (hd : d < 5) (ha : a < 11) (v : Bool) :
    let m := max 2 (q-d)
    buy x (feesClean j q (hitTab.get p) (hFromSlot m a) v m)
      (f.entries (slot p (seesHead (hitTab.get p) && v)) d a (hitTab.get p).length) := by
  dsimp only
  have h := List.all_eq_true.mp he p (List.mem_range.mpr hp)
  dsimp only at h
  rw [if_pos hu] at h
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h d (List.mem_range.mpr hd)) a
    (List.mem_range.mpr ha)
  rw [← retain_head _ _ _ _ _ v,← hc p hp hu d hd a ha]
  have z := h'
  simp only [Bool.and_eq_true] at z
  cases hv : seesHead (hitTab.get p) with
  | false => exact z.1
  | true =>
    rw [if_pos hv] at z
    cases v
    · exact z.1
    · exact z.2

theorem sufficient {b : Band} {j : Nat} {f : Book} (u : Nat)
    (h : ∀ k ∈ b.indices, ∃ F, faithful (max 5 k) j F ∧ approved (max 5 k-b.shift) j f F) :
    Sufficient b (kind u j) j (f.tariff b) := by
  intro k hk t ht r hr
  obtain ⟨F,hc,he⟩ := h k hk
  rw [← gridCatalog_sound] at hr
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
  have hp := gridCatalog_hits_lt _ g hg
  have hd : loss g.inc g.i t < 5 := Nat.lt_succ_of_le (Nat.min_le_left ..)
  have hm := hot_agree ht g.inc (max 2 (max 5 k-loss g.inc g.i t))
  have hv := bought hc he hp (lastShape hg) hd (hot_range ht g.inc) (t.head? != some 0)
  dsimp only at hv
  rw [← hm] at hv
  unfold Book.tariff fees
  dsimp only [GridProfile.toProfile]
  rw [label_at hp]
  exact adequate hv

end AggregateRatesBook
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

noncomputable section
namespace AggregateFinalWindow
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowGeom A156.RowsClosed.WindowSound4
open AggregateLate (Input Valid wide deep wide_eq deep_eq)

/-- After date 27 the geometric variables reduce to the number still available.
In particular the deep fallback and the option to retain an earlier exposure
are both absent. -/
noncomputable def cost (l : Input) (e m : Nat) :=
  let a := divCeil (m*Q192) 2048
  let b := divCeil (m*(m-1)*Q192) (2*2048^2)
  let d := if e ≥ 36 then 0 else divCeil (2*m*(m-1)*Q192) (2048^2)
  (a,b,d,deep l e m false,deep l e m true)

variable {l : Input} {e m : Nat}

theorem cost_eq (hl : Valid l) (q h : Nat) (he : 28 ≤ e) (he' : e < 37)
    (hm : 2 ≤ m) (hm' : m ≤ 79) :
    cost l e m = componentsClean e q h m := by
  unfold cost
  rw [deep_eq hl q h he he' hm hm' false,deep_eq hl q h he he' hm hm' true]
  unfold AggregateLate.bill componentsClean
  simp only [if_neg (by omega : ¬ e ≥ 37),if_pos he]
  split <;> rfl

noncomputable def splitPrice (l : Input) (e m mode : Nat) :=
  divCeil (mode * wide l e m false + (2-mode) * wide l e m true) 2

noncomputable def sole (l : Input) (e m mode : Nat) (fine : Bool) : SingletonBill :=
  let v := cost l e m
  let c := pinPrices e m 0
  let w := splitPrice l e m mode
  let y := min v.2.2.2.2 w
  ⟨immOne mode v.1,immTwo mode v.2.1 + cTwo fine mode v.2.2.1 c,
    cThree fine mode c,if fine then y else min v.2.2.2.1 w,y,false⟩

theorem sole_eq (hl : Valid l) (q h mode r : Nat) (fine : Bool) (he : 28 ≤ e) (he' : e < 37)
    (hm : 2 ≤ m) (hm' : m ≤ 79) :
    (sole l e m mode fine).lines = singleFees e q h m mode r fine := by
  have hn : ¬ e ≤ 27 := by omega
  have hh : pinPrices e m 0 = pinPrices e m (min m h) := by
    unfold pinPrices
    rw [if_neg hn,if_neg hn]
  unfold singleFees
  rw [if_neg (by unfold fallback; simp [hn])]
  unfold singletonBill sole splitPrice wideSplit
  rw [cost_eq hl q h he he' hm hm',hh,wide_eq hl q he he' hm hm' false,wide_eq hl q he he' hm hm' true]
  simp only [decide_eq_false hn,Bool.and_false,Bool.false_and,Bool.false_eq_true,if_false]

noncomputable def plural (l : Input) (e m mode : Nat) : Charges :=
  let v := cost l e m
  let g := wide l e m
  let z := if mode = 0 then g true else if mode = 1 then divCeil (g false+g true) 2 else g false
  ⟨jointImmediate mode v.1 v.2.1,v.2.2.1,v.2.2.2.1,z⟩

theorem plural_eq (hl : Valid l) (q h mode : Nat) (he : 28 ≤ e) (he' : e < 37)
    (hm : 2 ≤ m) (hm' : m ≤ 79) :
    plural l e m mode = perWindow e q m h mode := by
  unfold plural perWindow reverseWide
  rw [cost_eq hl q h he he' hm hm']
  dsimp only
  rw [wide_eq hl q he he' hm hm' false,wide_eq hl q he he' hm hm' true]

noncomputable def bill (l : Input) (j m : Nat) (v : Bool) : List Hit → List Line
  | [] => [⟨0,0,0,Q192,0⟩]
  | [s] => (sole l (s.date j) m s.mode (refinePair (s.date j) s.free v)).lines
  | x::y::zs => manyFees ((x::y::zs).map fun s => plural l (s.date j) m s.mode)

theorem bill_eq (hl : Valid l) (q h j : Nat) (v : Bool) (hs : List Hit)
    (hm : 2 ≤ m) (hm' : m ≤ 79) (he : ∀ s ∈ hs, 28 ≤ s.date j ∧ s.date j < 37) :
    bill l j m v hs = feesClean j q hs h v m := by
  match hs with
  | [] => rfl
  | [s] =>
    have hr := he s (List.mem_cons_self ..)
    exact sole_eq hl q (min h m) s.mode s.offset _ hr.1 hr.2 hm hm'
  | x::y::zs =>
    rw [bill, feesClean, chargesFor]
    apply congrArg manyFees
    apply List.map_congr_left
    intro s hs
    exact plural_eq hl q (min h m) s.mode (he s hs).1 (he s hs).2 hm hm'

end AggregateFinalWindow
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

noncomputable section
namespace AggregateFinalWindow
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowGeom
open A156.RowsClosed.WindowSound4 (Hit Line feesClean)
open AggregateOffers AggregateMoment AggregateRatesBook
open AggregateLate (Input wide wide_eq)
open AggregateCurve (along along_pos along_le)
open AggregateModel (penalty DebtFits)

noncomputable def finalDates := [30,33,36]

noncomputable def tariff (f : Book) (b : Band) : Tariff := fun inc i t hs =>
  (f.entries (slot (label hs) (seesHead hs && (t.head? != some 0))) 0 (loss inc i t) hs.length).map
    (Entry.toOffer b)

theorem regular (f : Book) (b : Band) : Proper (tariff f b) := by
  intro inc i t hs z hz
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
  exact ⟨along_pos .., along_pos ..⟩

theorem bounds {j p : Nat} (hj : j ∈ finalDates) (hp : p < 52)
    (hu : canUse j (hitTab.get p)) : ∀ s ∈ hitTab.get p, 28 ≤ s.date j ∧ s.date j < 37 := by
  have h : finalDates.all fun t => (List.range 52).all fun i =>
      if canUse t (hitTab.get i) then
        (hitTab.get i).all (fun s => decide (28 ≤ s.date t ∧ s.date t < 37))
      else true := by decide +kernel
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h j hj) p (List.mem_range.mpr hp)
  rw [if_pos hu] at h'
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h' s hs)

/-- All comparisons are over a whole interval. The hot count has already
been eliminated by bill_eq. The mask of pending events enters only in the
selection of a singleton that sees the head. -/
noncomputable def verify (l : Input) (b : Band) (j : Nat) (f : Book) :=
  b.indices.all fun k =>
    bindN (max 5 k) fun q =>
    bindN (Nat.sub q b.shift) fun x =>
      AggregateCurve.check f.prior x (wide l (Nat.sub j 1) q false) &&
      (List.range 52).all fun p =>
        let hs := hitTab.get p
        if canUse j hs then
          (List.range 5).all fun d =>
            bindN (fmax 2 (Nat.sub q d)) fun m =>
              let charge := fun v => buy x (bill l j m v hs) (f.entries (slot p v) 0 d hs.length)
              charge false && (if seesHead hs then charge true else true)
        else true

variable {l : Input} {b : Band} {j : Nat} {f : Book}
theorem range (hj : j ∈ finalDates) : 30 ≤ j ∧ j ≤ 36 := by
  simp only [finalDates,List.mem_cons,List.not_mem_nil,or_false] at hj
  omega

theorem resets (hl : AggregateLate.Valid l) (hj : j ∈ finalDates)
    (hb : b.start+b.len ≤ 80) (h : verify l b j f) :
    DebtFits b j (along f.prior b) := by
  refine ⟨along_pos ..,?_⟩
  intro k hk
  have hq := (Band.limits hk).2
  have hj' := range hj
  have hc := List.all_eq_true.mp h k hk
  rw [bindN_eq,bindN_eq] at hc
  simp only [Bool.and_eq_true] at hc
  unfold penalty prior
  rw [if_neg (by omega : j ≠ 0), ← wide_eq hl _ (by omega : 28 ≤ j-1)
    (by omega) (by omega : 2 ≤ max 5 k) (by omega)]
  exact along_le hc.1

theorem tariffs (hl : AggregateLate.Valid l) (hj : j ∈ finalDates)
    (hb : b.start+b.len ≤ 80) (h : verify l b j f) (u : Nat) :
    Sufficient b (kind u j) j (tariff f b) := by
  intro k hk t ht r hr
  rw [← gridCatalog_sound] at hr
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
  have hp := gridCatalog_hits_lt _ g hg
  have hu := lastShape hg
  have hd : loss g.inc g.i t < 5 := Nat.lt_succ_of_le (Nat.min_le_left ..)
  have hc := List.all_eq_true.mp h k hk
  rw [bindN_eq,bindN_eq] at hc
  simp only [Bool.and_eq_true] at hc
  have he := List.all_eq_true.mp hc.2 g.hitsIdx (List.mem_range.mpr hp)
  rw [if_pos hu] at he
  have hv := List.all_eq_true.mp he _ (List.mem_range.mpr hd)
  rw [bindN_eq,fmax_eq] at hv
  simp only [Bool.and_eq_true] at hv
  have hq := (Band.limits hk).2
  have hm : max 2 (max 5 k-loss g.inc g.i t) ≤ 79 := by omega
  unfold tariff fees
  dsimp only [GridProfile.toProfile]
  rw [label_at hp]
  apply adequate
  rw [← retain_head]
  rw [show (group (max 5 k) t g.inc g.i).m = max 2 (max 5 k-loss g.inc g.i t) from rfl,
      show (group (max 5 k) t g.inc g.i).head = (t.head? != some 0) from rfl]
  rw [← bill_eq hl _ _ _ _ _ (Nat.le_max_left ..) hm (bounds hj hp hu)]
  cases ha : seesHead (hitTab.get g.hitsIdx) with
  | false => exact hv.1
  | true =>
    rw [if_pos ha] at hv
    cases t.head? != some 0
    · exact hv.1
    · exact hv.2

end AggregateFinalWindow
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 29000
set_option Elab.async false
noncomputable section
namespace AggregateFinalWindow.Pass0
open A156.C4 A156.RowsClosed.Calendar8.Grid
open AggregateRatesBook AggregateRing.Strong AggregateLate

noncomputable def price10 : Book := ⟨Tab.ofList 0 6 camusNats% 4939 "sCYZTmhuV4y5A2BXLAwDgtEtwMX[tmP.d96Dv10=1>yHn!*LEi(4s0ats;7juS!+ww*ns2xjA]6&;DHb4lORTsZEE>8!&z,l![LTRdp1zwwE4g,OW,t8*@%ZRhC4vAfijjI2**@Kl(o_j$U44rX?q)8Tt|Tb[8e^uvtkz>[0g.CbM4iX;wMy4q]zC5F|bF,|#Q|Da,[8y0]YbKGvz^Xl.lJMis>)VxSsF_T&^Bk8T:_N>xbKNA,EBCcr95ND[P5eJD7)1W&+f7cRN6++HB7lQ[g:,59Gd@!UE1@!Yvt]i74FIcE#zI(h+F_bV%pt$Q+t2GeBu%BzcaNs5V>o#mS9>y1^Cec)>N1zIl|1zJg1,,BQ7Nm0goNOl]nNm.9(Dk5f+4lOG=#ubVUNbX!1o&SV=vdD!)PjKav>gtwW3[(Mi=??7j0|QAd0f<eY0VVjlo?k)XmwDb%:>1F_%82JaQR>&skm)Pi_oq$2[#*dHT?t1,dm9qRI$:#rmcj,MKGjFEBvwl^tdV:%^8?45d2VDc6.oe*0c,AQ6*JDRBG1&D6&!s|XO?m9GRVC:=xRdIXNc2kEI1Jtr+W!eZF,|[GO2j)qKG0>_3fF3RO[PaqKG.3(lQng^x3!Lir0[>ASlsoon36|m7DLq,Re6lP=7B&P<Chx$6dAtQ3j9j3fm9U:wdb;+YZMBa;7i$R_*ipsW^=&S$1|zJ=Q7n(]8h3(FuKlST0fiWFHt*wnn1f5d[VZ;mZ!gs_Hu45|,j?+0)]$bO2MH&(i[Y+i2!F;U*dWfeHa=k?f_q_s((4be8]424m]r5yCMXbJqcT0A];mV@B|(4zU1m+zZS:8|$obp,fEIBJ|h3E$?11a<6gS+Tm,vVqwZ:KwzV(WmUB+oLa6F+qNI9bf91IA8Sz1r=om|gG(#n+|I590+d*qb#ekbi4e8ic>2NEj@DM[?Cm2K]u,FHJ0SSr:OCTUSD!5(1EFM?eFJZ:fr>JWk*000Z)ESJ0As:WAL$4Ew0DO#wm1QhusFxTO&e:<J+Xm8G><*hc6Sl9JsyHcC>]QbsNB*KlCa:Mn|Eu!J)3G|P]qoETN9Wj>[nglLnxiiPS<sF)t#)tR]G9LR).CFrquS&VkM:>N*H<Bj0ECXi_eKNsyhC@",
  Tab.ofList 0 4 camusNats% 10155 "RIWu>37Dh+rT.gM3RE>4Ae*cX8K3^MK?1%*Stsh9nx;]M#hVvfdzl&Vy<>OfxuS08L%E%QT6p]Xk4y4p7WXteGL53Ox*J@DcPCqzBF_(C:fN1&_GH?Pxl75+ELft!v6hv!f2gYKxj2|PGtbq9r>z6GeZceziaI[RcVTwf:5EOY1#V%=(+[>odNu]Anv:N?@SfS@52OB2iapIsqC8?iuqY1QWBYb^*_]Gu$x,PJTQPBGuA0_Aq_G[b0P!C>0clVZhm]m!hsnrwB4>*b@mCAJtHJ+eK|HIOI,^7z8pW!*8s]ct*zGoN]G).%xipUmK<|*SntX&qDP,UEx3#47o2&E2C=dY+1lr&NCZY$Sx>Qk_^4_V<MPl7#4,dXnvWsN(wQ*)Mnv>=1>)ijDVwLMwl<yww&O=%FWjzeZlIodBm*JD8K.bNK,3[#tN(^mb<fUMmf$bTS^gmTob_WfGeq1cJMVT@tCDH6&4;6krt,hSd>C,|#lqM^h@1_c(%m1.wLoHbCify>mbJeUSbY[>xA2IC&Hyf>+^fddhu2B9D*$zGOu!iG:ktoGrT5wq=t6ZZV5U|?:2;rPOjC*ws^cIIVbxPjes4p:aYvq)H8mnU[q|0arw_&Ej=R[M9ZVrF2h,%8xp!AJUufWlXrN_=crby]Rn$YPkYh+b:DUGz,fu]L5s.e5_l^f,I#.a1@cfxPDe=ePk7foTqKsM$#ej>V;A5p@YJ3vGT67HV0w=MC0sLCQo&M9q1CIx%_NZ&%tezrzI(b3!iApj5>WOV^2vGXuiu_M<e!IJ0y]2HUYU&tttwGqZqwV7Zgd(p]_+8,nj%gXteqw<]UfiA2hmU.2Bi=:>)BO*&0.pO&kK!Lvv4dsu3@S0mn*PPg[V[?Q=aU8Dpl&fFN,]%NIlCY_6G;frQ!hg8@89QZ7vv+M+Eb^cMZ=R1_orw>dKT67+_Mfr!Ngu,B@KqXDR]EvG:gl>SW^[LPJo:%o.:%|oHOWGqrv#4aEO|+z.^:i<gG%EF;*?iUKX|3rsAO@yw%WfgWGV&H,mEJ!*7%gj&NxLndwe>XSW3Z8_5VHD.&_UZa?n7eWxN4Z8I8BX,R*%uO,];UIP(DnQAMRl&Ik$@Mmi:QwI>c(L]k3P]|Z;INH6.C(vnQb(6be]>]deMwsciBd(^WFw_EU$OP2:eAeMCe:tPWsl81$Y7*.>lg*g(e_bjFUSW*Vhf*zJ.sC#tAR_Ot;t0ab<BUty<A^ZMVhy+&dcH3^Gk[1EDu_rDg*;!45djXQ;kh1O?8oa$V.G#ohw<aDVq9.x0WNTQHoV3maPRfI&6jJ_%P5E$#iue[cJfD6|ko^AX%7uKcdQ|Z58j%2UrE1)&Tjxg#ivQ?ih;V#|MWrOi^>*w8%:09U]r:[!i5Vmf<PqkZ_GG.bLNmtnJBz+4I!Fj04Ax%Wen9nyXU$@YlU+)gV<M2c!(5Ur1<+%E.G)yIcB1<Y=ikUc5d%|EY5#,]e^yiMPFoT!OBV8KDCbFMpe)!Eg8;@TpW;R8y)$1q&4+vcIF=x.joBb0WJ9wU%EWqCZqTrzod&#,PA1p]p_<V!1g]GS:@=2p,9(_n>.xkGu_&BEV7X56KkWa$t=k)F9>DOiOv0vsW;G<fp8(vKPcgw|y)l1!2>Vddh(tkxH5l0A+P|HD>3D5t<)?OO)!olbXz]Vn(l*SJQ,@os$7Ym,w7E*9?&)%6KXq@L5Z*Xkl6wXpKX#uc;w+,dP[IuzN*VHyNb,?<EZ5v]b2,w1@:iW3tNT5L%3rv<)RhSO[8,zri%6LEcJZ68&8DqUXI)dvCH3yCxFXgs?%q.APB7J25^ZhSw8m<A,+thz&[Kwc1TjyJJUl_nhF)[m4J2km>FA)w@,er|bAph*gOD5pDBZ@,$L,*cP5FudQ2Z5E$9l<WEcTiV8RN>.HnjmDMSU>!Nej|70[|pBSDKvu.c7zaH:2MEcdz1t>.8WKKY+Gr8nUh8q_PE_>2Us+Vm8d*m+F&=kX@lMkYK60G?jMP@vl[(UY,#!IU_v#a6Py(B(C@^DOnN6kU1M4kU,dK:|Bv<hx9LeBZ65!_UFedRGV%$1ttmU*MWp7*B6VzX5KV$60=W1iGVS_mSOtSTv_Mt)co)I:+:6EjUs$WG62b8,RWde#lohBI,m)xW<bF78*SM)E:$p6cTQ]BOAA#*O1,Q;6?b+Ay4R4^:8Now^Q#doJnl]1@Ckm@>Y]trC$634f)T[JqB6mT,VREhxkWes;161agrs@uAiRXB)Rjdyi=pqw)4!4NhRUoY&IdXy5,iO3I[t@C9X#]r;UwbhdNV#4@(3h[2irP_]1E&8pQL*2bN9ySU!8ujULgs2*y;TC(frApbX:^YBV)>gpl_trgUiR7RQwP^5^f2)h!IX$oQ=]M1kI4)9KRF!@>:i$Fte6AV[<Ok]%xvIp(#W=BW@smI7N[3ejh3wI,xbr,xCnT3;z=$6v&&k)9E?q4X=&fY96Ak8kt@|y,$afvh.e(tRGny:6COZmxv%;y*4Rw$y3|Nog!(zYBTyt4)c1!LX7#>0=1uU&_Z(?;x1K9f9:vMiwvttltO.5kFG.5^w.I^C48+iw<I;9_HS&3J?dl<L$9f5p@9UfeEsTF77UiQR=NGd18ugDC+3<%JoA%1APXoJ4JyGoZ1Na_P[T1eYe%u7OMuL9FZ,X%]|*l<Zv;eWVmQ_ym8j!)_pWVn]Td=xs.<@P2a4h.)(b8sQtuE:nk+mhod3&k#OwAZKobHc]L8SzMFxpQc3#>fo6d+%qEt4?C8;^94KiMjL2=wXnGs3vUd$zSxU(ELL>T0d900ENjJq3Y5zbb|2,@=nV4nft%m#*aYEe@O<x&Us,=S]p$q)LB,9+zOY=j+7bWrVJ<p?Wm$okG%8Yw?rYny]6fIMNo1t)SRcCn?_sRkLNE:4CPva;MpaIMiIKB#bk8SMpydWkzz:P.g=>ze*cAT7a=k%+adO&fwgT*HL;ZLv&#wrZ%mlr*zMA0s7K1X]zjhUjLoq_no%C3[Q0EXUVC1BSu0aBY<Tb!um|rsF5AsSo+0^A=tk:HLB%j>wrg31s]7!T1&WC,NbP66JK,?:Z3^e)60tSQ;KyJF<=<O?wGD&=gneGAeJ|y.#cr=Qi0pAc(APlfFl^kOF_u%:&:1tKR:e8eoCdt9OqR,zBmaZwoU[^fEx>Rj8!Jk1AQOdMMa]rZmu[qY[Nl.EHp>vjZI^?$+Lf^:PT^$.bnN?ULl&6A%h*0MF.|_,=GFY18QhlFEnWrSp*Yr+CBm0>;|A)vFnFE!LjX8kR]H!f*TLZ9zRtW$x@=(y0fGc2sAQUet(jS+bf4Se$y8V2R9RSiDQ6siDiU&^D^.,NI:2)VXD#r0r[=k5oB|cD&lX@Zh7=w+:f%18@<W,3V,vXQq4|2=7FpGudT%D)Oi1j)k,V(.?7nlA6m#>uVHUr[Va]JOM$s2W3A9VLbrHqK+$#cPq&+rEf9%j*%+X0<?kx2fcKZr]<PwYK;1cZm2(1k?w9&wZ88xFV[4w9NQGGb,R_UwxhPBiksvgwmIze(ohxi=AX4PoSPO(tPx]pa^URKvb!2cKLd5P$@eIMHEYYEq<nGScsNpIsF1<TDlKh3y;Jb@q2mR4clZBTimw8Csa_YlLQ$P6i@s5A9U5J;daGH4q2i,CoSO)7io!BqdJO)>J<OW2wDI6vFHqy0k.>scio9x^._Q0l9bnreTd9B;ul%QSKIos1sUik$[9]Rhi$1N<(TFmAI>]p)<Vc&qQ>K)qNaDf_!B<;=.<1UETkFb|Vd=cr,#*zZ9y@>Q#ja!baP<MVv4S#S7,8k^@|:r71m0I?ui7<u(]MYHnOKTHbta6U6ejTijQ0ZIsKak3L^9cbKA8+CD3@a6Q3C$IC$;<]y%UZPe]Bw[RtIjQNI!F@V6fhqXP,A1rGpfPE;gV#>5l75cI;8q7Yk|951qeD9A;M9M7nH9Uat]][kf*kKMV;aJSaKR+^kReGV_ksi<84n290RS>m!k$BYoeHx4dQ;.hjn;>)PG&&dbg,H_,HMD@V(^I^I+xav$&y(;I]5_PCZuAq4lQW7|g;8?dmxP$)lN6&GT&#H(A@Wa*opuX7):*yKy#F2ospjQacN^^&+TAahWCU?ya6Mfg*i4p@2iJv%dbEKnoJv;R1AZL2Udf+c[os9Z9T.x!:r3G.aZM|[jj*tPnUPKlbNo|<e5R9tsi+6o:9e,o%LXbZqI:$OM!+^LZNTNS^9#qj^*VY]ltU5yf>w:?,HuqQsHY4Mqk+A0mYCXnf5<*Q|%+<vp3Gx1Vo<fMw,SpWs^.@XBWvC+b]en;v^fj^Cq)f:|#p9k()M2)#Lx%5upnzz]HwwCl|,voDw8B2LCfHLWdK.bG.Lt]GqVz)WL,|79Qx>8vjM2*]Aw?rHquV*#698E?$F4Ge2HtI,Hmx8fYr_lw^2jfr*^=v8,ncsG2dH7BCx$tQ6dlL>wNWFT]^7fW7AD2),B;&$NE8C1B3tOWbA>%rh*m?7E]gLkU84SY,]sPjlU,lPl]y@rQrhOAl[@GTP#RhU*CPq:&eu%POZGduvX2jmYhl2d5QIOfl^qz<do)@#mxjQzq#X?3CZ6Ieu(GYT]%,tXLC5?Acn0,@Q*XZk3dW)b32sc<d@k?4iU3K)Hnma^;hM0Od;jf5K*E5rfHuMPE3opOOG&klcK7j_OwKzgHKQIYRdCjcw_2flh#f3Q,We.jk^,HERgWSQOhE:b).vp])uaK.$,MGy5c>;s6?rMC:.#B|qrWY@!]6CNbB6WQhtyuEQ:+Bw&M]%.dq6q<NeY$$QgVW!Es[7_Z]4k%)YPd$yoS>WtX%,2vc^E)07n#[Bc=ifu*8#g2,0&Go,!T51NYC,C;6[h_bXsKZb27r$Q%9]#9y^.Ouw<QesO037vae[vkKDJhW|dK[=Aw9t%Smi1v,so7)>#gJk(^+GEtU!C8*&xQ_OoJ+,>WD)roPHMs!A]gOpD$[:Y,PO.>Y2LLCydn3+y4wUki2BHaFgJKKNh!h@mI^!nJ3OCrY1hm7<BzlzTEbsMmo&lPouW:52kga@JZpqJEy,4G9I#ID=Z#M$X^Qt=xmNMT7pBRnZkcbWU[5V2ES.;lxpdX$9,V=Af[(9A4Z>elRYN)Orcx<&aVLce[5N%.q7,1^i*tZ4Xn^C4YqH<o*8#A9,;Vu44loxBq[SLzdA*y9_;8cQboY67e4RxnDA5xcdEe"⟩
theorem paid10 : verify shared band0 30 price10 := by decide +kernel

noncomputable def price11 : Book := ⟨Tab.ofList 0 6 camusNats% 4951 "M==**f%U(2wbAV5&u@]+HlTSvOe0M9ni]bTjFqi24|UYNkxp3RuGpBZxuyJXMs*T;W6;80Kow(=l#CJ89+kyC]A<W!8wwHyAu<1&wOWSnrU*6WwEieMQoO4xvGqo81ZU3wK@G6hny(T^[*|l3g!=jIWWX@FeERaX(v|iaiDP4IshHm:d?KNJebpI1mQnvhRZMphiaTC88cmN;o;@z]*ZpC>u^V+Zh?9a6bH^>31Zi]D:.^6BG?IUM!?#Q1%(dO]Wnh0;_5MyLs8iE56yevzs.EU(0A*vTr6lI?rFDOndMR+QlKw.Yo$F[u$hB%O$KmjB>Xn;jS8;K*;wgSQetXOc_PK@|P)uwJbCSwH%U!)nlX>^2#6zUb1[%@|SgtZp*N(dBY.r%Ex^06[vkYGSo)9(1O+^|V%6zWb(n<lIIModa9vWXz(8vDB.z=uFT6vl|%08oA&IPaYvSw@<!eReL.k]PAo]E@nrbOaC<sqJ$pgb=r0F,kG%02*$1nvM.We|XKKGu<jna2#5%FKgGkJn|+6I7#Fs$MF%aO;yt5hV=;je7CGgUCzA0%ZoX(H;.jO$mdl9A.C]SD)WAxse6;k:LEqhrwe>BaXZQ3qlLj4|9(sdY3dzv,9$.aT.gqI5Xw(R)zxvegr6Zd(U^&;OOgSc|]!SoWE[ATPl9LK!*|BtD!M&TPl8Q,VGRAS8zFa:]6.mlP6WNRH87xjJdph(@4H7;bcK?+vv]=RK.nq0<xwq2gc+pv,*J@Y]x(lC:k2x+IGg#S^c_mIf9NMpi<=U7kJH6Wh+QH.Ki<XPcpjtmgOa4>tfMa#_LjC02POLv3]k90@k%xbssfG#z0T)9mljC(=)v73LVS55)C|EOJ,H&o637FO0h2|#DnZm#$8T[*r6(&f9#I&RMex2f|+sq,@F1W.qXdf^eW:Lq:bzu1bGas?H7Asoke7=W_X!g*Nh5=;+69[@UsU?@36g7>bx%H#>+M0xt2;a1XA3KX&xljLC1v4qlJ>aY,q2MKEQ#L@iGPTf@xiLbUL_e6(DjU?=j]k]l3j:^>.2mUL$_cv3FPLn9)5NRQlADB#uba@;FEEOqk6(Ykt4u;Se>k^ev9@a7D?5]Y&Y&2m#6Q*T7m;[x)%mOwo_!reC+Y!E]99jN&iGPRSXl5fcyj[E1,N6%Z)g+Cc#qRFy)wVRFF6$TMhcPb7V0Ky^u>ZP*B=2l1)xG7[gSj&tqH@Vb|nerM9T4f,rG9*M_^>=T6%=_|bt!LjNiueNTOb+s<^!)=xQuZzz;+^I?dO7ozB^]9C[OFHkM+Q;<g.n:EChovY7LQA.!swLKDPnp0Y!;OMO%08eOe3r_Co7)&SZFn8%epuk1G;*6M>*?=1g3ROFu&6Fw<uhvq@e=L*edfiRGlo!uR]f%;d[+$H:cUI8(hj;Or>pDkkCpoiYyiO!aHv^!O)D(hAQ^tYFotkcV@.H2Rc%!9rxbAnfl?wBFdEoFRqVV,41[?B%V2Nu%V2Nu%V2Nu%V2Nu!@vnfNFNoCdwR<CsKoasw*;sYZM>P#JjQ]JEb=2=#MUA451p#0@grvn+2qH*&%6.2T||h9,.&%cf0_(A(vpmB(vpmB(vpmB(vpoX;M5uAAR,*n_(74_DnsACfaaTbM=$kBq[#vxp<pE*x|*E17ha6E,dK)^a_dyGdEZvy2sV06@k28F]X6EiB:5hTal_6ld+sx&2:L.Yr+zF$TZ#,3?VZEs?^NJj",
  Tab.ofList 0 4 camusNats% 13477 "RIc(kYJZDvvJ=t^8rDhy3iKCsq<NaF,Cpu0dS>#QbZ(&J+G$kq1qwjGu7eSuUnkG4hwjLKtT3r(9%4Z^VTqtQn9c[5CnGhP%vkJP4[TfDZ;egcebhC4ig^+b%zpy]aPeT.4[sttt,iN1fJY1%X%ai_tX[TqnwU[uN&w=o4([)#XBi=+ex$h?9&]c.n8S2c;Zb?@pRyB31hbNaagPEI3w?.pNh,Iww;Q70.2[*w;thq9u=ky;](x4Ei5W<iNuM@1q0LxvfG2w:<yJsT^Y^P8emmd|L#0Z%I,eB<dV%d3x[|O=A=((;w_^oehH+,nwMaEBw4YqaKP$8lcAd|SlYs*>^S3i?nV!vu)rt|hoRNA@JgbJ_uz,$.MhqzB_ZSrEj=m$Is3LE2K.=PZdaz[M]zNd&%R*ht8VQH|lTy^9s4&i#VttEsRk7Tfd[Xxe@u^@,W7Ue8cW9;d<48GTPL^?rx3,YkcsX5mUhI%wvbtP7<O0DSA6e]F6[EkkI@g[G.<9)W.7|abhjh%VtX8_;*IVVl4;26P,o|2via>_&P9d.Gj2$uPMw|O(JpbHU:gTj:gS<PY?htpTuuAi3n=(_,3H^O2ekv|%!ie89d=Xtl6^yIyZ16ye2aZ=d:>Sa1rh5JXM5#3RFT^c8.uBzBkC:DO<mqr$*O1^;p7kVz4o%L*DGd4&.o9?eh;z%@:e4zwq=Ot4nYDsKU5aVFgu_uxc_v7rDg=wHsc>Ihqqfr[IJl@:%flQA.$<9i2m$ya?Q8^AjUHSXqZFkx;vWGN7Y]jH]@6suN5sUJ>7$Dlv+n^yA4EeP6Qu2A#kuw(.qGJ:Gms[c#uC^U9gexN]q^P[Mkj1L]4gmOe%Vd,Ui;Z^EgM>Ll;%xq:V:,q9(wDwFZ7uTvKHEF:IQpe&Z3:Bu4Yck<j541D?@jQT:Na_2x.Lj$qp]U!y@SXm0+e_5<5,,lY%+5<wJH)NTJ+k@^_.8*aF7crHVmC>IF%QWo^t8A$D+^BSii2f&?R.=.ND4@%x(UJ<***4D22g5UAJGtk^IP7:Xq1L(zwEAnxoS0=ZTDnSz>dQUrFZrTvWnX4sI$k?<:e)DqU:$9h3Zv4jEq.^dkKF6O89R*>>(Y!2CFKNNd!MkY.$7S.[dvL#+p;t2;3I@dcK0l?Zj>Pp!hA%0f!<(2$pdIer$UbeNAJBjv@[9[Gl[lT*>OFUh64iMMvLvz2x0>uDR0ZupU+s^PE=&TvU;.wyK@TYPGQMKDZvBSB9*KIG!s7vb;Ga@,rY]HgLp*+B*8qBGkAx@$d!dvEMG:24VhjM=!s6O=y@H1bF*acP]lFu$F^<VP,V)X<]8NI14@aD9so1%G,mJoIRtj;,aZ5vF5C0IUD&8yTCcqagMb<I!sv.%O,OBNKM%)KwW(TPI?p(X|IOkP&s(#p7VYRq:ng7h<.mS;i621wIRPT,NBXd_:d%m)gBq,1(4jOHEG70(JR&D>D2+]OwS8=:C&3Md$bY.pMf$;E*we^OpH9>GtpHyoUp^+h!y#]SJu#x.P:wnqU9#p8_x](zrk<tNmY]D0iEtw#aKXU!yL;d^7*M&ee+&lMXd#b&g=<I;7[WUz89]m+nq50D:!9N^HQGZ0EhrRajqOBV?W^^|:xA,?EC!gX8V^mOdYFk6DA]713@8tcO4Bp(|[*02nI!RMdOw=!f[GHdQVhg+Gmu:MJa:tEN:ooSs)&J0VGCk|.zZoD[8)Ei$YJWPLwg<|tuj?2cT:z>*plh9o.&d_6UC<WNo1)57kRMurAdK4=I>Z5@s4E)=f?O84C$0$&=w4bl8R$ufnA6FZ=?%.15P.ZZ6+4hiZa5Ael)yg$=DDzw_mZ^,B*wb3FUy=w;FfPn*bYxqY3jDe!!p+=4u5H=+T_Ent%.Q1g1sBMN$kW8USuU6Ug*n#C4(9_H[9>X[3b58SRl*8ccn&YMCl6.ETr[8Ke+Wc!X]DOF]sNKr]H25>EgowjUzhlFQWshfXjV2AF]JZ&5ztz7@QQ0L?:UJMBo#4mwgrm]drJ_Z8ofIV=KA)&vg@[.;#1]l=CCT96KXae]r)_Q@e0VA@i;Vrw_6Xv1dogCjs([xf;9zaueYi3[]|#0lLJ+tBcGh8n?&6ToEVBy;c3mF+JgMaAko,4d?Tgs)vQ^SrkN;,D)]6Q+@d><;]|bYmYE6*S[;N)]e#I*kc71tp$Ll[FUg#JKPe3x&@axYx9zbf;&?|^_hm*qA2tC0gh3wnLXoWm(u9*m,,PeqH<p]l@?%|pJ&;SSUayE8bH6JfaLS$5s!nU#S^xmYHytXF(vKjbxMN7B&mR^<X3;9D.JijpnhnQ_k^os*2f>)^(*.TjdXq7q7dsnhHxMpAMS>nz4THnh5!]NhM$i.0U@n,@t1i]8^jTdkirw6T2tWx+GGRn;kl&MoTKoCVFIy6(kjzG^05eP|SNX$l*>Ig?Cb.=KsO0#z?TupTv5=A#uc,k@D*^bNA)Rs(:k|=o:uC1$.i7wG%9kOKFIe&$uf)q@.<c[o*(kcR3zx:f&tsjsPc.QqM#xf%BGRgb#SY!EEag_<Afzo8I[Oq)+3&B)RwZsiAFR*S#@224*nV:r,pWZCbItxkUW0X]p*zRCNGC3U7$^*.AF@Gx>6Q,x[$.KIlM_IM_l&6@Uc3c03rI+Y7uai*]TbKUs#kK>*]hh+686X>;xtY(1eW+Y:u4Zf!qa^kIVg7QgdQDe1[MNcHM%xsmiHiq*UcemqzFxHbsM6tsTl*yvm@,$bi&bA!Q&bxs+08qW[Yxbju_8|A[hm6k+9(D,J|yK*oVl;.]yV1)WmQQR9mK($cH+7l21HaOqiG=QYIKTLlLAnrb[[1YDL+YV>*HY>]I17K^<;v9zeJ_D4fB8s4*uo]*oioe9O)aO+>EHLH9IMFSq*olW|@w*D9&sZYS;Y]QN+@c6>::dCs.^[=4i>=n|O=%62BBeVD]%Ysk21q^@yD*mjr:s&Dlqm?zXy,mY&<Tr1SOqPAGtYd4v^QrOAFwv%?6AIiY&QJV[%)=1)suQXCc&E!am08Bg|V<rek_<F*sJuloz](r_%ux|Q==hU=i;S1?LYN]iGCQ|jRCM]I<ft>iGU9.;Phx1%sr!nx>VVF?]1>y+DnZ?DqW9ZKMIsF&rqL0I1078Sy5@OO4*Uk<F8%_qL4hF|xC#:!fkx%7_joPQdE=cXk]K>prwk;zsI^;]m:|]mF:,7jKs;AEAif;2neb1n:@b.$@u@zs7KLmuui<]wUPRI5:7U^!bJ)k46WPJl<1Q@s2E[ir.xKQWfv=!?hY_$<VF$%0NfjrU#nE[KCM20N)@j_!z7h%#+K6)P)[^nb)ZmY;k.4K*4H<06pu;gA6PEdwci9fz?,YZDHin_&]CdcCAWbJ;@MNqx%kt7giF)&9^dC3PSprSd^X.%_di;kkH_aX#UF]+XhlejZEr:coSsmDE@7gbmI+KEgy8G?iP;n:Q(I3O]TFwuFJ$BL>?UFRfR@[Yu*wZlhaMlEN[XQt9,%Cd!Z@CHMNx2W5RO8:DFPignOhA;nMYN!1ofUf;37t|*@bqJSc<,+*9Izj_(ClR&aRWgmtUC!=eqb|EePUdtJkw(kZC6Mvea:LoodH_yr)EPd9kNUB5Wf]8^?0*1AR_nA+&G$t$a>CJTn>amO1BR+>k5bXHlhwxgb97EY0?Ei@P03F@Vql,;QVn=y_E@FM>0%viC]?qP@WgQBwM=#h$uqJfU_lCDgGWi*n,5tEsZ(y]K?Ase[r#gb&9N5f(cF&T6:#2&d+r2.bk0rHgqeL,=BI,^%WhY;Dvp>GI7XxF.N)Eh=7Qx0OOaj8tB6JrDi)q=w=j:+Dc=WIBkHC$w0IQ9Q+pCD>!D4.RDvIb;XaJ,C?_BhnvM1+;bdCY<BKObBUx@zqgPV$vc:j?Y[fTLp9?l]EySO0,7;:OZbxhT[?J_|7Efn?jS9;,BI*:KIiAKfmDwZqi5cI?u&QA8NyB+Q(e4Z&!RI,w%J!e0U45.biSy5lXp#D!.z^y9m$U#[oGZUU,,#WSstw=0C^(uv1o><XWh&35QrQHRY^b=;oI#217=mX.3q>@oTin(RN=vk9$Eh2,$C&T%((ePO.,fk_k9!d$ggSFG$D+NU&|BQx#.K,<!95+_NML>lwPH?j83C;f3d:J]kLetP8|M+iuf;Ooj)086h2Q[?^#tCAw#H@rM#3tPD*8ek9r*$hvE;+7lG2ZSMAudmKe>C]wl%)QE==u9o>XOWC9<dv[^rIAMQjMdVQ#eLe&9%(5EI[IF%F8K]G.bjA,vv|_@_9vqi7h2A1UWTWv[BAnCP;MM.^dl+fRGZW(,1q*pvUfKb?60$DmRb:mpKX6k$*y2TVpYa#eV_a#dKOmaiL%F*79HEgoWYO5F%0*j(_vsAKd0GEAy7C,,&,&va&!]hq$8]b;6c$6f>5HJ[D[F*2;PC)JnqtH,hz&l^l6;==3DJtpKABm[b=NRa+dety3M5TX&ZYZ#ox)LzwxV6wEx01rh^8@g@t$pn0FK%g!Q@q2*FnQth)c)p$4mzUUiqPW7!wP(WcA)*.|h,uV!([a*D44?JG*(NUCT;3ICCx?aYFh5:^j0*8N(xDL?:JY@J:e3ikfxSd_m55g6cO:.NakuOi.pJf+=Evs$7o3+Y]!UZW!S),L9@uEav)e2iL0.IdWMUYQHg(Lg2#q?w2ubrFFEt9X+y)SZJU?J7tJ)ti++KFXEi5^W,idLxo]*(A4&+FSR;zm)i(bJmt7T^J,z:P<Y|_>G2aTVdB[H$O2aSisONvLrYR3R?X|P[>h$Rc8&VlgvZg_r36B|kdE+hgtQHlq@0Q;LKTw4uTJYwWLl0OlR4k_T4R);[cqmbfNc>RCJM,;,hM[j(^7^Uc|TSVv82*J$+)$$717#44l[yFQps;i@c2|?QU,oMMMWSxj2CQ@)EoW7z[M,Zh@>&a.!ccTSqF+k?gcS&X*l0WL(t69b]^HmCcre,)6,Td.&C4].YK>&[)L=2b5CavB<GOmdjM@A[3WcVJZ,_d+@V=a0EXejIfd&RwS?VX$v@TqJC1LbOrtcN72L]vB]@#Go<[^b|ddAWiCQo0Di@3EHhG&];luASq8>e[lKbJmvscbxzYAF#aC4SwiKic]$b9N,K.e8mddxB_ZvS3kwCi=!@Pdnj%#RfF|#AW?*irct.f;Vkko2oVbi9U0uROAg^69)=vzSDMLfRKr(*Vfs=@:y6mJs^Lelp7C=jcF<[L!i)FXZS1gq:sIc[$0m1HU%uc?r5(x!S%,ykCOZJhEJw$jgxQOlxF9(ueG2=%Jzz$>F*t<(WW|a5Ycxx*MM_K#79RX(e@6KV!>6^Y]pXBS7N(Uf1?u5_k0oA66,OO;G[8+MZ>jvc62ib)a8j?hks86:Z,^0lirbMLa&;[dHDU:SS2+[(?0ya]=eI&I]$It7pv38:U<hM(mllJD,2:TF2kSj>H#.KOw1:rlQFQ.dSeT:8QX!9g,Bl]t<rY8_!)42%_|^u!qmy0#,HGYGRyrbA6$=o;rv&cC9bGgWk|$#Kt^%[WkFoMy%hDp[a=|w(mLK8e)J|!wJOHP$=ye>NPVyYBCdp2Q]]B;qrxJ9[]E2sjaasNt^)M<Jc<Tj9Ei;+:DkQkpd]%BV]^0u^wbWWa,CocST;TNe1sUfaRX=ue]rk@9q=3?:@Z%=5sR5mK,;(&Q:sY)Su]xd9JJRyI0ov8zY[X)L:sTh|nQ*hnh^,pg.2BwLApDLaCds|joC,MtadlFJ7F&@E%7tdvvtvfLr?=#w@ar:[[#fi=@&6E<=FT9fA#4_y2VlGmZ:IMj<2Yz4=4Jh^9>X+e2VmuDPvL%sK;XPAcsGYomifYUWkJS<sQIb5ufJu2)8Zav&+67CH<9WF^<Aw!IMJbdO#&xdNoB@5e*455u4aX2qGsm04:HgXwn?5y&|uESx?tvzx?tvFx?tw:p2s,9CN.myP?)sCk:9Ph=80p0%[fu?>oA&8MBo:sX=rd)sCh!GcUCWhc%F1txj*<!v)]svLH55?UeZAlEPYyuts|RuwUkZK$mC^Z=f6XLleHv,O@9+STzGyR@U@^fPJRyGC!Es@edo?cHrX]&f$sE=ct>B<duJ1fJ)S^q)b|:cQNkK.!V[PUW(*$MaJN3y!*<HY,Eo8.sxl5tP^+R1W0R0[lFgXs6_HvNudFMSh=.JORt?d3t:2taGZT0cxU;X>giMN3W%VZ*;e|VEGI!*8E^X5C;+=%?)H;oSq(LikMqps5vFUx>=Y(8JV>vq%?*;|qZWhl?8E@1b!|()g=]ShJ1NNI0YBw?2JWrDp+DsO|dK.&uK:1wowKOFR?_):x(jVu0N%;Mvf<g#>!49Cw:v$X,vAx;;qJM>Vswd+$neX5:FE6siT=EC.80Lx5WSDBr>,Qma#[]i980Qi>D16Q]jK#5keNauZh7QmdoVc<<nKMKFd:=bq_!_Sa,IzH4Y%]v|dDt,iYn^>eX88wVa#W%swj70cC<dxcNoN4plMunTbW>tSn!TzMweeFCw]dXO7Q6o?i@M!mMo_AtK7;S@@gKf,RqO7|;i5A,H<dTMF4_>:GP0^jG3.WVWK(DWk.YDTrh&$kE&wS=A+:S5c%Dm:_Yge^Jd0try4clJxcdEe"⟩
theorem paid11 : verify shared band0 33 price11 := by decide +kernel

noncomputable def price12 : Book := ⟨Tab.ofList 0 6 camusNats% 2183 "fHlONfC9fLvGuhY*Gc6CUHz@fo!ehz&AvZk$0NH20gAJcl_^7*xYOb8Mj,uMpA0gI#X*fPfG$9%U@Vh^ZsU:LE!v:QwG;IhY_+O!+hjDmV>#b;hQo[^O[[8lc3GPpFwhkDrOhX5P<Tj0)e&F.E.84jrguCVI2n<&)VlllOq%R)4Z.7l#Sr&q0.+nPQMBfD%;PQd5kHE@f31CY>M=|tIz;m>53v%Yf;YUf_RRFJFFM*@4(Xmi)nUF&l,zVAfDHdPtZXB9cSP2T8xfCw2^f3>Q[,FmD]1k7CN9T#[Ps@5>@KhXTK:,>2ah*0TF@rpi:CTk__I4]!|Bo?.,45H%h54h$!RO%ift_)9%hYnX711l8jQYcS!YdaE)(L_AChLJ8s19!7W8|QLlEIHN.o0Sn+4?1Xl0<%&+x%OIikCj_gV6vUJL#MXgfv<Vjbhm4=oce_kyoyHz@:VL5pYyndYl5QMmb%AUhHybMoTL+c<61q.59inro^>",
  Tab.ofList 0 2 camusNats% 3313 "JcQ+FGJ=SbF00sy+.a*RC?#$zV#y>XpaYChd$<*5&v+5$ZAvSxxwwCM*y9F3?CeE4Pqr]MY9#Fr.ukiwRhg_s++x,KC_<yY%CP_>P:k(+Xr#xa80@jK.!C1&Anm#yGj&APjM2]Z*>cE4ns!(26xi2&1V@920Egq6bI9h6UaVg5UTbTjxJK*<+i%EqBd+d2rWu5,qQ7F@CLTin3$),GHt07vV#?%NjL?Qhg.MV@bcv^7_OjU=8Q#?^cl0hNd1>x0QrII4?NP|]Qw[S5wjMn0s@:<>jFEVl48e8yZTnEmwfFn0Przs4U0#VW)EVqU1K+7lcjpcU3OY+T!|&F7r)QDGuD7ez_&kmoJdz$tccb8]vUA_oh4zyC,)Iu:J8Z?o9(w5:(vTlkx;$pVKqmJ+3Mz:3*2NXe^vY2VYbI_7pkgF6]6>Bh6BcgDA0$[qUVL2GG(X%3ori,UdX&:knvtKz[xz]3x4KY|<uE!Fgo5X9p6baImiNMjXpm.^66jd:xqfX%Lx;]:F*<ic8EO+UpS9bghnm;un6e,HVzgFCdP$&A4AXI38,Z5i,KASf&k3SnqIHl20bpZ+^Fr)SS,mR*u03$B;zN>HVzpMEU6rDf.*7TK3=_OyI)<2S7#CvLC#1<doXPt?bp^Jv8fGzF)#K;78%wm>wWUufD?nqBlU<219H:5s$IVnMq[d(F)6Pl<95Bif@z<QceeuNq9=4|aO6)x4br2fw:N(S&ViF]^I#q=n3Ih+8PB(J1%EzKmpkCP^S&^Lh<YC#u6t|2oPetw%0krwzU2$T,Y<]uXm<F.6o,Kc8s@dguu<H7^u*FwN*AOmbsFzPC<rZknWUHX8_U7Rh8=.WeLTOccEdFwHm_l9WTGuN@x_(Z:b+&wS64E,[J5#ZpA#4YJY)h9CceO48aE56fMcr^=V4>(#j&of!p3#t0RqK)PIBg!]QRT!Sq[2SBi$Ns[Yhf7zeuc)dXBZ]wbP%>#MK0Hc2d,0HI9BZ<>a])yTFfrhiHr%L.0jXG.!9olV>OW%LN7l4SIepSJYxnoA,s5.Y]*P:J7_@R5[|DG,?X3y8sx13F(pAmBg8d9l@^:[d=%6.Ex+fB8|&Yg=ZWbvk*jutID_p&$W+7EQ9h?+k%DWvWMhZ3n+W(AkmgW@?qkC.;vW1beT92!*ue:;n1^4[37C,d*)]MwLJUzoYE$zykWLF%2lF42"⟩
theorem paid12 : verify shared band0 36 price12 := by decide +kernel

end AggregateFinalWindow.Pass0
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 29000
set_option Elab.async false
noncomputable section
namespace AggregateFinalWindow.Pass1
open A156.C4 A156.RowsClosed.Calendar8.Grid
open AggregateRatesBook AggregateRing.Strong AggregateLate

noncomputable def price10 : Book := ⟨Tab.ofList 0 6 camusNats% 4945 "sCZ.BmfV%Jnm>9&XJdl2OYkt*:i*,cqpkS5NRz(gBE<>c[K9NhE?C%9ezMg;xUIlxsS,II9)5ws]F__SM0;P[]d![zpPp_xG%#Aak.=4Bk(q,<hogOPG|to2e3>e|JWFVB3)lP<aFRf*4V&@Lu*f4zq5Di=MGHb6q9o>&v:JTb!E$FT2rdUfV|;M=%kEyri[LmI,pLj*w+n9l#H:[yZR*]H)SmDP0uK6H&UwHgoA1@=I9$rfNq*HeQ^NCH:TGR8t:RnV!X.&m3zD<NA$g=e0H2:p8.OnUg!7.k&YnKTs5CctlJHASOdFB_:kHr[80!#N,+ClYV!F)Yb=WLe12ftFx0[:lGtu^h#1f;B#1b?]dmvn24L!Ktf3,vhaQP(YR$3e7N6lYp17OLegnZJv50)X9R6WSEf3$!Q;VtYK;_<5*gB&+[LSe:*%||v8D_i?g*:ce.>4kH;Uocx7Ml_HL?n1A8)ZtZ@$A4C67_6vJf23KInNyZF4IsmJ%7BoOjnFJzOir[d%Qbmy*dZWt)W;4^u&Vps=D^0btb&9=vH5BL0IIUzeA]e^<H;OW6vLO^;_uf:_$6ZnLF$$wb*db#^I=#l*=F5i_Mj5i2Wt_7#@#dubsCYi]C=jrSbMC&l9#u@&<W7,H5tjKiz%O=X|pLcXxEBL%Zk3A=nkKkFTTI0:?vqS=qb>EhZi0ri@QX3(,Jp2?kxRN6>c0sY9j_BTa#B@xFgsHXJhigJiIfZ$tRl<6$CDqkhh6sL%)oxK*>#kW;+1d09!!mCPT=ePm4)$j+Y):D3?@0^q?73nK<.BQA4r@sFL9^)Ef3bi2<Q#_=nt,MEzh@ZbAi|)f*e2qB!F7M8AlhGS5&OCXfz3M2;Z[u$7HTgZ[=61A<s0r>GUIQwrVpFjW&JLhALEn;MVs]i+DasaN.dS7h3&LmG.5VyZ7eaaZZ_H;PG1GR:s#LIJ@xm[;M@j.igz@v6uE1l8c7.mGxO$pmQ>D&.Z@f,,>1PCC80lhFv(d+,7LTAu&fG0Tp9GaR0LJ;<%k&.a.s!RTC+O=j[?HhElP;!eWy%#sB$m0)hBBy9)klq:mbxB*1$l;Vd[esEaJu6uAqC6q|g;Vx5yfY3kc>avvx+B^(:0NzwOpoF0NthvT|4.T%L:me0G5bCmMG,d_WF1B)PF1B(T]X!S<&2A%8u|Y$qlY|$jVrhy>vMUBni&d[_Xl2<R1aZPkkRLg4r9u3jr87%Xr87$PkRLf9f)%w%f)+NPPie<:(Y1O=;AA%z&W.ZE;0+aJ*kmWd,aUAGf<gd<Gi(mL0vX+6vjVRJtZx*&fc!t3+[*T^l*fUCq]yQR:;%7@$gP]:0$nK|QDfb_oznaw",
  Tab.ofList 0 4 camusNats% 12399 "U)zD30kO*MqMrgZ9W(m)m42,fe!f5lw4fxnIOiz.>a5HI:=Pl:Nlvej!?^STqN2$dwPDhD]w;BVrgmB;3v?a,ez|.W3.26qq^&RL%;]lOw@HN98<Du<d=<Xb9RG^yYA8Q1th%<bRETPj+)3@at.z>Zm$deS48,N8o8sYoXH?y^J<[DRd5u:m4,L8h]^x#Gr#1=60>xX0Lsw9QZ<nH:8x=#E6x)htBG0)xwc4GY>OPW]vN>HNFB3I>>c$?h_;le<UD5V4i%a[YZ|;xHp<VkeHCbj|iXZm$uG):htd#d^r[|hX]jfYwwL])xd=GWKJq@5qS5npQfPe;FX5>Tgsz9iIS63CW4Dt6%^8:jiB?yAeZTwo2igwH&Zlf.AEsPw;ZNk_P+&|wrKjaVY^6aGtmWAO0X%U@K3VWGmxg)mGm]aFNrV&0&eVgM#AcjZahMU^Da)!tIu0M#cT.ZcYXrt+S+r*|j4(%3SiGy5BXUSgnl)TUY]F[BEm6G48y5TW.49#pEkFTfH6z!Wjg4ZwBhL^w?V)5l1m^jPsB7Q+mA(,|?p5$)iE7$6dvP8jYwR]IUYzstge[bJrKEau=.5od&K+Vr+6B2?=(Tthlbc(XU0Js7Ol.HrkiD8xzRvp|80.bsMLy8w?g9#lr94+(:v,ET1eq(|NccjT|b*JZyUXyo+HP5_qn+os14i0Edu:[HP>5_xLwb)JjKGQBwW:.iBAhnys+MQyK0TNORvVhE93!$ZgDoGcqW|FC.byPh&>5KxH_UJL;j8!*@6*FSFQMb;&d[HCw$1O5y=FK[;xCl$1tj8j<G[[jwt[zu&9o.v$^91lMinw5Sx+t2#W)F:p3gSv)wdOBC1m@azgG2&%V#tfnnFwoDx85Sn8c.rQ,?fM8sT2isJd9X.on!NuYA$%MsL4VQd%Y!=s0%FKN(tZJ$qbNC(Ars4#fP7vc^!4GdEj]|r2EL(_ueb%uC^DnBl.nQMQ;#g7;)Hx+icoVar54de[NP>m9^qm_;h#ex0c6[rw1<m0Qr&daIK1a%+=fZ*^mTDTesxGT=S;&8>rKh*b,Lzwn[W5@t[b,.1n+rvO5?j0Y0kPdqX%O,e<F1GNAR?2lX?W2nZl4>X,z*,%8Zrt]p4NDm*xLHwX]zvBlRIlSX!]5I_XHRVKec]v&4sjY%XR8ezD0RkQo7W,jfLP.aVS:kR7zP(6+vX=j.+xpoFZO:*+6G=o(2Y,(nzeC=,wn,($0Cna,L6xUFv#fN>[=by2DtRQfqpJ.LY93xkblX[Qg4%(8EAT==S$Fhph$$L?sX)RA]Zt9K>UP4x^:RdX(u%Z+J(B!VTiWT>Y,pGMpKNxm?4)v*3MD.anp8!H)xCzHz5t=,A;A(>>>FLy9]Wob:&o]VL&K1QstS>DrYBfv[?2x@Vb<m=|7XZ**EHcc9#.9OXg%SBRp*sb&_A[nRLipU!EUV&6wsAHp4^e?6C<Xq_+VdJq(%F&%,L[m#?,wf=TUuyv,JO)94E*ZB_hNDRtTGB9.8@>WFQZGadj)bOwH!N[U+w7$d[H**)!4*Q_+xD_,pjQrdLc#1kV;*F:#Bp0ls4>KRfIK2g)HNeQk|TO:aI(9(i:8Z&dPkEcbx1@NZROuKfLc+ar=td6qO&OiRhEi(3K8Zs4yG0dE$MpRK4,UbebdJZ06=>h%R6#lMS1NLaSuvgOS3g7>iFrqT7(@LlRkut]WOcxlc#miEH19&go?qi9E&JIm$;S!|iyh>Yb4KiljV&^VqTpov+cn%uY1yQ|U6q,X7+7scJsLm*C8&G3I[uV_uwJM:1F>QlPVY)R#=V(Ar3jBQ5iYr#FcdbUmeH!nE?]?$kE,PcDtM0]kvTj(9@$MX,TR*wElGW>N!GxQ1@Tqoe.N5x0aLkv,I:<jO#bC)DJI(.PYVmXwxNj]*=&7H4GoJuAC*qy.t(l>O<nL[_J$WGWr>mwnSMn:NG5hy_1+o[ojXPSisyku<$>p5pxiguj#?,hPMz1_56|ZB5!NLinb+YAWQCTYf|_=6UhuP)(cNh(2tVvqSmiR+.2[gl;u%YmyAn8n4TF(*+&5B4O9+TrK1T2L5eU.13V+qk)3B1aUCqVc:^;;jDv%p:v|)cYR1i24IPmsD1=$RC>QrrriUf9A<><o)+Z!F4BrY[[Q3fy#Gbf@x4%NTJXkng@aIrN4ipV%*(,(Y>%*XPGk.z&Bq4o0:yu@No|H@CjQ61X@i?XHkTQJ5o2u%>6#,Q*ml.^ZiM,GZCpMRuQk*7d@CZ=SdKjPY#*96>Rm6E(<.sB#_ZK*Xmn?i<?XZCPKKxPucOI#9!vx5TFs^dQO5,_RWp#eFt|#jc[E,8p5KdarB![4Hf%GSf%n#DdHq5I?_o!a0Jbh;[b_a::dh0bW;R+0^&]i6uZHf0=fBod67:zBCVm|T;K^LiMpX52+F=VQ%,G%?,[5XU$57R[Du%:qbqof#[!2GAj1$a]A.id7OM61wLA7A6u^lW9!,.$rX.GnD$FAr1W[TA?Tb>puR1Tl90&|.6LlX=_&pxi##u>(TVNN%,8+tACxMed^?:q|O]VkhCdq<?=4HE5@OfCZTwtu$lZ#KoK>vGCpZqK=ECtn9yxd<=L&kU_,sD!vM#oC]C$6nw!9svPyTmi8q_Lg|KJRKWm]iquM?T>;?m9e)]q^(K9Yui)C[sM^ymBtqC6TRo>cG_hhvw?tXt?|#wEGq+U<+5;PB$Qk]X7DP,5i1_4W;tSe9WK[L6^hNqnEuUY2rKtG8et^B%nj4Oo$i!!ccJP8qJ>]SU#JfQ<hub)@MoRGMaS;1H$F^hv,+Hq!qyA;1663B+LFir3P3T+tnO<ywhWVqjo.W#$8<gzFx+jz<bZQ3tVj4dbV)7ul>65$pw9qDRtdq.4QpX(o%nt%,N=W2lmd))m!bIL[6kW[ltASMc<7PbOk%.S(2P$bVrFFti5UFAd^[k56wPtynAt8jSomj2=@nZ2GUtfwf*v;uqN,AkI828gTZGVAOrTz*Ooy@#0GCMq078w>8n,x;FG=B9VqGIgN*5g)k%EZ72^_X[2_8x=VX>qFoFJ]a!@.HFR,X|WAV3oX[PO*J,?8x%r4;=MBZcyswZ^93i>bQ=u,Xp7uAZlg7AN<l[cZ^RiBOLF@IXXQmGRQ@&&^v@)lvya)XnaptS&k@c62jOq];2<>^dPb!2BhMJ:aw69OE)NDn7@Ev;VH(^ys>NM_w*tr4m;$luyaTJB:Y2oP>EI06VT8xrF<kAt^aP*pqCSMvfj$NL!Nq$pS4vam0Is8k%H#vA0nW4@XUSeoSQYg2EIn0A!iIhp%+R*Nc@FQqv0r]Xia2R=M(LByt?sM<[j*m0&!J8MZ1Aoh2(T$Gq#z0JefC1kGMq&yna,,jmjKqTNrmUcg*Eah&$Nuq([iL$o1^R=M^>7HGyE07vMxgAWda<|IM#Y[l^395E?6A7vSPC.tWH$c4RLV:XTI^?iJKi6+gsWb@>mW|#B!h.JfrmhyeG8n9nIdaPrPD2pWDEr&yIrw,8Z&K+1g@7zi]ZPU=dC_6RP$a=r;*GJ;tBTS8[uFP%?2;slovfGyn4^o#TfLY#5HR3|<r;vY0sGGO9;qAG>3&(K3,LiXw]l2;yct|*;*tfb8;]b.30gWhzS*g;dbz]:z2l92w,[3DP8?KJTRP)N#CB:<6G<PL:0w8Bs=+;#4$N4%?X#K<H9vcI[Uxe:3j(PXRj3?RPp@3jZ350LDpv7xT*XUjl)GxH]I0Y#S0Pc=JkSuEd=*me0FDl&=r[^mA3oh^(utiVehdbpau7$j>nMYEvRp9zb@!X9=CMwCJPL(N4v21dUA#F<73(hVCkU8;EvAwKy817QV&6paeFo^dO[=&A%@X5@e3XtZi6LDc:>V0Tf2;?*W5n]4hp(h(7*mKnUO:;Cj)XnY)?n7FhEEw&PjwD|9?@h+VU_vd#rPv0g!edFMF6>eFvP_*q6me:Mmx.ZnCjkSuB!MPX6bov[B5e,]S:>p^h)F7IusOL^vR_9mF)j(;+AP>%L|LYcLjn]n8lG83qAy%+W3EWLBV=[Px:PD)L|LGKLe[M8ihL*MX;+4bdboreX>?qYnLaNeq7HpE@w#:6vp(*v65TV9McQ0jE0mY?k]jea#3[ivb0+_quH$zrwS:?_^6c:IN&PUastQ?UOFaoTdZ)VK*2aoqF*&MnwFK3CMCI3N6zbCfNaCnO3D(3_d2Z[9H4?I(H!0^Sq.7S#;&y&(Rh#irb@9^,a#7e;?m^v=N%o8*aJ>;(jo7]|8Q:q=V,:+UZZ7cT2bd4zxT9WzD=?.&lI;^=brt,rvLPn?Tf!*?bsUz^[yfI;^(KnjU[(xIn&Jqj<:Fl]4%_UL9K|;VWoUwZIoUDSTfM[*$d)!i<+<ZmYu[kW$qmt3kt4(S]87ucF+e.zmSZ)3RTbmYKlu;#RNxwfNT0g|ROd|WTjG9I&g#vHg(e^<]k)FTHwuI.J]Hmg>mNG:Ze5IY88Y5GYS(wS@ax[4c[RtJMuuONZUa3,=Z4*+n>RG.vTGk:ri8xz$_FmSk@x+@sTb],MxLo5:=WVxeej;bHYm#Q<hcQGEz:M+7>$]l&3^.NZNNtZ0LO4+fH@r=[[*.Ag7N+<u?_hvv9@&;u#:>gV1bhpDynUhv<=mMe!xk)M&3bqb&:ai!vq1lo+<Plw7J,ICiQn[M6TT;ZAVbus&cYwYVkYjRMR>Hh9,KqqN:tt=:UnHk#+IFam0#TG(Cq>2;mWIY(QvlX6<N<w+:fUui8rgM4bH*qMc5,w9]5iw?]&h0d|BlBD.MXrS579H,nmhJGWX)@QN&6r(NlVwqB&ET5X^TO5pB>]DuNpOFjZli4K#PlJ=E*gJ6^0@3FW:mRCKv<j&8Xb%ySfn:+q?[tYFBreznusP1!1:Jm+XwTF^w>2sR*Mx[bpunKqF770:L7xIC|B6EuPUgBJFB_.uc,<ltB4>194n#tb3w<XoEpnme7oZ73qN!gX|1<*<)cdKW]d@UayDA0T*MDN#R6<AV,oqLU7k$vcIF(A1p9C|oM4+Vv9enMIKxEMzkwjq<nMi,UsIuJ)|ow;4lPG?cAwRQkIjeE)oirx@#,Um&d!Q|8ZQQAgHvQlg8s_w<n5f:zqJbf,3S(th+;?rIcY%U7eI>)LL8=XiCfu8_yCmoaItUPcC^C=uSR&<Hv]RU!djWc@;<xDb?lCQ#OA8qju>ED[x2Vx@Wi]r#w:gS5RN[[T6CM><Y<k5Qgq5<puYbk4g@4z9+ZBg&n3)pz;ONB=N)95bU>A)0o09y|UrQ_+_w9|BY@V7Uy;JB?mM;1w:Qpo,<@(3+$RW58nCjrA?>DnC6;5,qYukDRcN,OOSAIW,giOaqony,_up_;UVi23x!VlWNK^#UB0@>sTw]vaH+#%C%+JRyen[e:0(f#BF,t<Bw_jG^n@MY77R@gE0Yr6Haq&e]RS!Pj&vYl2.59SxsU9(;Q$kaEG]Sz,_=3#*nebHgOnrIryd6mUss=e?I_D2Y0xJ<oa<cUa@7!M>*hBHF)%:|N<5c!|z:M>kF|t(gpFrAFUdeW69BfR@x<I8]#Pc>Uv48p9dtH]=<>9qHrk?ml0CkKG8QkRsqK^Ca;k.HdHNd?Hmzn1gR&O@z#LuvTngY(QMS;,K$1h>&TS6#RtPUwK2r]8|AAi<Yl!tYR!Jkg>+=_^rbl_tB@hb3z_S)t(2$@YOgAg9LV&<jqC!0>c$SwTf7,iCGT+*MhM?fGH#hwjWw#IFIh>oQ]|5bs$bz50A7N6sS3IX[^QvWuuhalPF2Xw0w#dB:O+eaXe9yCM_V?*#SF3miQsKc$#Y<L+!p=Lm?&&Sld3$^0@jXg+eD;9SV<Bc^GR|n!blaoP%OhOgEC@d!p+9wZrafc+Zhf0H,HyChF(fM_DjO20;5!vm>k;kZo0UQboe64wU2+(_aRkw>4wld4m9tqc=TtL>kPVdtsP@ga$9uxXo9+q:uS*eI?0?LNE9OZW3C>Xu:n=E0JY^9pjzs6c>9]iCzW?s$|&zci[b7]n!Bd%1C8yNMbD?LOthO2_rq,_u%(7gS|NRQ5zO^XGT^XYmRz6xqdsx9Rp_jsTcR%LN]K]%+_.7r3ffs7h7DRoFv8HLj5.1>5XQxjcBcn8$UCaWoa09YQ7S.Kf$8#=oPHNB@QD,gV]9:B4|pylb5xuK7?i,HqQR:9FX$qM3l.qKO9*.o1z=*,qZluhCjU2C^#,Fd[B=ITN0@Fb,wqpZ@?GnwfJIPwBYIv"⟩
theorem paid10 : verify shared band1 30 price10 := by decide +kernel

noncomputable def price11 : Book := ⟨Tab.ofList 0 6 camusNats% 4951 "RP7?$p$DL=vS2ua9ZKR!Tm;e+%]<wFj+^WiQ%%2&3)<LeYkUhxUv++[i]8K=3iZ_d^@ZWg*5:ebP25p2vRzJ0F2Yjqu]W&SjBF;I8xyFz^M&eTL$u=SCW@|&>%9_Kq>>NE1nLxViLcwWI6O4xilde5813_KU=,AyLrw#Op0T1l8.1[*f|I:SfA*odW<YGII9*>^fZJ=Gu<2@YCx%D6SyP0YZ&tuWa1YsWdKzfTQ6+Y*M0SVp!%vCkI.@+E;A:Mu8Mqx4oE<Egq4Gy1QX_4o%jOD$f1c$v6daA+;4Zm!V%5uUNoS3#0ggj)>8hN8py:A]Cx$K0w_>ldDONU14|>6rV?n1F1HbnHComDstAK3&dg,?$4JA0#XJ|[Cvc=w1N@)z$9rPqFgv$V.CqT2#Uov*g17=AmJh9^a8yOji<pxL5o%9Tk#,72W)CT_!W8R*.odDm_)MZ@s74Ej:e#D<7CtyHVUpi^]1rMNEvwg?$o!8oI$fhm]p<lDLNc]Us?#7iGOa6v#$YT,+vJivy4jsqU%s6em.4dS!OXWHy1(n5:2w+y!BsZfe.Ynjo8EeXoKj)9qvY,$Hn=p6|s0,jzEH$G,7?2;0DKUWcUoO[D=Kq1.lZR7$m>pvfo,Zlu<^;_@(huXHi?]Wl+J9BK!a@TSFuX30X9Yn*<%,FRi<41t<Ix@okj1gjie,38BR_s6;XchVZ0n;6N_AHRKi6GLgSvtvE>$+bKpdth)@$Pv5qCybj+<0Qj+BPcj+:@rpK<&YTX5<m^fd8H%?PK>hVyF$2zPi?15Mw>#Jh(6t5(q|M0=jydSir_>Geg>wt9OuK0p??e%T%&ve$Bc>*D+ysmte$uc7T=>xh#O>sC2xNOh4K$N.&3NLzo.#04>wC[(x(x^B0Bm@HDBtBs=rf#f%IEscbX<3^Izex#yv2.5X8hBgQ,7f6c905rQUv!9_xpOczFU4r&HbgfDBIu[WapQp#Cgi4xcT<lUn<w,nSL@Zw<^658]VcGvAk:Oas;U#=!g2nec(s7]mb#lw9bsUA7l98C,n;O1E>3++K;G^sdc%?)CuT,B3P%K.4%!c<>NWWpHN;*??*aSb$=6E|WMUL+hZtTGnF=LIA9V[|mFguGx9?LSlciDygK%y.aNX9X9;VO:qQkZbmwfqwBjvyM+tH;ZfPBmaU0j9bYk[>@YF$Ga$mz1Dk6;J|7S6P<k_rV[aufIp|r5F=(H+Dko4?,La>=TNbG1TPzvCu<_w$J=L$8p#7%q?B%:rCt_WKfrrAR3];N5.rCLe;yv$HgV^pub!i:Xc]qlb&juRgA3]uPiE|[4F%]IKCBG,6kRKgHqx7O0mkH5!!d$edxrSGs^G>R]f@?l@Ng#pBu7GO+CL+IhNU<5uw_<@]uUny*XFtXpj&,*S=n!D|Ss?+MpMGkkq5;_0V]#Rc#oC]*6,1Pdk$wPdk$wPdk$wPdk$wPdhh,HMtur(DHv&;kv7rlt7NR.@w?Y5@E$iDPkEVrTF71(WPu&E+tlW9H[sx^E?H%56#?S=Mz<!l5aeS5xk22DUAQ3eF.<?DC7a^^]hCmlLbgIDC7_2QgyK1fCW8)o]sWRtLkiTfBCt4>$!hta+ubKB];Y<H)v2LwS8pZ%^cPf9A=%N@Zm?s@Zm?s@Zm?s@Zm?s>a2hs:W6md(&2Ot8SibYtTFZL7_YxvxB|#B",
  Tab.ofList 0 4 camusNats% 15329 "U!:tI0Z0(9iVNbp_l$hDUFqqL8o<;n@#5$VibT^$C*;*a0cMl^j|UlswmbZ@4GybD*|v%fFi>O4aE!0;x0ZkYlq%UsNy8cWtQ1BMC%?vApqa=|*#=mDS%I8BhTEfmX>hd0Fwq629?:KhaP+*n6X>>HNt_ofvKrY<u;eqXe|#f%b2w$xvUqCKAgW+;KlsGT^T^XAhWX@647<!|hZyyzw67$3c]4D3nsd]3c[p8x20]3qLXp5a+?nfprd(4JdD.Y%D*v>todN9UPb:$ss2G2m4#OYnX4+x4wXraIiWaAk8|_[jx(tI9WV]s2*@iKW5b(#ofSga7a|^aSJ5IB9iSJjSw0nUBthf:3HIC.)NbXm3dTilgwpZyM]xkIv6LS6,egmk<5?mPUi]od7wsS@;a3=YHqO@.Ai,1@gDb_0x1hgQD0z)pWv.U[w&JN>+H&,&TtUcC^8FIlwvVVr%w4:ieL|CE^XI!gUIGugN#[z1=mA$3EexU&vrKv(;ijo!9CB5I?C!qnwwyGwF9CMYDLBdW*rXK,LK>u=NBNR8R7]^A|wwqcD<K)09CH>peSw38?F4,ATlSeXW;FG]fB=W6q$Zr01A<.3%9wpwE.R;gCB<^Zz_Z?ucBYg)=*[ZL9UqtfF[(i!y05rX*LC8roc&3Jr<V>oZn=!XN([a[w,w=^$,=%|&lu$Win*quolFh7HTtlF;swf=2jz%aQ^G8cZqCvpyfy9V99[rA:v#mJS[X7KroA;zogT*.uVh__Ql@j!?R[s6ag*O$vhUd!2[^S]5>elyV346$z58Lyvl3dk2DQ&3VE;4I(Oxn[?Ot]C;]8IUsu+r?2X$*wHKnKy_:v.E:+a&dB0gziq3I40cc$%:Nng^H2Cv31ah=>^f9Q0jk?4p1>09_j[8GN:|*>+A_=[QC|)EmC1[87[(e#xql]<8*FU(h6lH%p?mLP&]AlHfDv954|^t|&k47(*EmKZ>$DiO=L5FP+pX>yD<jUXp(UV#1*b(lK;,v(sZ?wbD=$ujT0|f#T|QhZ|PK6ue%fjifp3pN?+j#(Y?;*x5><$RUochLi:;c*3j$Ds&!z];9NCLZ=?(<fi@QXp[EVLvLDtxRRCYFFJauAjc9.&It^y,.(Je^dYMpGg7B,!kpaqbw$P%pQ#M4L(_vNMly2z*>NDb2g#Bx9%Xg3hHv1<B812KSwi;LKL<)cNl%&m$OP@wO?tI<j=fB!3$$R.K+0K+r7tD7Y*B9INfx>L8jvf0GBjpn<vTMQZy_CE_YE,z$Z>Ge;|<JcE3c.uk[+.qa7tki16PVDfH|?1sD>b|]&Z(_ik*4o!+s!j*AiG=RD%>UOUvF(lLrN4e)=J?.t!sM6#4xK+PZOO>3p&o!$>2[5|R%s57TMe=0+6!=I|%o:0V_m4L[1UKFU?4.@00A7j|5H.RJ@C+XS*JkntOb_G7M6A+XpuEb,N@E4jtX)p9B2tP0@UO<3|pD:3**&oWh_5$qY3$:Fi[Y4H+Q!WyHdN5CvtPp(;VJK=@5..|)5Do<FIFMa7j#)%ValHMD:Ud<N;:!kj>sQg>qr;Fn8X[Q6*ipHZ[!x)325Tu|RW4qm!(jb)&*c>wil=M7ggv[M|a%FWd$LDwcEbizJ!^.AxLq&RxriIjbto@8ld0V#fXT5[=:Q>318mOxeKco2o:Ic9.chOlf[|*Wpn!<a$fuEoN!ZOL2vO+k5Lq&RxriIjfto@;m>+GGOiQYL^@Tt=ik[=U!KjA(N<&zizsI*JI6(oD[qZD;)e&NHcfhPNT%[G6yi1G&60YksN]=|PVa@St4owG,_qW|&PXkPoy&Z+uCt@*hsUDb9WkT$#9G,7adQwy!cvH3]hJu8|]T0Ru(<jJymT*khu5I5v.@)7Ga*&sppwNn%o(B5o!0@L.T,>sF:]]!aIbc8_l5RzxnCF%B3:p<GYFccx)9SqReS7EYXWw|vn]hpcvr3vIU]Q]nfNILun.|P.d!XPvtGIX1ex%xn6,l*)X:l]s6f&oS.[ZK>B8V|aNd|u8F[3ws]YWBIN&5nSx$chPjOSqxR!%)A*PfAs4De=]voqca&uf:yz%WGPg8Vy%U[%82DXB)ArWhoW8_c.+03peTB$gihx,v*U;K)*_V)rw&EwDWj^x+)mo8RTv3S%U[wdm:euZykp7BUSG!rXa:N^mShl@=qn.D1,;59.uUlEdaR|J5iI<LkkK%N;<QbWy]diNp$lKWRso$M>RD.9P?++5u|VnQG.8<oPu1IdX5fOG*tP[C=p>|B.k+J(g5,=efoky1$cLHe*HLy]FhH7G&lAkD+c*e?Vvz3@QkFD51nxrI[N+[g2UW3,!I33ex#@UV#Jpk18Ey^5oxsCXf7:sBV0DZV*t7wtTWUaXIvi]??1lSR<sz%J0<Dc:3A><_;>=?N_j_HYHs=]DeLL9gD3n:(gR%bN_r+6930XsYF@Mk+D#q2^xnLm_b2)J>Qk+WI$:yq_!8*DE|KH1QoM+Jo,v8sAAt@7!apdp73d0.>?*99D4$*DY1m$ZFKL&|Inh|TDp6|f&:9!f?ooY$xz,9FmqI.A6m;TZ4iua3>d0TV8>*e.?D:+4klWp;,w@7(]me2m)4Z,y+W|r2;J5&8a#<fXoqnriQRU[w8A2RK);lHE#k_GkR].aBFOQwy8EfNTtbhomNtNV378BqDDA.o_%I;OeSWwDI^#yfIQ7dgU3=;R=GeQmAt7HDjJiHHx!FS$r20smLEDc+zQY<F5;Ee>Rf;<=7Y(;!%D]n%Xv5B0!q?(Zn)&&FclwG>29)W>G&?d>]406%xjzKO4Eih#kkO|yuSE3oP@0FA[)(@R>G,2T:gE2;#a5*nXBB5zRs,EasHW]6okzH&+VvxV)s4ms.]XYDcMcDn#EoUnSi^E7DVk@iIU1JUOY#)TOE6_zpM0KDn[KKJO(@Fu$_pIVu2H&]D%!fviSO4aeDj.V@s_&5ZVi5D58OJswGAceauEUMu6y1>&uas5naec1|wL20Q];WfR!YOw+!aVuUj2)=)7_Z7o3CLkJ30t](nhJ@7)EZ:f,;V4B1:F<&TtjC7[+O[zk5$tlqYg_7l%vZ:ber,KiM$N50?+B4ndX[ZTuixaBehUzJQsRE^&P*o)J]UPQP+I=b;4Ir8M$r_CWCRvC1za,W?BN8!c?!n#c?g]:4K75hZmx|+*9PlQB.2MX^)(BjZ71@rDCOyHj?1%;=rvAE)<g.rOCs+X:V#k*eA!=1yULQ*<z7D30ty)G19+NQ%A***=Wpv?1m%,q0xMdbkz0I)!+Spa:Ym*K5WjeAVb3(pzk);:(lS+dff^s^_QbwWu.MF8P8$7Gw:iG=%BKcXyz$cZemJu]E0mew@vq]9Xg6V1c*&dpSb]6flqeJ%%#ySD:D^wjG|u$kv**lWgn9c7ud9VphIdyki(L&byo?tZI>oLi^H@EB*^?bO(m#4)ao[oI:CqP%42OSZXgnn97$hE_40>9du2Hl3C<WLq)N|SAb],D5W@8!KEk1R]7|eM!1X<na^)I(5TjH^)el*clM5?Eb;YdpBmVemYc!b=@ue>Ci])Ao@bvE|ca=T#l1fu[I21wpNHT6@_rTI$Asn6L!.uzgAFuB|s.3GF4:]ht68mU8Gu|i^@oW^CBy=;J4at*tRoP&uuYf%1tO,7T]CZ:nCN9SjPEzslFmYBkr|4vCFYW<;3cwhb$TZ.LOwpw4kq3vD[m6$a<l0(hT[pRds,s!xc7Rok8:T3;HNl!>.:>8df6P^,S1PonCQ<r+1I.|^o,P3vI7xQ1Az*KtTfNqZtkq*rH($.7i^yN+ZZ&dXU4C51&1?Q|!V[Fi^adC^8T4bZCt^L;HXNYOR3*Vi,7MeS@]QBMpkN,HK^:JO(X&6T8P1Rhd6(zeWr5zHKJxB6o|z#KJaE6|?0SbvXSOxZN6$G@w#I@xP1%gp9!Qlh5wRm=:k[4f)qPGaP?yq7t7r8lXcH|NdRS,Qx0sktYI6yin*>%&O.H!dIC4wMvy87dnbqhF!&Pg@QJ[yc[kC!Wq(wW@h![8^3KQ:1wU01ebe63ZPHzvqxPV(%P+#+xAy|P:10Ah0Ea9F?;ie1y><V#VZzzFsaID]cvBEv(]knUBEXSLjW.HeyW.JKC*a([A4FO!7P6sw*u$gS7E,#z?HDW+UBomt[QlO#5U|^ab;:+XuIOB%v>)#E>8uiXFa|15Xuwshuhd6PPU8mYee]0Z<A#N+KvyCNL3P@[c.UXBk35nyS,zluyd!st.,zseh.mq[>93H0;(_Ars^h?^q.sf=XaVZzaNdTyN+[brwx4(Ygx@0^<Y2UFKeo&L|3%.)];>q$kFowIhXG$fcM>dAnR](W2M)4H;i#FeqM15DRqDyEeDZ![1t@tW**5KU5?&_k|&d&9K&u*|FE|bC[b^KWDj;ltkOddLv44GC,L?VFZJ$4e$eUA2%]AFcB]eiTmd*:kfonTZqW&$1q%U4MjQNW$uCOzBBTK[w%VKNv:qZI.gGCzy(p)c;^.3UJ9.:2hH6>%|0dX9M4urtzBurt.^wVcB@MC!b!+WII5bWP1|&Voki#tEhvhJ<A4.BsP1xO25;[cwy][)B&rN09x<8?nUT@+=k8c=Q9IYcveIV!gFu>Nd|OS!$q$.6TT?.7n^CK_$7eUU90;c5pzv?tNaG<,zh?qM*6jcohg6KRN;E;W|^[kawo+9NBM2<t@]M@1pE6wqTV6waxneS<.deqS4(]nxJ^:K@TIZxMEYxy5Vs=J48v2$j?#fbKs&|vYJW;ick;>4.iI[NYLqtx=G?k&0C=(B]1q5]#6bbwAnVUI>,t_J#g6=i=Q*%wfV50UahFTXH..dxg8#My:)A:62idIKuryV9Gc+2wj.Umd]+fE97M2cDz,lyDlJrPqTZS_v(&(Lin9ucx0m:YvL=+h?zaGfZ+=^u^l6@|Z)cVjK1GZ_mH&)7ts4uhKy=Sl,]IHg&k.*!iNv&?,q,h4c1$6SqN|xwwI@wd*lCoFoSTB_=jB&mPT7>a6zEOBq<d[$M!F[TD3&+f,quE4Dy?D(_%nM+1>d!i8WsMUjd_u.=Eud,r^I)f]#r*$nXhdRAjyl&%s|1Z!De30$F,Qwd.Nuog<Re0mpdc;L)@N]%]Hc|jl>ijhU@Pf5yB0$^5q6pH(m?qq8AJdX#fX&atyIN%]eJDe!)QJ5j)t,1V,F%KYb;sO!N=]S$,#&p6zben1IXmb#_)han<=Z:Mw2s8Cz<H>a<:e,|f!3v$1Hm?8k@M%iY%1V=jl]RCRVl3U!Pd0M!*U!469z8vbF:MaD_on9[)bJeerO#3uW#+ASez2:N>N7S*9pvp(5++H#^R!xB:$Js[b5k8@N]Y6xZN;T|%E2U*x]I,)PU%h@A%PMMx;<kkBYCv<igFHH&wZJr.HG.C@oIp[e;?5q<?]h:GUVC1re3e.9H$,)ZKw9TD[9t%^H_.qY$4V0DRwa>p$^1x6_]+;Bl6&;mNCK<VeFw=J8t2Az>NWefvf$dKD<x|]AL5hHuFoig=cFJZ;E0zm_iHCVVoV)KK*u(LHuXzLWL3NJ@dN<lu*[aYP[u$Oi.0u^5u;wyb<b%0<c:hZBo][|aOGTX,h@S7LhY5Bh8m7bZvU003ft0q9u82jzGS_9Ux?g5gS#6g$GSFPSnbcc6fji>O4t.Wo^R,eN^TDKXRtW<zIP4c7q&#H]qi]=Q#C^zWMd.T*0@Taai93W?Hy[WSm9gN2K4oKvuX2tZdLk[8uM&j6w^RPRMqT1CWshEe$?avGeY.*X8vCZsu<I_|?YMkGI1xQnBShFzo1mGq^!7s[4RfgKo5Y2z.jW+z&QnpleAmGRj.asRZNLIWB&dtMs0P(LJq^szst65l60+.IKl9N_M)D.U[IH04n=7>_j[Of_rVY%f<(,,=H1%_OR7>g2Uzz8<:190LoXHHq[>=ow]8*V*R!GTV,G)J5kQrB7md:u[3535*Sfib2T!J0w&@k#IYHmG#tLBX<RXCVcD?GSC!M?mfrp%UuK.sTske@GLffwziQRiu6>rb+_!HI|H?!Vxn1vc|pv;u<N:85&k5R;;IoIgCSeZj>.<UK7Y!kG=P1[n0Pe^NM!PQ&E[jY5gdCmrf3*eBc3ce)+8Mg?T,dKsLH)yfmqbCf&+[ZsDc>nI*19:52(%aM]*sM:Xny2hYOm?n+c^rAg%k0FW,JP*uMK*:%Aa%grzJb#1Zq=Go6^Ay,QKu.o>cHoOBokc*FBF>k5_T@..Nl8B,Zm!dUsVqBst.K#0Hto]uTiM_LQ|0VOWf#v$G%f!uNNPS:[CoTw)*]i0J+ve(a,w8HGO$2ge)QLgD#<0$q|o5lxSrV%<2bsUlMiSa!>._XMDNw,3)upEvl[2vGnGbgC.t40Wy+,n8+a)Saf]%9#&iJ=wd)et(Sk=4lICExQsI!!$qM?%Eixyz5IiYfF5D(YJi?HK:jPd?Man?$XT%@q_GcGeH^FNwHjl=g_m&G3c1c4TR[IYInVu&4uOMQ)(TByo?13;X#6PA)g,Z22kKMV?sNK90s30,|,um,Q7qpt]I&!*d>ZJ:1*aoxR@>Fe&[Fgt]M>LEEcr.A7cdLk8kKM<fS:fxRpDy!+1fVWg7A,Xk#7qRZ9)&[%PN+54ZF4pBvs@=j&<bwKQz!Pzp)hPUvw6nwGxWLqH@koz#34E^fRj*9A$PqO8h#I+p;F!X!W8c#J5z79IQ$i>J^8K4==!AZG|lU>S9*cxF%qP_WS)r9DnfwqnO$s|Pbc!RLr4X3r#w+IQ8X9QWj&Nvif0g<6^0,1ce(&,G5mVnI+.%I2,8q)QB,WTJJe0)J=*RI8Mk_9JUmI#B;xXGn?ckv6bm.;)LQvSJ[Mi5GE6oyLe8K.#6AO@ws8)>>c%][cfDNk_lFa>^(J6E_wNMxS]|!mdY@T$4?nFWux&h,ZmEoQ2?.2d.<2]kFV)je8xk.V>vAKCnmr14Ej0iOBM4[^vDuH(OBU;|_B&V)SJ;kt+F31lqJ38(Qe,ub088[yb%m^Pp6!AbvXc+6gsRNH79)N1.e;tPqiQN%M@Hl5v]bF|.jw8uoKNQmo39NshQ%5vIZN(S9$LFzs0$?qKEr>KlzHS%]tP@XgDmsKD[|hLgnx%E8,KT9X_r;Vt$I^&4(0!aw]E[^i>!%Jaj?rM7H[I7W4|P+uaeh_d&P@qaoZY1crojlHx!T&L^:=PEurqs_,l^OB<T|.uyTvXJd.T@:<y6MP=g4oHx&t^BLjECBP68QsF)MGd&QFo]jDPDa|cG[u]4(74N6!et%;@.lJVESUn)DF_cHB?r_+aQL$msb7wBYgrn9@?PV3=oHt^x&BFlzM,q%Dml$R&1kv9qDLmAo)nWN[nn15Ik;):AeJwBCJs|]nZHXlgUCL4c@CQ?)TMUCa[y92^9mR2mtmJPKKaQQhznzD0!mz|3rTv&5,U4l7Yk.Y<cKX[P:q)J;?3J=ReENh?)k>f$$nv|;%QZs!hS+N+CaesTHmFpSvsx+dzY$7qoQ!+O8>>3KlBR|%d(eM$p@U2i8aa%%h]qqJIwZ@VsQ0cVlMPc8JuEO:yH^svg7[9QVg:|5o.)8JhBcQl(>iY[BwtnS.c$]&IA,#)!fcmukGn@Jumm0m=^MRBvJn$)c)sM03s_+k=n=oJHn@#.<85I0fr^w(vIc8|ii3$0gSPyYtb0W;2=4*j9&]7y|J5>zon@l4,x:J1G.;CVscG#WJvqCA;>zF#PvNQS#l*+uE8mvc0Uh[2bwn0dfM6x>XN03p:tJ+6+w#Nz4Lo+vd,|bv.,Hiblg5umlt.#$BqM<&Tdbj)OhST(qw#SVYswIjECF4R&p9<sTMn3MVa$3$_n@c(#v5L@7X9T!Q*U.W^a&pndC.SyRc_.lUgHZ%N6_0syl9vb1N=kCu$c,qlghgwi0<]N(%_lb&p|(jlc6pqnJBIsrMlOLO"⟩
theorem paid11 : verify shared band1 33 price11 := by decide +kernel

noncomputable def price12 : Book := ⟨Tab.ofList 0 6 camusNats% 2183 "fHl1Df$uO%vH,VY,i+KvcZ]tISU:q!MfKX!?2I0cFj=?u&Itn8tdqnE9yT=sxtP!*(|nPs4s(8xfI7SF6]WPVjMO(@rLhgxd5qC|tjUDT4eg!xMnH4N%4:U3%7fTL^:][$pUp^JNk=o>*!)VLt:6(0?a15$=J8Gr52E>,2gxxO;v[R8kU|G8EC6jRAE,7[AG=q21%faQZa9e7HuHc3vEf00dc?^[e<(VZ[Ie3C1)V=W!1mGxx,6CW@[&c|[wa9T@[)k8tk3bYd*0tbeA4<|Wj,,1ER9MY+vbLLP=u8dI?&!hi@m:<aY=C@s@XQD<EKsK4wpUEYO=1D3CnV_I0iE2x;$9YFz&6_m.EZ_K+R6un2$)J^T0C[*SOCUh@xhs*SOCUQfrGVuABG|2n?3T.fiJvL51^4WdlYHiAu]]lFkD(d;lBZ?j5v1i2VEy62oJUak!gYWfl!kF*Edk=6Z*kIJk9>fmJ?l4qT@6=aGyJaL_WfsvC&v",
  Tab.ofList 0 2 camusNats% 3673 "JjBb7p!^AoqMrgZ9W!|)SSwul&qx#Wj,%Bp>Cprv<q.n=MPEA;qLE;1q[dHm:GJqi0u[XoXuvnY3@mjJ>E3Q*vq:E%J<c0<ptCvF[_W7K]S$w$ij77j%6SpWBTO:>h(9TsXbyMpZt+@ug.+cVqWy4#t9_C32[$FdZq(&3VW<6eM.Uo$9!w!QS1Qwdi]qi.I|YN?wlZ=%5bj^ZqUYl+MTrSRc1>0pQ03O8*1@tQi]e&Nm@a#4P?,WcvYDok^_L:wmAhDrvbO1mjuHv5BLWsFT6Y((pDv4UJcZhTx4<L:g954leii$dkV.?+gq.GHo+M3N_$MByhh*,HRzltpZmt[@U);LsMSe<o*F2VlxpUp_CEd#SnLc,=F6+Qi&z9VbE*qv;I).[r+,h9p+SehYG]!Yt7VCXrsgi1O2ixs<M[hAz?,Q!rZ6jFNCJw_^#<[JWO;?=HkA=sJc]wlrE?f6hg,LlEaGdrUX>s*h6x1qhvv;=x[zah)@J<A3hS@<qMB6*%nytbc>#nJUZfFfH6.Cag3)byuPLb)^XpUktx9<C%Z4jWt[NB1hM2u9sI2;#0uL[|=X=:A:Ltq5@gSm%x#QM(xitq@6el,ncLtq5PSO_8V6y9ylXTx7$PBV]Tw1xI$.GD7_((2C=wCLt^4D$[.5&M6f^E?$rqH0^&Hv]SWy+@KNQoq7#M1vcgu4_A$%nW8el%C9u_$,|8%h!G;mHgfqGY#nMic:)$++M,qdO^kVHvhnboVCh8;]q1zIY=>l8u;LqX=[i68kKfH;XM)$rf<bO?,]]?98ei|Or4dkW]||hkW6i@qIoC)KHbpOB?a8lllMmN91yv.t:^4>r5H<&Y$4iuG^lQFQ4@M90j]PKHcy9_Jh<JVH[kjX*bZ5UCIe(|FB@o_Qz_odK2Y|:KSRV^G^9.3c:7pGryDd#*%ylMgN7tBMGHBARmtwO(y&em827D?$Fu_Gw0j*KW5HEWNOQPr_+b.Uu|j&,6$np1+pR(wd7CU4y4=M7s1vpy%&8+eYUrvP5zZS#HO#5vIG[ZCMVpA(7[eTFFbsyH@R#e(*iWB8]PDTO8kg1^csv$[LaJSUI8Xc9h[d%wm3]1)WxX5+k;VOj<sEYcblu5s$v$pITjV_%BQ_.=6cbE.VSzu|?vFK@qDv>Oa)<8oig+,;WUK(nfs_Tos@Fa#mZ%wb)*Rd)ULwF|=_1:0=xHIvspk3$$LK#VatBL,UW1TLY8Jw$wBGnShN347N$9:vbm]B7$7ujY*DvHb_kd%]x7*(33uv|Zy:uyl"⟩
theorem paid12 : verify shared band1 36 price12 := by decide +kernel

end AggregateFinalWindow.Pass1
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 29000
set_option Elab.async false
noncomputable section
namespace AggregateFinalWindow.Pass2
open A156.C4 A156.RowsClosed.Calendar8.Grid
open AggregateRatesBook AggregateRing.Strong AggregateLate

noncomputable def price10 : Book := ⟨Tab.ofList 0 6 camusNats% 4952 "M=(wN#$mQDq;lvE*=MYpiFAQeS*_U*?sbH+Ai[SF<bg$KQC82gxu?@naz!8Dss>M?kIWJ@^kFI&g:K%[^a%toE.kq]V%@%*wNifqU&0F;uwUf=HIAF&RC>3F,l<D]]rH|kM%a5CeuQT8&7Fo<KFDvn&UH&@98_S@Dm0F[Ohb|S1[b75D.J4&u)t3&7G++BKsWKO*!bq[<s!@A7=51EN=B<L!Rp<$WB|v;_hz$z6fumcI7sM0&UH!|lv,+ibGunUUg+131S$*!J;aA*>q=UOKq?%e:NX9mD@jR68g|i!g6=!aV3#mX*QTP<R6sAQfXHj<_gu!WRb8|h8TcJJet|vmbv>mI467Kd0W3c#I9XV(&r_[.tD=Xp),M(INOff@j5KmZHQ9k_8R$HIMO^fJ!&F%gD8RA6m3boAbr612r>xO[[(udSXdKtv0T#+|4BRUzO;^2jGNHsN4(UxPGjEWf+_d4M8lMP3f34XuP2%h<Su0zBX$%HFT=Ua@XPrr<t1rRJV$aLQ[2dFnfq<c9;_kLY#Nd_,ZHy?h2eN+[@5(F][0R1%IYT4U%q.GRvzX.RW_#3KjXyEE%lKU;D5pPbDf&rbc2dI8!%PB:Fw;w0:kI%;T_4*^^u|Qr@&JV7=9RYSColz,GdDptKYFaAE9Y:$Q&*Ya+qO[?$oFUJ1J#fH9ldjJ)iOwkOmzVE*+kDoaIu7)&^aFe*I0p|5s64^Ta$dwocMzvFpV$H?(UKw:GNc>;tI:Kp=]eh:cXR5(:uIp2@Va|[VIqs7cFZfME&?LPzW=bKG,].t;SyRQr$oE8TR(lxEKaLa(Ax|QTK812,v%>Y[.knR!FJoGo^3(VT<Fbst*cIR!U>EoCU5Y1fy;0oZk?ixBxfAOe$?fwdi+yeEZQGnXP0:^o&]qvc)1<+qONyHOrvqbf%aNphDIwTX*a]iHOfSfQZjJWqaO,rz]njY|ujzbf4_+i?3;qiQ1$EWJ<K?b[2K,%FyvtWnxNy%98tw<szYj^|:z5.NAf?fWSFms3<6f[PqJpWA8v^nnlY!X%lgm8eiIUF(GDqpB%T6j,j6c&gRIc74+<hjdJ2K@$t!3i4?cmLQ<GWl9G>p:s0rBH+O#gww0^4U5HHUCL!B@uGWMsMjUApwB|UCth!(#E7&F@I9O&)C]L)+UO0$z(bt<iCbWG*.TeeZXlz>AuwA_t92!b4pCBHZuZ#V;Xu0TB8|BQi;TY2(&n7VSXmEF=5y#S3$4KCD4J1=.&@M[|k5e1b>*?=.sJ7lvw2peM#nF](]!%%!D6;og6UZP<g.jXYPXy1e)?RgnqZAqV=uVDL;]A@uD@Krh&>^6vq.8_XgIJ]J;dimS4yZm<Rlod6J0amuk|wHZN37pq!&kTe!Iv5L#mlhz#z:<!G+PV2]YQQMB<dyKwhjZ=tNXMr?g7MjeyK#+7J%5FD|Vk_ExKR&ESe3MBH_w6k@<+?Df>,8Klp[O_A=8ZR6rmph<LFtrqzs>rqzs>rqzs>rr#3SDJ)MC*A2QM*A2QM*A2QM*A2RJ_Q8Y5hLjbSNK,p9>4v5mUP7f>5e8^H:;6=<W_Hlqr!#5mjdO=[Z3LS==(G!(.JZ!EG,Ck<k7dXS[2l)*>dhy2.hc7Wxx@%!",
  Tab.ofList 0 5 camusNats% 19545 "]joY^,H%fKy4[5i9XlRJ]D=#MKipCYl9^BgC#HOs^xNO6uU;Hn0!CQ@mq!<Wy<2@Hio@<3HaINEa@jr)]C5K3at!u,h1m[vDhx]44PDFNvHE>K0QiN[S%F)8fP(|0i5|Y7u$(K6MlD!|h=T^*b[gGQBcNOyLYa[c2?kL_eGn(RT>zh8v@7KEwyZSKlVPNBv[uRvmc);l9FY[:=:.(4S.#6+dRxIH9Qh3Uv+!cN,xN&|al<wbFfJVRD3n1R]V)?;82_Aih>28Zb06NBA|rW.wzPoxo(yG;2LZHDu1w<pLo@rYE6slu6I6Y;v$#vW,1bgpRuO&pPBzzJ?1fZOdwD27)xtB$VR7*5mLSVId1.L^lGS;I]W?gVDs+mFx#ZeIKRn9N(,8)km7JXyB&Ib^qKa@4HO*[]F4B0%Ksa(WC_B)j_&Q]_R>apJwZ(o=y!,T$ca#8a[d3[<%MRme2HNXIGG7UV8.pA)5%4?K[>%ubr2THLy<D5qB6jD,Js<eLlGm3H76^c9;%ojQTp0Bok2Yp#qtd5@!U6W2[(d2F)ux#e<%6a^S$wZdw20S$E@9d6Y,&ZDgyw$Xf)TT9<HcI!tB#OyM3>sYy*0)6Oph[BWCAw.1Ut.!?LmC9+d>|oh3KpBTcfAxIV3ln]%0AM,B|iB_q*Lqp|N+a[c3dv2X+AKQsbtxsm$VPDo3&8+x7ey0E[&u<op[_7F?r,iBIOp]1JP&KtE##4Cq_TpfG3]cGYw@OOuBAN)U&(u;WYqaFm<=_Xr43Y7h_>v#YJqo|)qw+nk;R3+bflWi]Ez<ez2U?t,[DN9ckHA)&?+vg@C)@|%5YBFq2_%o]Ep!k:73gbmQ^mL34_UZHWqxbg4c;,q>zr+#7d:issJ9n;:4NsY3wE>Q)9ljB9<=,4WsYRs^bn*j*SbaBKUR|dTOEE+40#.WKm$e3yjIS:saITe)gmc#k]gu:V5_ada)8WX9X?1l!W0hjq90(nKTS?x3LxtaWR_&%uvt]nf1bx$ZX*(901LBXGi99=(%:69J+ew|lc=&9HH@wdeF9Cp=&nYewzaprVEMjvx197)H|tGUCqt;QfBt2[j=84tIPdxGmNst=0M,Mou!xwqZj0CU95)RaDE7fsY:9;yP#wtRUER_wRtes7b3&6NSh>#a<Kx1]69Kh:H<=KtxQNo6pv5h_(:,;M2MgF%Wm).98^prji>uP6u>_y5MfG$Y7$>^Ruz_BzAv&:R?G>b;feA>feqK^Ok_1ai=OfhCxPHtBDo]DSRaom#,Styl@J2RgzM,jhHXu7gKQ,w*h=cL?y@i;3SwGb=KA1WaQ28qI>|OxWU@>.|=ks2BrYYliB;?vkwm$AW7NuwsJ)*,K$^CjZyVGjMnPsmuGaim)Jgrn_MQ12_GAhB;s+s4oo8b7YakIKkBNIxr5hR6_,0o|s]3MeTJ68CtPAO^Sykdt9tMZ[caP%&Gh1HN)waD%!R.N_amfqqoKv^Tm6gryIA*&lFt_.d@5[#a6Lj:s?B:ud4I7XCaE;^<qCAZZwFtWpf9YN&;?(xSmHj^Qdj)w#uq?vfb&_qf:|OE_uGOrpuj)jN3E+X38]z[AVHZ);b3_.4OTaC0GQzUR(+9OLK]&[tFZ^S6(N?.<a1*@?=RxnE5B8[XYhU6vbbwuMm&cGeC_[Q[$x;gu=o6mUcG?u0]hI&g?9tcH,Mv)0iwx>[sm6rUC3Oe|*s&j+%?psj7P+.H4e>?rlQ=79:wsM^KT+xL$ZUvoF@DePCtvETe_oJ<.^wEOY[dYP?GZZodp8k2L+bNvjrVU)&,6<Fm1_obFQ?7FIrV&3oUkw<u8JAWB.YB9^65Q|8+Le#S?|8IH1hkZU1:+|]AFOA&oae4bTO4Timj<Z8xpLgV]kI6zx0X.=qh?R|sb1T^ik;:flzI=PHHhukR)S|>GCvGfM_M3@1$cO!X1EE+1EA?L4E@,C%5Ae)_|f*XCNGE>?jeSqF9Ql^.V*8e$osp(Gj&5Ydb:*4TBj9vzq4I1m$kb]TmpPtPa1sp9Y]=<eMf32W7:,<*%CFJ#v_NM2b3?qtfX2NJM3=;A909jv2;kq+);NRU,&&c;v:7[_S_xFW<A@z0oDI?6fI=4Wo+X(aD0WgZvNo+_rx#^1VvbG^72kt>.gBf(:87@1C=OfB,x;YL>E@LVzSsrzJv5FL^Ey$B+NnMLwx#vyswOjmI:ZY]zt<1atZAlIdB0m45)9^J(t9(v[8c4eDd%u.=lHM#0_XsU@g+DtY3rF1sdmE6bB<Gvq**#sv+0H&0w.nhP%D2R|J+H.2+U!^I!|hzkUPd]vKAv;82JyaxSMxRcgKxL8N^3eOx^0[I<?Eyz)3,8$^YRBmY5bkL4bBg1f<El@>HV^e**#sv+0H%wu2BqKuPZ=&,yL80+[S]4^T^O!3?o3Hy+MG=HsFC^t;;,|t?7iC9k5nyBr:|&2LL@2vs71Zp$kt%.Qhx#;O.WiBNp,p_a7+#OoL2gNq]SO=HrxX;@NjuY1)nI)W_Ar;L$L%2WYtUm>8+mZAh9xj3$o<Kv5Ufm;ikzv7fh]hsA]WVuEF:Fr.5khhb!5ok<GPtqj]_%+OEYqhzSyG5P<O+#.Q+*dH_w.1f>_U):rZ;vO[YCe:&;=Gr.aONWwp63F4#_XA]Y^,.2|Co.;vagDxz<T9V%M(3d@U^zu|ixw07Y+LC8=tWihs*pVQ;iG8>$=o=Z1abnPeTj*HA*BDP<!|1sA<>D!4CJa6y(us$emkUO?XIiKeiSs6482dk>e:IEG;l$xxT^kYhd3ZbO[mz9)Vzb?99@7kP:&sjZggMhvHPy|M2gsW7ty2z6&>^Xv|*NNRY]CfOPu[Uv<g!PoFvsPAlUwW?zfW9?jn=B>fa^pM3Gg<0%,WQ[4(@Tj#aLioLyxdOq4y2<VH6E432i4@7s_QKsTWP0:(tdoum*^m8Sw?Kx+6R74<7j+j8JWxxqWj0+5$!vk%(,[RU;2XGo94y()tij#eNHZpD0Z.&o2tx;8JF*iewE0Z%(CT52(W^1!L*W_U*D>]v=ck2KS4Vc9A+8&_HyQDts=K2eql0[38Hw:<mMC[Ck:BvWotoyy>G,>?_xGIjDC:t,S*;c1n^:.k,*PX>bv2kgMAfcy;k>?^sl>Pj_T<!b>=1$6Ep@oywOY])mv<0TSlxseM1$b^+|GAd+]K^&O[81;&19<GxJUgDa^2Q^L_&;j+?(]B@hkj>=8xnM5WBNx&4YdmAf1U9p=eK@BDJ,_yLIp]ryeUY|jN!(CL,BhY[MZR?2Y(=RqxxqYr16cnnvrj##[v*dlhh;My+w92|s)F;BeKCtR70XEho+lh:Z;zwjZ3fD!vg%tKv?gw;tBD#k2c#t97DS!cvo9dKx*L6Zxsj6%Uaz[Ur^;(vI#sC(PDi)FqzYw9+uJ@ID4@IpOFTDo2s+C$I%ZeJHMxRyLIKZU)bdJA(alNe$70=xWdh|EU!aSl<xF)Gv6E)(k@oN|$CLfIy!m>!MLCBsn>os(Co#KmX,l?vCn(urxufnSiwTgpOFjsEdHKqPd1mV2H17#d=1*]:xT|n)!R%_)].?jcK8ZbXkm*imcx>Q#IS>Z,ppOkY^qP[mG82BgBKdbwlb+^=2Z4d)>TS)yXCNxpuA[Lc*OKf<meDfXFoGm$[H2zL=!,hf<ix>h?K*wV2GGk69pBm$=TPaQ)|f6^p2wtB.Nnd*e|&n+A&]*%Nn[N@eLN8<Z#TqYpB!O9&d7#I.icq@p2j6c<*A7c+Txm2AWnQR:!il!M9rxWIim]0$ic0+pQhgpC827esi6AZBI8x;qxsR09YM)@aIYAse1Cb[_8|$x$ag2^tJd.JFgFqcvrw^mU_%l)Ew:]aF187O7CLAYLzv2|Cd=##@8_ll5rsRw4Gfty;nlMw.EuGc*usS,WkePQt=&;0#y>Uv+Q5*gv|&mNr<JLt2BwV[oFus%bCKH]$R(a!nb3gf(rVSOJlI,pK=62:HxNXNHCgKq+2edrk5WXyt:h1^HQtXoW8ZtI2X_BIL7%*g@iqPwi6AQGMi?@gt@L0JiFnCleL9D;u5SO,e4AGS#9m0oQz.x*?|#Ej>(,pY<06$*El@9!s|Q)*4^oME3nhMBAyg%I@?QznoPF^_axf|Iht<4Ox(z&K97)RjeX3u:oFx3PoQ2WCX&6xCrED9T<NVp)N4mQ)pUR]d.$4XGn&0woxyWj&e6uy]@2+EZHF2NARcu,jZpJ5+hP0K9qpxi$)Jc#l%;@e_,DH#]oe^^)^%6w*p4>^*hhj>SO[Qgd[Y?zOqCh9MuCkIer+p4L=X8qylo9KW.X;GKY?xz&tl*,2UeZsQjLXiZu9bx#7Zqo]&;jd,6_6l&%CB(p[uMWkVId^mRz48:9o#tSE_6#_43FODoE_iw#^cjYXk!c>><j?)KvqfnT^#nx7LK+&v|5L5IwJ[?7q_QcCF3tZ<#^V7Om0[0w#$QfWuW!zkwaEKba.NQIZxpjl$uyLYDN9PLCF.?dHZN1K6d6V<+aQ|[=l&I1v0Qtpq^(]q9Y?bRi%PCX=rB&evUsbfsS6<qpxi$tA|,axJnxVc+:KLg3A,dRj(77w6bYX6Jv08+282?5P46(fiYD^wr.uSy$s^TG_o*q*B%#c4y>J&lnNp42%pok7lXunhP0Q;qq(o%Fh^U3LX95MfElufRw|o+*^6Gj<m23:!U4lCwLzm,]2x4Mk0!N+?59_6P.:X@>w%&#=m7Vv]D&Gg#jak@;EXiZKl%sU)K@krd>dbcV6h&6wNgZ;5:<m<vaq2G(7@*+)c0gl(#pojwJH]QKq]$p=2S&|[4j?3.sL,xofn6dN$TkQA(9@?D,hrT=PKd?pVK7s5qTLe#rDFT<$F&|T<IBH9)q[(7n!]ysROuT0,Y[))K^UV[v]>al2q>sp9uPyIwJX>wJPWnpsaXJO.K!9M8xfwYiMQ8sVlHS#(Mg9#wkr|J_yoo>SKwT;Zy<w,>wsw$TY=T^SLHLvQh9$7M7n2,BS!g[nV>3#Fyofbfn%?HR|UW:DXAg;eKhY8e5W*W[RQSoo@WV[ftF+<sc*RUi3h:nm.c3<$QcOlBL#UKFF[Tn*Jv?vvX[ivu+_FIYK$$Qq^rR@F&Cfm?1cw?Jij%tIuI@93e*2iOs$brTQD,QA7^)R6.qJjLlh+SklVHcD;T=@NKKL,*s,4Uo3_fMF4U|jApZmJZt+kl,N)|N[I2StCrp(gz3<]sKsF|v_cT1,)MZm>.u0DUeX4]B,ol;iKElHJMr+O[w&>Y3[nz7RygSRJ8|,0iD_NtF+n5Z]*A>OsCSQp]aNM,)SqC!<_*pyIpBCqU9VVp=HxvA.(lLG2.7V:,g&t)9dF87eOo%gjce:P@*HB9$>R0sV7+22dWZBvL?^axupohBW|hi;6sTgpS4^v)RqE:Xd*MhX3#N(lmrNGOnn[h%BRP|vYpjm.9*5C;3$Uq(&xW$q3(yXc_HBw$?|+GI@d0soT|$R9;)]t5x6@@.6e*#n?*h_.>tTscLQWWK:i$?%MiVHM:kVlI23TjX+R]L@t<H$:x86GHbaZ=WKAUtocEppjn.^](X)mGtjA%4?Y(7U^qk>Qqq.?!WwY%@*Hm.(@:%J%>Ir1?A]TxHQq8QyUjl6|;tpo]#Wy|&BoB75v;G3v$Jper0:PIm<QnB:8%VTnzrNm%*v^ImZnRbjUB)EE,!zynURVFk6Y%k|SouRv>*Q1aasspRb6AXa@kwJ.3268ICkCn^cK53eU5TR6:ijv(]aEc!bPQlEA^cfS521k:MH.C&d;[|,pP=vSZ&?(t+O*9z%?8a24TTW+.#qnWC.AOPkHwExrsS3^GiX)pEA,JjL.SXY,mv:YX=|I$xlnI7]Rttuqm%LK#rBlBla;&af?)<x5=ghT,mNgg?d%kh,Maq*w)PyCz1rSadc?.r[?6DWJ@[).$]gM)OmL8kxAmQkBx:+Mlie)yvqT79k9<X.45k2qIMZvy+Ky,yL_6LKwvoLG^k|370ia[5C5Wb)H+.Gljhvb@F3;RlP?+eatiKORlSpeL(983Fu,mYM8>powJ8uHz1n4&E3BTg(Q,wt(Bl)!#:4#;;iu$wlN^D49DCmQ2[xUqAjy<V[PV6&>!]G.%Z]Tm=9rgAOzQ_&,dxZ6wvr+Ywe8L<Hp!Oj,8JRTpGMfAlL)?a.[;:IHbo5<muW^uQdkpqQ(EvxtP>zGc*+_aR+?j]@bTR7Ua1c4:;mz5X2:4s)ykhY&Zkh_.MhqiWkugxDu^Mb;<ToAUpP3*jC:]>Za;B1W_JZ0Hzk^W)p_aK:L_6k08oG;xA(;6xS0a?v_Sli6Y1QAY,bwsX9jk_%BxP62$kx+dYG1Bs*64K1Z>OH.FbETXf%d>m$^Rp,&!N>#*MI|*1%=:#RO+)2I4r50rx9|YH)UoYj_n^570*Z1B6KWOxjq*4XQA2JHVmf@Su.A#Ii0+Dx(lr_eAfp*aTyq|hhK.C=ij19WQoxMV_oqUb%7phkbC+fH]#<E&um|5K)?TjSujS*?:=6(I1lwejsw$kCY)2Gk1yPb6QJ7#[4|xJU.W2&&VnlxXf;57=*@CiqZ^,$Cjo|Gc8a<Xv^Oh1hR*]TWTB1Z2=b=1oT)03[KYmvo:MTe6En[MEUHTy1,#2;IwD#D(x9ic3?z!Pm2+x+#A|;n>]*eZ:H.aKDn,IWj8gGfN0l&u36_F<O%UbI<7js[tKt<.bi6[yfOGfqr!?Ve!GEy#T[w(G5ZkN@RGw^+@P<oCimvw6(O%p#bt<B#*JJ0wKBL_3!v?mbHaUHT1ZrK@$kG6(8r_JD(xyPC[(Z09Qoh4jBNJzVdp#hNeQz9)G)dW;G<>jcG[$Qzl[HB^4.WTVVvQiItrVrhfkQovFE^!KCa)#4q)bi:bMvEB?=*BVDi#E,WrD2AS3o(^rt!asHC59mZ+Pu$;2_;K#mzOC=*1GnW0pl=NldlPREA%Ulfv=[nE!?j@Wh7$03&4C0[XY.atMo1hm@*4K+McwQlcW:Svg<w88H;WLgx?+]@T$_WHiKkMQo*F:eZq*7L*y@3Vop7^+bx<1Y57n+?4HC;sR]eL8c3O]+bx()Y50drS(N9h0u(vwYIaIPjNqPFMhLwcDUl4Cx>m1WAhmESt.o:2bKw;oHB7s0xmsO^u*vu=)BJs%m[d_Tl!>i8<&r)(<(*&$KrgI.XaQ5Q8,#t[^vOJe.9.+ZAR%PVGn&9ofh[;[c$I:3,7p+OFdcCbJvICr?:Urc]HA*mlHV!P[tp>V1wG|<I15!]2C5(B3XoWILH?@[5OurjaMr|&H53vKtrILe7o;9*,13DEtFEjxessJ0]!JMB+)ebWBU,Hp%!T^h]BhZ(khy<jL^Msesm=A(;%H9gHL+XqtRIYkX#N0h>Z0FI]W(oY;rlAe+sAT>m[a@[ahjyg]EDmw[|Twfi_7uqV[9.>&]+uPXb#=cQ<Rv:[HEaSvOW|[LH?N#TStf3Wc#FA;PV5M6osjaFN[yY!ZNwDMWLotkz6Ug5@^!QAEE,ea&$:%2,s(1V@9tPK_mo)HIj.5O[E65aTeB+g_;wE>&oyR_Ex[;%GTb[Y+rBJi.ZLNZn|n[LxF6*nt!8h?4x,wFJYrYWQM&aN#%QkZf,_t&xXTj?n*a]h91QFy5N@(jwpQ8iGdBBKg;z!u.+WWYS>;i]S#+#^S9bFTZrXDX<,2Th!!HaLK2NzQ|I^]x_DGw*.w)5^)t4,g|a6]LK2LdM)Z+oWFw+kLP:7GsFC,a30[5sGwckTinmvx3LBZdROnP(WeYJn7@N?K=o5w4mLFQNBC;8o[oX:DWxf[9qB]?c2PEg2%@>n|4K]3gn>%.zYnMV#llkdN)t=N@Hg2H=FovG>FoN?H^Bi*jpUUGiAzkcMjck5B3&l>4M[FKZLQqy*CCo(IH<P6c2Qo]oblJ.v;k|m!QKBXF=vgx#PY)W0J+(>D^]il(tKAZdY96hbdg<CMWtN>o)^2oTTXD,ULAcX+^o|PgX1)7o+OzeB)v#*<K6]CWv$QsBCk!OVwPi+dr)4U0_H5][_;FPx1>n*hy$7^VX|dC2Uj,BeJN@B_c9U:IoGO=,l,aygh2WOf6i8@!=wbE,Y=dTOF)lC+(G|38p56ctUNK6*]A5bYi4dd$Wg6dnia8DOFPcjBK;>4^n:Ktl(+s6btdPnVet*62*er6cx61yq2_GGwG6tI.klH$h6a%n%#2a|J85p!F=Yf*ZrBFO=<o*M=_4GF_KSeUughzAbX3AY.wI.,Cl[3UG<HQ=_(RFZ]ME+mD8nF;T=9Ve[lJ]Va(#6@7<27t]]*ojgN&^TDq<3iGklJ36tD0RW1koSZ>bD@f1%M^|#_3s=QYq1I+Vn,aGv2!S)YsqHm_PkGxswoRkwE;ZiUWm.s?oz+BBOdpHo33>]kS<ga0%#oda>w$PWJLz23G(ql9@6a9I^ybMDdO?wN;BWuDIS#DDx6cqJH>5N0QM%x<_.|mgMz#ppvKx=q^vzIsbp%]0HQnc1#SN<ni_VcAY<P3]d^2]b)>urjOR;qH1QG^^SklZWQm+:VlNvuzt=N4&U$A)ZmN@%6wtk3_?m4!rKsQN_<GLlzqMRG&kg%^.8wk]>M@o;E6rp[yTtRl4<J+GH..lS8X5Er_|oCZuyMm)8b:.Q%oW&2Sz!6:w,dIUxm4]u]u?MtpdYz&uOWx:p>LIHEsQsF0Z)Klb[VNdMIw97DLFXPX(?[ba,dP<p$z|]N6E0lsgTNvtrr]T_JGAUo9b[D$.^P;O3]Tv|$9OcsfzxqC&LUp(i5fMS5e:x%s7F^CL?S2^$jNk1VqIV]g:y9Q>+IDZmm[?C)Adbv?vn;goP>KLse2q[6DUYX*6=T$j96ic*N(s|=s;iEhD>p23[I>Y]:M2]dbWf3]ld;ie0$x0@r^iJ;a_(KqpX<KOk=(idrbf?V_;$mwEX8:TU%Dg@x5vNESawxHELrVzL8At*|pXCNqNg![bC6g7]8kEUgOHxP^,qG)_%..I,:Xw%ZfC]q.+X4oPxvJ6hXmDOe%Kj6a*:K+z6np<pr<0QCzU2n?l:ik4a8v>j4.<a.7XQSAvvHHz4M$mW*JqQ,4GS,aIXV_$!$OW]cw?+0;in#mRxx4h2$3#9*cLsHjA7dbPA7a>WJq+*fo<<h3jkR>FG<PrUC.#>]olDFUtC(qMa%fgtkc*y@kW>%DWY:fV6BBNB2J:k&EWI]3M*nI64a%r;#lKb|5b]ea6B=CmL413aLlrLkKROyra!V#5J4)XVXsY^H.q[c=^dLM,vNEVcv]!8Y6>QEpbZOfPQp@dRKov1l6y+3l^77>Qu>;SURcWT=1Z.!eXG:Q%a=<QtlAyBKxc|Ux?dgx*RygT=8WyWOkKSyl6Q!.4swBqQwH16zV78:g]B69WA21UC%<V.?5)xK9VAxBZ=bj,0T?YuwVF84*=d:sUTLz5l5104GTzGqFh&4I1ni6#Dy,w#E5pEqEKD>HzoyzK?G84FCYAkdSaERVM%RFld7lw*g,nV0GkED,Ljjwz_,C9i<rZ[U0xJ[5gCeudcpM@T2M;c1@Vs!SvACpQahU$aGF=oJGu6g_F@M6)l<natRH|_@XJ5d,gO0uwP&P+.w)?hKUx_?.C"⟩
theorem paid10 : verify shared band2 30 price10 := by decide +kernel

noncomputable def price11 : Book := ⟨Tab.ofList 0 6 camusNats% 4952 "M==]<ru9>ON$HO8cJWi^XyMK>P^#C.tP(@pe:Y)qNxtcnSwNFCYEz(bu@bE]xtb%>ETuQ$Kl(&?vI1L2I9:QMc<zP)njOJZfXqOb^_5Z7QYjjIfSh?^u*+e#n]S0ZnGXgH=%ec5JCM7!ns*!hlGP$#,OW+Mb!xe7I5d9IY_O>OKYzv[fSF>.nr_NB2<+_jk=WW0o$!|;JhL%g;cdVQ#lwdo(8%U2&V9!>03HK96fumcI7sM0&UCO+r|tEqLs8RA,L%%@2soLw.VrfqWl!6^o)xhkwPI7&4(I7W8R#=Fdb77@oO#7qd?jyL5f+H>rDQm>bewgS3vRGT*V02<6g$shI!+J_,iGgC)5^;2#$oCzt<U>e&5hGJ]v@t)9YX:9CrPS90.i[5(3d2;b6nCiNAs%5%H<n!0sOmL66JUW2;#G1>)qF.KAoJ!bsvD4SY&B%!L($a)eN&yGM581!F5!p%%s4@$[S:x9xF3y>9sGR0Zt36pLmeV%|WN))IOOg>&F%VF;Pd3q|fUX6)DYsV%Y=T)TXGYR*2?RtSa8oKY<3GDCx%,Op41Kl0jBJNSd;xL|>V<>3o$Bqw7yw#oXObeF>fBf2aXEK?%7I!%PB:Fw9_E:kI%;T_4*=^v%BB[^S2h(zA.rAJhl=+_rI>iUK1!3<FH:^v$uWeea+]oZS+5.C#rqqcqgl::p]Xip5cI::mKZ%cTeR<#olNOmyN|RQMD312fOf7)Vk55hZMc[!w9y.pKw20KcXdIkRxF;|qx5(4*t,2@]Cq[VJ&w7cFZfME%r5)!pSGinB!qo>nbR*3,NgKjf$YwjnekFo3FY2$u6N;]@U&4Tb<CNJZT4#$jd.1?Fr:m&Z>Vm;EW+7uQa0eG+MC7uT8:oZga&Jo,y.oM2#tWX+WuO*toA)0M+iw^v9jn!k#.Ir4bMgvras29yEUZZPb5^xAU)0?wJFM?frKL[T>J#|X5Kht]WiJ5|,dJ%FBwq)^5LVj8[gZ*neNq#89X?SG>O@A8vBQR|&L#v(oP2NE8VDjh_t&3nL2Q9m@mfcPKRi=t&|aFr5oDN=^n<Q;Aq%<*]PS66rf&*@>^!0>5yN9my>o=dFB_[Gs(hiSEtwy_|x[(k+0r5H!uMfUw9^D;dZIM*BSPya0(cx)!3v6zbv!WSg5R7B3edN?o%+ozX_tU!HcmWg+8Nk>R5g(kx|5dRiN:#5uWa!Q(h.U6XD5gwXm%sqWC!B@k|>w2$JeWgeGGIJM,s:iRk8|Bm|:bIL:5rRd;[J;*,>*<KoK&wpiaWz*;tt[!1Sd0wc+=M$?V$z]uP+N,YGsdDe*fZRo,><OYn3OeARph*J]&W$:P^:r$(:#m:gVAmx88eO<s<zX)aY^>>luDw5uclU=%J)[$)Sn3%2H|V0@kwP?]>UBHs!L]q]|HA.LKjlyHbyy)S$#kVg:)YvMAMG]G&e]!+4??%=Mx!MH+<LDu[gljExO9v5Y93G@YLnnRjzwWS.?&XS.?&XS.?&XS.>Tp8Xeur8=Hlq8=Hlq8=Hlq8=FnCtM:t$Flop.tQzK:6d%HvK(jcI70P%&Xbuel5)>PTHa,28naIBLd+@VtM9A0!r6+:o;hO&VRR|13+N0,@6=T)Zr.j:$",
  Tab.ofList 0 5 camusNats% 19147 "RP]2;0^.$2y9z+INKMUC7UuiyqatNqp;j&b==ex%A(YGJ!^JA,fnq84hj,[=dc7t8y9p9ElDM|[8t^6|5RIlfr$,BdGSYqtL,=)F$kE3!E.8(o5n5RXxgi#h4tt0KuG?Z>PTsZarnE_.Lo8W<]xm%ZK9d9Xl2WWXhq8[c;JzBP_s[>*lG|rYHZY%9>b[O:p&.Dr,kMaMif:?zgIB(slb@W3]B^9#k*yxlwWNrFfAONRl@<s5^.Ke?x(*o5x%EmTbYNFYG8H0wcqf.%7[EPKtP,N<J.h@0#IERM;J|jkMs461PG9IsKuNg=y9yNWJ8y2VTv&0&X8m7Y;r_^t>GNgUA)+q_=OoJWWH^m4Bubv[xLV6$qTvRSBub2nOwtN*%wI|g7+cGWUZu@V$IGwH$#Rd3sCm#Xerx^KRs?jfSrv:yW5kFNHfM%u.<9PT7<D6dp8aQ]iOwUw?k=%Ia3PB%.2McTfO,s6rvr6F9B)<5.4ykQuD#%m><mnaHq>N:r[nfLwvJ*woVnL4A<7@bS!j28,0S:to6DS>x2dzTwr#]IwlpMd2HTV%#syE#5A?4QIh3lLbTCZ1S!0k?;u2i;r>Iu8qOp3i^Pm]w?oy$Pp#lOOeE[0]H!eRfvYNEf]|xTdFHMIjaLFSLlrl;K1g2wp9*mYV>=o&8O_&Xru3,%iK[s7MRoqLa4hxs1dVjv0+;[v88WPoxPYmQ[>oRo9CuA#v^uMvCI6r,KdY%!jK!r(6dbK(<ev=D)t9suRNQsBhhGfsFF5Pi_Sa<i!#wGOEg4RQ0qxc*KFr2!Sp=P,WQvi,fdmIb&O^Nw%uQvY?wp,fhvFGVwox]do[UD|i<e_A&k!I9:X6L1xNKbkEVRDtd81[|k.0MPc>asc3PbF[sPsRsiM;fCsEQoq1evgH5q@)QEC4d0wN^1[NFfGdlP?4%ZL!a:1CNzRa@vWNGxUoG=x^Oy<_lVVy[&U#j?[2499P3XMeb3>(v$$^ct0CHC^Tqo|]=[T+s4Kv;[U7$,rhyxk%Ku#8La389GWrg=(Dk>zPP[y5Mt,YdNW@[3tBDab+Whl0g;2d:ZytA!Hz+l.YLB8D=$0)A;i)5>daVXhoj[W44)!_C?jEcT=@<e_9LZv$N%O150nC_OMla7yj7rhwC,,=OS$+XH;#2Wh%t:V8i.@$ch>B)e)P(a0jw0v.sBMWc+Nl5e]Fai$C&>qRB]+?Qo^yHmhE0UbcHnP(rP.*C@|Ri:2:Cd[^X|yet,Rtymd20X:w#yGhSpu#n5QeXAEKj;6?Hc.hEMrHI&O!07h2AkM.q|O%<1M*+Fn<mLq0Mn+Qij;M8aRHYAOK=ja%Ftxc;,,9;XIsi2R0l:QX^pkd$#gy9IjoXFFBzx#)SL(J7|xewyzA8gs7_X1z&w3ow=ZPmNg@t@^o)Y31k_ektgLqTxDefscYYR$aRRloDmf;G:oz?fL,KId*+q?sBQhuv_7iPmP0NdOeIPU0+DuCbW|vfU^feF1&M;#Jpe)v4aC(mSNuQ$StO?b4),7^QR$L3q8^A*_B7t6y[XGnfGg2uLGpZKyFCNxRD3!DyuHVqNbhd;2LpFGrXYuxz$,t&HXIIX1fpjgm,!ZUPRua^5oqhr%k$xCmsz=8F6+[A98V<wr4N&p|@&@sjx24QbCa%j>7i?aeOxctaB;[64Y4]I?wl%vBB<:qe<3B)GWfCPK;?ursIAQ.)@;f9AI(q+p0iCU(nkGqQzT!VhVn!d^3ZPviUIihKvM!+AGBt0[d<AXAD3:Zx6$^s#@d|wx$cg2!kbO)O!ev7|3WlIG(xN?[V_HHTK9H(Yp]kiWjCRZ3nWht&Ox]sY&Kpin^sG1oV5UBgx*4nLxFxU@mUwavv:C7qc6G([^LQfj<(NC3a:*P&i8X.M[5FfDs.yczBJ?7lgh#]ZtP*Bj%Z#tUwwIT^^_hUTLH[QUEgu)X84&:T[(H+h(B?06@3clpx*4PJxKK?CkyStZ[W?.DiZ@PVHJY;D<#a)m*IxZbX9gMs(S=P2Z%VK|;<DNjMCI#jOh.2#^[_dX<Uq?2VD?YlkGu*^vPlnG,Hd)K>C,sl*SzVsq2luLPlQ&wMDZfk5zEDB_?n4T&NpbCez&DYl1WSvbEy9uXDwxrY:;M<LS2@>L+_:0!FqnX|M18GU]Dvv=ElRCahP06tQ,sB[AURCZM_pyZsgj!+iH776g?sqIa?NFceISC1bZ<$<DSr_#oZ.X5,x[F9|fanu&%uv^mpy4Zml3@EZO[A]MYwP_OAxS87)nG)$t1u0_WoZqitNE>rs)Pi=k<dO3>Y)O*Vexo=E9|H7ag>.4C]R0j%6xa12oB?J@*F0#5P*xe*,V0G7$6D(7k]|,xeLgeUQWMpHndLw41qhEh56alVxDRsTASe<!Xy2^BxkMnY:4m|L2$O9ORN57Ef[I]Sv83CORu@hN[+3$f0&aPa%8h[bQA8zafp<ne<7:QcR3KTh5_Fe%.jHcNwF0x:32UEB?u8v(cVa]l1wOTkE+[0MP8d.3+v,zA]3@m8fp[YDY<OHzn:>$8gZdm@>432RbDlM(2GH$frvqF<9+Ahb?2@tRiGFw4E!3ZbhO:kYBvCBpeY(abeYxDMW>]cPc>B+rL!jj_tn7l,W^d[*$px.>x3AlSedtYLnKr|O^%e);8]U|#tnU.y*i6=t,<y=1oId1!hiVT0:GtGw5lolc]rN1V7rrJ:qr5Py1nX)ApSu=qT7fT|h,1C<NuAwF<W8vk^PVgtpGXQlU%HXhNlS;goUIlmy6t7K;Ic0am1:o!oC)^ogm0p!X$(o2w!0mmhZ]dL0)g>9nA[zPvqBuiwp3|boFwF!9&y$xazihkSLl<+#;?do_PLHqP7UWHJP3c?<DC4f4zC1=v?Qk6fgI5$f4cy_+eUX[va4.DT6]?XWgfYhD3,u8Ew2+V0*3s_v=0S1CQ@T[0QM8Ve5$kr;NQb|6B:6D9&TvsHjDfc5[,?JKG7Ixo?(8EvS$Zwn?U?3io:rAbH7U%Tz^Qc5t!#EsRJXm]>QN=P@iCrBdA]29P@yoR!|m|61^BIwO|T2F|f>a0b!8F&4<.0fsk@3YKK7V7.Ha.j5QgHr:u>bf%DhdWX))GdtMhG9N]a2:%fH_k.gg^F2+^Zh0>K8mxW8,Zjhu_PO:#^;oFWoeG)jW&40YM9H5eIX2O]Mg(g_djAO]xx3mF9vST!CLmCV47+<M2<p38PdyEI#5+z@xBsK2<^!3pqeCDeS94t]e)t95Zg:kVlanNfh],A.k1mQrq>3n%7J4;gzJ(=fmuBVAwgLOA;IJeR[=du*uDgWnRJvol@>mc:qxG<ST?yMvKEO)]dm8*EwaMB>3?Tryi+w^:Z6=W=;y.?H5?Q=Rm8B()E=|>:EB4G0Q)=DmES=[^v>c.|JMg9z(eqKQ;>(ymk)1NXQ7[q.+JR5G|y!1cH,4&xEHKs0AMZ?>MAYzt(Fi|uWs0ysQwrhZ6P[=;&9O4mBv8#hn;>8XScxNT?)Vu?E&A^y<q.HJjnBeUf9FTE5BhSGC4,B9mfz)n*N^Zn(KPtYdl[j)5;tZXeDt4[J6kEJV7eBh5,49,L?joi0p(Nlx*#q,b]WC^bwIpfyZ=gpz>CLKqQ4ON9S%l*I32%@u=e9G[D77W$_0pzkKXC<vTX%kw=!iRO<o*,$1?#WuUx;a=.|aR3QFoi!E#>bi?.9&l2>s847(@*SeVM]DYl;w*pNlIj.9uYy0lii!<LvB|e(X=b^hJY=S&+wznT<VAuc%fPM5_)?@f#;<:D5f*JfI*%$IqJDcMYT8jdhHjP?26t]E$2dL=gvRXcJquY;*q(kcQ5d3TE^QA5jK[OQO|1L]P0;)4UX3]X]%l?6sT(9#<V6:n|d?#cy_f2U6<xC.GR<PIv^hfSC=|fxwBH?:ic])VG<;hL]HFm1@9m=F4!aKex6TMX|XCIoeLdWZA=@(Z?g19w?YHnlNA^@N5r3eY6Q3S6Z(?d6xnTd8j,fL<B;(e(y.15E?]#p+.m2+JgKbI>B1E13lW>jPX70u95?ojWyl=tIo4O4gu3TG%Y3+LcMYKaMg@Vt&(9A=OLT+4gZ7*U5KY&]]b,@XpVawR(*w,Z].n?E7I|B>;PGfnuPl!@1sL_tFLDR]j)B?8yBAS,?fGHtV<C8g4D<Y2xH:>#b7(s?0u^ZR?S(XD6d0r>5Ckne4[4lKKe+q<xfgW8^!(AL?(#ruUvBvqq=(nKxaw!,2?2V3ncekhP(Y*$JUo*hpX:U[zrHZ705S9jDJ^yR_]n+%YxPBcnokZ_4ChoDci%%K]dn]JrL0O)zkt&F(<2iCr.):)y$Qh,<Swc8zlJ*UeZsQjM%(_J$h3!f3a?$MP.m#T:^?9.7H1_g!9|472GamZ0@&5Q]|u5Mz%F=Rf127p:hA[C4!Ozx@,]#ZveYg3%Q.Cxa72Wc#O+7CF2i:<#_1Gm[W#1Ip]kXT7sfI5H$#kiIOBzU!!1(id>%Ag!<*AOE:^22,>#*5+WzmP;g2z_2Qh8l5g)+bnY<cgW]M7eD$UXi6[ZFRi%PCX=rB&pe3CFp::6[u]Twtx6@RNN(OUsKLs!!L%lz2&O]AM,w3$QkT[SXmSH1ldr2F6))L7=T8usuqDpr|G^qMqBa0Yt&|b3=hRr;+$pbt978ijGM=ww3UeV=QPtoejFTE5DFXzy%gZBmyl[&HFqkQOR(]rU%hMPjbm|IphVkOk7Xu2#2[[qyBdXC?zRCam?,ocbhgXuhI%Xe70%DF1v[pYWzS8|;RZ4o9XJVyxU%IaF>Q^:k0o,&k3,V|rDj+qUHuqcO$UlIoiUL*$ho%B2&fAcRHsX>[ghk3f>_yGiQpxu#tpame#erDK*Vnz%dA[R>gqBFLY,%>,%Aj>E!3wVXYQHE!!D;G8[j:.7$c0[HW=om>S@);W.s]I1xt<k3K7FJnt8dS28o1ZB8(lS2Pd+=wMg_8Ewbl]Rq<oP;@6lMX_$Lui,u7oyJo8I@u&bN7V:|Ux<e;i?(nyhP$K@&dz,9,yv;q%XwU?vr:).nsU)5Kk2)YtKa;T4$FYKToNX!ZABLkZCxQUdC:J,ilmGw)+]ISAs_d6xld<$QcOlF%c+0QLCO!&V,4G&b3a(.c*%w_kIQC#&ofmiHsr&b@lkOT0bOax?>5f.Nkorw5>H*hvO^vO[,ijLXiZJ_I^$B1]^kH3+Po(+H4kB:5Z:n)#ydA**[U&|%&;[6Hs1tjUc3F+**<LzA+6PbG=4syeq?+.XgWY]VI:rlMCm[p^ouPp.%ZbIY8q22![YRVEeQO+CGSr<hTmkgpsi]S;*;b:B.wj=caVH)huc.dgWJ<Oz!JYzDULY7V%vqy0&?4hw?E<eVT$#;+P!2!O|(nMh8Ar4&NN[a%Fh!U+j=r&+*Rl6V?p>Ng5<@p,ZxWS|%wAcCm30WhRX;4[CmHiF=dY(yUw?5].Fn@MtaEv#TCYDn)Arg<uaaI]U[pP&RDuDme%;)*t)^qA([Mu=9%9aK4C%gMU,cDS3|F*MPntJb;[8^Gx.j(Nu$nF.0Pwk+)w_njJm3CBzZCfY^R%m+H1]omXgLoAdW_nA7eA),3NAl!582#@k(.<fXPgYzf|JSUMaUg3|=P&11u*)x_gw<D?4.!iZU9,5wA9!+9VjxS<#6qZX!]drf>5Y7F6?1&zZ5:bI7.jqt(aqg43)v][Upt=Rx9CiFW7DWA&4AUyobt+El_po[?mK4!eJE#RsEYelS?kBv5h5uX.9|z%Y=l:PygTfrbS^[m$ls,78Rs3Bd6U!EIjf^mjiIj0UksrogD;S9Tfr_jZSVi3OB7:0.+C0#Ydbf98tuqTRPz1:]?]j)zlh*A9C_#6fJOPu$_5_&5hAvT.Gb8WD#((?dvww$*at%,+Y*Ny=Tla^Bj?&1Z#EjUU=C1mvsY+(F@WHBrF&B+$2dQ5PILzhUYXRI%C[QuyfUGXtFbR3>kekROPjg*YWchRtiYngE(&C(f6|kBQ^vxe[2Pu2f]=|CG4gO>EmNmY3lSDpReCBtR4%=oK83e7Cs<z+xm2?69c(C|LA4#aK;=d,Rr0cL$#tJU)?fm.<xV3Y_](M]#4o>h8JccE)H]49F46ByW$WK:2h>:z!Kjk#c2KuY=laj:Vm=i?tpVC;jea$P3c0ojd>iD#<kuV*k9CCSC<+a:FZnCZ#GL]IHAQP5oaA9eyZw2O:&JW)RaA9Y(gP*xR?0Z]v;jK;[Mx>?q&1x#vM:7K;;Y+q8Sn2U.Ab9fE)M=%#dQYZX8YWXaf2cvQd]vm(m%+0xWhGJ7AmX.CS*p_+Mi)ZeDDAA:>OGYgc=ZsSvKS;gl>E&esHl]w9S:CwXDZCKy)e%SYOLxGY40CK)_6VB_!P#%<,lAnmfM>bc(.@oc!M5Vi9x|@DdGp+^Ee+gVxQ*iAV,6!?MEeDujwo.VHR|[%@BcdVHP[3^SH35wP<FsOI)8*U=1X:i=!USTDeK5^=rFfl;,$>He>yEg!QWra#EJwOl&$E5)E<QQam+WkVuM;IWcoR+Iv6d>QI0bxE#SV@I2IG4krfAM1%yQ7C]mCLBHNsif,.pH7G47L#nbNcqjWvPtvibY[y5)cr[+tS]Y%l!rq[3#sHSiu+f9y2qd#B.FSna[$:B*XViFvF*r2&TrkQ5ZBH7XH+9RAcDNPQ?bjb9f%.K@u.l:$e.D]k5A_yI2*:0R7IN=O^mz&=s3HHE]%XU[X!n5_S?jG58O(N;ov33+**>Dacn5j|Rx_UgeqLCyl@jFn$[]O6$r+w^lD<<QOo2LNsZ$usu@foGoh$Lv0|)#D%98Cirf:56oI%Gc?7^rtaMh*X>^.b:^v=OYXlytx!lyo(a(VSdra+<8tK*$#)H[k)d|x68K#7ym[Pb(qWe_Rcr*#71@96i8)swv,BK^?kAd%D$]o.gn.:yeglaj&kilRYF]8;Q?8#[%0QRWfCNs3z4h4!rYbaEScDv$>9CW5o&G%^X*sg*%)P_$F%AOzQIA*war;d;JBdzU6JiAINF>&e)iE;cdtQ2C0!c+P14VAxQi9qe*p%c4u,qsT;nxBnbqs#a.Hw<*sN[gvV$uuer4i[&^gO,i!Ux;L@AHDRp!qOsgnm!,&QUY;)SXVfD0ZI,4&JH2.RcwDYpa=l4?%m3[25Eg1>=tA+!G@ih!gKo]5G]@oLb3e6xUCeu+].=j_6Uuid+Hzsm:>d2x=?t@W4jVFW+j=f9E)2qd@=qqX?yV!O6yYlW].2=B+fStVH8FR>+u)t:n+gqzk_;o$GTwf*7ua%l,PnPO<O*>mkk!.Ef4B]EJ6fYUik.>$llFfMeie7:BcbY2.eo&)[ZP;z<st6*cMBa7CI*nfXUgSA^d]D#2XPfzK&32=3n+IWE1E6859Yh^PJ>P$kl]6m[z3hOl7yv;%7_F;#o7_;NWu30GA3;vx4A0tG7nUQ]pBA|uqPVHxBu:RApg8OCG&55b.W>O4e5:,._dK.xqUf^cxO;pu1i=<rRqk=CC.x)%s|iJ+UZZK)r<>a[tZ&ul8xj)W@CzKF>1TyZpdbO$p=T!UV;JVc_Vh[$#(7(A<XH.w>gEyM>Z;78m0PhW?ZQjEUR!FlhPP1aF!.$gBY#e@uA%JAsuPf9FhX[lR!JmrQ;dUr0nPp3wkCsH#::4p)XJT^CmTEw4O1qsiSa@CmL$2l@0kzi,%t^A7tuNADAEI,Re(OlX)j_Q]Dc!!M7w[Be73.ce1yMB9&=;H(8m?rdx%5Q=??qCoD,tXW5$6m;TQC_=qnnBIdKm(%%3N[Zos>acXX+f:eQV&XB3HVWka?Nwl$QG>p=;jBWp#VZh7x.V?p_;TkE8^SzcQ5;fY8OVm9_4Q=ow6GxuPy5N_bX8!Akw%49p@ACi*TuhigQD2>@a)AETxmB_WfKV0WNmCSB?nQuHKs^4h+wJ$&>&vZi5MjDDa.eNS:i$zFBIn([2LVgxrJ@C)eUBHx_4N1XFkz(^&&K^(U8Ob5lJFE!e6^mR<F$Egi[T%B(XcjA$#P@wH_oN2[l=&G&.VmEX3f?nk0$sFVNTmz&xq*4Vh(rYPhl02J)5GK*CZ3hjzpLoQbe3Rl)jX;1VDL3q*x>[[:6^2pYubU!tD$qUN;ES)8d|Zi@WPLd&I<IjZ7^,LxBoS2Jai=r_NOi^TPwBU5gy%xYbXo>>)<YIxQteerOrxnmc3NA<E2fAkH@RA;t5SE_b#Ry4v1:c_TU:h94@WxykxrV;E$J2NP#6O^RguKg;xNU%+r49TMDZ^EffPxXHo.rjRX1db.r+l$R9Lny.eMS2u1w],of$q+8YLrb|0;,<wAbwW;R_>VKfokj!R4xXp[QAS8qb[^aGyCB8z5S%i8iJD?_jBux^v^u9z!qTI7aa=ji58td](_nw];c#g1Q7c2(pKw@@>Ye^%iR5KC#r[+!;*h%cbwPgF6xG#=C[g+k,]3@+$0+^WA;;yf7f,I[wJgnh]=;=Z$YXLUQlqe2)t0D$(75qDtA%Xc.W+cQe^5Fx26F?r+m6x&d6r:s]fLr5rZfOrU6Yt?e+LTB0%j_CyWGC&p=vMaMWCAy4p%vRF0Uym<2uEDcwSQL::v^(G?%#T.vW9s(fhvpmF.jg]&iMojZ>air=uDLzC!lJ6h)LGFY7lLaC>DvjhK(k%7JKoq,Id!N6rcWF<N$!L]HZQUjOxw>bBMm?]+csug)k<9rAAzb[oO!letveubT?m[EgF,?pA#1+FyzZ8]p7QP8hr1Z8K7BkjE|Jw1B2F?qp0E:<!T4$y**?n#]8r$71%0:@!wt[QSxA;G+4d<g$iXE34oRV<*)#h8bp;=o*[1%;$FqQbp,7zIx7!*2f)d4>bxElef>un?=+qjZLN&!.:zv|mJi9W2pL(Ep.g4W7iF2?n%teYH.u=kDLBNiYXlWvi)>GrTATWR3yc3Alli+1<:6>2Wse=D_Q!Y$jU0;m0xILD#8D@7+_(^bN7Tvke?Ev^&j6U<P]#a<=tU2?d7Wx,MMqm<d7XP[JopousfK5FonQ(@2H=H93C7ytw?|7lLCQE*<:d:3pRYl^I<9L?83Fh=W>P_yvE*JrZfv2ztXn^9?4EYLMs1*cGY?:b]O3WF0MtLTUz,3Q)3_Xh7F|yWwfOA@X=!HsLn2k&*G05j9D_,d[tUe(0u%:nCF;xpX%|:Ugdi*r?]lfE&N@^wMI:kx)Rk<:=v>fk>JYDbPD4zSGQQcrmk^@6a7YiH*=>Y,LI].1P3oH<,V4#NiS;PTJm^ht%hhW7w)M!6][@M:rSkEhy$1s_g*wjQ^,ac#,KcPDwcd4ZukFkRXY$9R&mX42Bw48<XiWNb?1D4!Z5MbN8LM1Fw;T;rKEZ^Xi+NrNSK>gN^T[+1+J,XlKc$N3Q!&<|=_1;f!Q8hjU3n?=n@fg6wE:ia%ebQR$6R]9[0cXK?jcJ%^Tt.BJny0M%AH0^ho!OkaE63[8,t&QL6nG5@:I7E?V+c38JiedL4wXKv:;l!SmJN65)=>qVo2g2^6JRY^.C4=wWy*kRglbxOQ(BntNY^%caft(Lr+,n9J@(:jo:s2X:OMqQUv<&>Y<=+ri_>m*u>9#Sy[=DVLd#xT+h;RVD0xpY0SrJd$!?OLO>D=f)+%krihKcAeKg6O;jiVHN.bzlDOa6H$NLlWO=TriEcc#7c%+*6@Gz(FLKl<dJ#L<>:k17xfOGaEYZ?KmvhQJ7bxef@.$XMF&$K&[Ebss+<=^YvUjh9?0oLXFCX&CGUI#<rLIuyl3hd7se8gbhhHTUWC>H%_[cWRi,^?*j9p)PH|1Mo?xa6mf8&S%oAcpxIwl%cDDb=VDDb>gBpOZHxfIlJ99l^>k2KWqfuhpUAvz)&w?60nbURVhlprcU?rbI>.eW..%rW1thcu[Hs.DC$XH(7&nB>;sT,1J:[DT_&(Ja<$V!;GVHnk;$!FLj$ng58]Af=BKkg>Y^v(8VK2.3$gnzq^aRF>q5@t7SQ)J9Z)0?k4P(;p(GMvOTcxM0#0hN+q#nkEhTK<W@9dP:j;xM5,v?WJbf5l2_AmXcc;cgbAS4$(y*]Fe_?WJPJs9+3AmLS>9lwox6pd5bW3mb7<?G$Dz3*5Km0o.o>H_h:49u!ImV.2vXl*FO|@no#2un;v%wt.V^&mV!X4g<<#*[w$IF^vKuobE,f3kb%$B%^Kw3TE63YnY_bjN$akg]rl@Z]jZfu=74@bp4&2):Y2Wxw10dT?|#C9.ubN)f[+g(PSUs=Z27Jn[Y@zpm@L]][q2zjG;_gji+[&ZN9z[$vQZuF92CyyooZDVxHxSj]rhgOFfCL7J3,N1i=(vL@*xhB_zi5Td<iN]]rjX0i+]gbEfVuQ@824>9)z?Sq,BdV@0]]zuouadu@&2]RM1Z!CGeisa*i!R],R.QGBTt|Vdf:#i5Bp6>NtR^_^ofoHL*e0a=PrfwAf!OQU9QBB_PEld]^LYHiJ|oxtSLTHjY&VAIoZTqm>w61n[CVHu%eX?b1gOl3bj+iEknUi]rbXoK*H5Pv|V5Y|%E+nyb7Lac%B<6LxyPY&UEtW!WvsCo,AMlz@%UlOl%HL:qmBUA_<i;.KiE65(s#jubQL.q0$X;GAUiiL97.5da8RcW4(z(S#5Cul(tRq(4wZNJ,>!v?i?MT^0_LNy7Oi%hxOe2]$GnE&nMDiGa4SXd9qV*3EJR?OzXsuoW%G5oO[Y3hZ6=)EUkj+,w[yDKl&j;_6hK1b|FE]ACUbaH%OWMiE*pHZ[W(BvJhsnnP]jc41oMn;f<cRY_a*9QIA0Afs))BTIKE^.QA>t.F]Ojk4tul,nC)l0?R!5SFsEia7Cnsk)n2Mv_!H_hIeWr4;wf(K,G2nN3GgPb;7jw@P)CbegvPes9hG8MKd(qD|E@ch|t6S$!@z;h(PDN!4BbFEX(c68nU@X+PB&V:F+otbq9UkK1jp8U9+E=1!v1R!GkS61qM2B#tu_nQkF%W.6Kj5IU1S_y;w:R*=A;?guA;TA<oiiLWA#@Saw1vVGcWw2?hli%9N]!6t[=mT<O6WVD^qE7EId.SSCqEp!Q2+0K[=,om^BJl%g>(&noXwVMO+dKHVT3Cz37uNhmvHuU?=@vS$g<Ct_^hMZX6p:#Y6]D($2BdtR$wMZp)!x+fv$:8f*"⟩
theorem paid11 : verify shared band2 33 price11 := by decide +kernel

noncomputable def price12 : Book := ⟨Tab.ofList 0 6 camusNats% 2183 "fHl1Df$uO%vH,VY,i+KvcZ]tISV,wex3W,O>n,$bFj=?uRP@CXS6!q#(0T<6p9o4GUYrTaR6<ta3*W4?IhMFEQS)YV=;SEUt8fcmUBg!LOASuhM;>wI1)<1;@DLibM3T5O0&!Ud3s*HPB*RiC%.ID:55f3=h,=c.2X<ff@54BZLMl+>@M<=rT1+%1CtM^SX^Dw,XF)c4WmL$9chPvhlf+iN1Tm_c%7o_w>CDEr2adI]..W2Yf3ot@[uBaN@rNHe[X#2DT|MXwvi=;f$O0#|KX&!SUNol^et!3|%zr7IoXzzSWE#CS,9QwZmb#]%.uzNkfMu|NS)c]N_5+]2cRg?mN=Vd_AHLTEUG?|XZ9I)][K3nHK7|At]tXl.l+(uTraC&=uzO*VvLKk<4^_TR9=$gZ98(3SkIJ!9KzdyT5<keaa2So.u>AXcel!iJ5X[B(BjFvf))wdy6aqsuQM6mnhf,o36ef;w&C,$e#*U]vnTp:PM]Z8z",
  Tab.ofList 0 2 camusNats% 3697 "JjKgM355paqC9i49V&>GND8McNB1IbAgv#On0Vo^r|(Fp%jjwrN0c@=$UD)p<2dv^RxYHo,%KOIZ.n9nPZ,cmX*+HeL=xSS(!2B^ra1U+G9@I8^,dIMua7@X6g,Us&.oH>4FoA_2sP9=x*U^&4B?tgTRkOVwC0]0X:pGf9s:1e[0YnvwJyheFB7ZW9#AQS:zG_pP?z2<07xz)[|k3*gt4$Uxu]KluWR4b_XgD:Ne|R<,+qzu%smpVcRU>FUV#iW:3pnI1&@_KUloJyqExo,exTrN>=?,mB_=]t<9TfSmi)2ZrVve@?g3Rk0TzGPl>j2AdK+7@ef;NK7G0[gdPv@Y3sbhir9f_pov4NCD:OirAZ&vErcPiLqvR,)nE=mnL>iA4uhYF6u1xk4u6|swFRvTO;M!5!vmdoYRzNv^bSbd>o:#>WdLc@![zH3dF$;HiUJKKK]oX&zeJhv7wj$6ct$l58KPSXb+Fjn]F:Py;BH1QR]yZv5(0c_1ZJX.YoZKu$e+1Y]b,|6XTvQC2>j8LNtTz]MFB7Z.x.9kSXw#t##hm?|Ng>FgffK@rX+$:Nt0q+6arO.?a5H9?*^8f_js7Xduq<^7.8b1zOwBP0w).3>tKP$T#4Wo5S49a]nl;X7h1|hbqE0G]ojrW4nz9AnnASwQXcd,<d@$t)8dXX=5wx;Qrg|HFx.5=$*S@frqRm(tffMW5M9n.c^TF,24GpOhiTU#ykU>Csl:Bp<umE3&q4HR9L*%n%8)<zYiBLzY3aP$E^N]rH2|k5wi;#+1:@>>x=B$C>]Lexr,w<hfw=9TtnIzwohi:hyc<5;tl;aAQ.Y.=x@,3$6++EE:cXal7,gAkwgxf;k?l*hbrET<&2Nn)Tezq!#qH1iYutYy(rnGxlVy9P3VgdL5Ba^0^Viy:w1.^WD9FTJAAnM(KclbMT89V!4+cjzS>b3HxxieY57AqfF@%2e3xL|,?IVcYm(04Xo>V>=J>SeNtg7WAm?zEHP3ELX7tok%8nt9I&]9k@,n^F4_KuEq3i4GM|!cyi%=4Nlnejzs1PIL@5w3f+&dXCB,WcupOJHu6+9:z[t],cC8K!BZq#6IVi]:<mDcL6=h^S|.PJsrR+^TrLAwx2*t=sYq*dMi.RbE]4EsAx!mQg+0AXGOQC&+>6Snk?fLsEADOy(n9YcbJks[;2RIcC4?OFc_untP|#+5?yWFU*4ZOMY6Gt2_clwAw<H#.tMuR1]OjuLe,|%OckCpP^&j6C!eLykau0YqvESA0%oIZ86oPS$Q^OQ3lR?4B<J<fj:@=K3%8z?U,8N:V+;IG,k7]:]6QWeiY55l0(EQfkV0sIL9D&_Y)*Jduscc*3J3LSH@gget0IDl"⟩
theorem paid12 : verify shared band2 36 price12 := by decide +kernel

end AggregateFinalWindow.Pass2
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 29000
set_option Elab.async false
noncomputable section
namespace AggregateFinalWindow.Pass3
open A156.C4 A156.RowsClosed.Calendar8.Grid
open AggregateRatesBook AggregateRing.Strong AggregateLate

noncomputable def price10 : Book := ⟨Tab.ofList 0 6 camusNats% 4952 "T|vbd3PPyyF00Ai+$|VPC?%QON*OkHZx73LJ$_xkrU]cPplb4TG|+r,w#?o3p<_6#9P0TI.9]=fqAp8Nr8?p:m4NxT@jz6A:K+p<im%W7WWxfCFxgN2J;pK3ghT8.7AW.LMLACJKmdacqN3@dc*:$#m|!B)o>:WSMN!urn4EN4MYY!wXDiy.$TN<yRjbydDKgG1S=JZj]FeAWp.b?APWs?!u9tLLuEVV)cHllFA@99?.#tNDD0U[l),jx.S4EFd$)Pp=D>8eA&MasKNFRA]#v5HP.NyeO1NKcJ#gnuaGF<+Ro^.K)J<16B&.WuGKo1h600Kq7>dXO_2B6vuOh7OG.h6r_OfHM+fy$=JXJgD7N7p:o!#(fD!at5N$hZeo#Xko3#u15S1qMj@32uXidk>AiXOu3<XOqD_D)IW(:H:I&%EMZ52QW@h[HM<)YjHs^Sa.N,N?SE*.?mhb!$0bG[$0P@NiVB,9e7@tbiI!A#vK6;#vK6;#vK6;#vK6;#vK6;#vQ2=&zmHW0:G$kBY&W8gDTH:;Vks&4URpveuU&c1_]joWF*qKJ!DFtbkByPwl7r(K|1O|XVgaZ%K7#=WN1djldN|M[&9XW(%cUs+X5fijziXJJdyH4<lwRa[*X@uMocbDedJjuEvidNfCx4?o4nQ5o[sKjp|][31J(J$m[,72vi3S#:wjzC09LW_oH4n9.ynX4;8C[iiyq8(FNKR:Qnr2&_xmq7)pA#Sd)_L]vvZ:#2?Jr6bQ_sS0mHKwU,64gLU!4|F1BpX9fnYnXVTcD7*L:tgrDhVpz0U,GSnt,La&S0f[7?ZWCq96alPO]wIXw,5fwy$[]m46O8ph.OI9*B55zT&i]K0nRJ<h#S[D,!qhGr|nL;>Or*d|ZKvE<v9!N;#9^z>g:M33s$XGGPj4tCCW%Q%Z5nJ^8F_i7JjCKFrY.&X:lvu*UpO,,Z_?IMwNIYf$Z9GBehI9lPj5)*#EdDGA?Tv#dq1J,]VfjW@Biz$)1w3LR)_|nG%LppmT3C<gO(VzGtFgJB,y6SiqGq&8J<2m,;pfeXJ$&H(>=wkeY9Ap5TCkOWG;N|t.MHvM.a,JN(jqF5.D3o<&njymsAX8)E62ej=#V.XOSHU$AldjI:(@_k=y?RN_QE*3l@lG?]kyd[OzA|t^<0JKUlHohJVMCFa3xG)7TNR_g574y3#k0=.*&yuZ+G4.wvQ3cn212S;F^GrSRR_!PTK4=pLca[$nh6rSTPNi8EX=%r2!%h0GAj)EJi4<+C4+1SutIc5)UC.&@M[|k5e1b>*?=.sJ7lvw2#3E#nFa)]!&3ED6;ok6UZQig.jXYC]rLn4Slb^@h%kf^?0%Tf3,SX6rtVhvT*UKgIJ]J;dimS4yZm<Rlod6J0[>Hl!jzJ9f;y29f;y29f;y29f;y29X)a9U6|QP+9*FI%t|]=+9*VB1gGt1Q>%P:u.ax2B5rk4DaXQ8BECZ^5QGBsi&uwiW%Ro?0J47hi?uM2_**pNeSdkceSdkceSdkceSdjZ)eZyZF*:?RF*:?RF*:?RF*:?t0I#*JBJ._T!qSz;83sh9cTNx5iy2LpWU&r?H|Pcc!tA(h#lT+S%?j+))wj512sW&?wx3h2lzv+v_E#(pE2(udgRosbw^2f+",
  Tab.ofList 0 5 camusNats% 17725 "WUuG10Ysj7l2*E9wZdhJU=#UUIz+@khX,[<S_46Ptq)lvKC;.9NDn84>D|A%qCt:Ixzm^PnCTHi+ygHcYHq?@wAUyrh7_5OkFT8vPNZVxF;4Ax;JxTP6^#rtIHn6g+QkBviJ^puX3Sa_W=Om]7w(X%uDF=bqI[;YqIUZjqC^j)6zU%^4w^dh5n7e;TAb];,U)k.at#HEwdk:V^eh>WcFseVBefqSpzm(%Ll2Z<$*w680oUH<ae6+G^yYOnuJtem^FSryiB4BA%)Zx]k]K4@PbZB[8=0>ij0|Bg1l?0cN>XZm^RT_E!nZbYoFJ*#T@P(xo?,@905kBC%W7yyfXPALS::h0e#|gFTSrQ?LXqhe9NU5Kt+sP03#gX+la#N9X=#03Kdgb<thO42@Wls6IU2+[8Mpgj^6DVm<s#$]=$SWHa0Po^EQf7iy4R5p:mEt9b(e09,,8_M8*6IE1|aa%lx]OcUGLRB+k:9EnAOx]dDcNFQz*GHdILw_x%Q<lxgYs$6rdR)03SStoZ!1eSrU:PNbe$DG]uuaN.i.Tx17ec5+O)_AmGNX#iICqltwE0f<@j<y3X?+IEd|227!jdrAF$i5+rxMw&0Yoh]O1O5r,(8LdURH^tt8V<V_&dlpm4zMEMOkSoB0[ghk.rk5jEa6ZClVd!P7p,:3JJFYOcn:h#@_DxF7Fw2r8*^nLR|e@Fyr;3T586gVoXy0CeS=JmoQuclORj74Z%T<,2edt=&^tbYtrjL?4l!2OjA>Bn4xD_kN6+;utLIGWxr5%)62oROaCMf0N@xmDP&xc#,#LXQnIf&U5VwaW,CviKtsvtP2$!2UiJ*EvV*o1OCy_LUH#or2:1xk_Y>xg=G+2pSFZpWKk>W1SP;]Z3FR+uf<;R]y$5<0XHxy45^r$:Jlb!tQ=RryuSR37G1=i^Y|)A_e)ZK.2w;rV:#l4|J_W[!|#|RLi.jp7QVdxHLt,(w>j0pYB(cUO|q|)td@pXN+7q3%>^ld^xT.);^ym3s11v!YxMC,;sI8BsvIB9Qg+p.9Si,h=a)%__0pXIME_3h.1nTGs0e(i0GY;LAnP,2d0q1upzVgOxOFGy6ilk]0RR>McM4JG2j)r@L%xf7L(za]3[4oJaCP9uw]Nu3+x*5i4RP:0ady+=278g@dWBrHL4:5CeENuJfD$MV84l1?QeLz,O>S;@kw&oPOz=6wo&LQ0b)?!@eOPLHTApTd8L]Rt;IC*42WmX+,U&qry>()ibuz#GWB?JgG:m+;*,:],A+d=.(v_FLfXXE.X*i?R8z_hH<?(P,=K6fisI)MVn9(X)z]W457j7F^*d(46m)l##+rECK?|PJ*[?wp=3Ps$hY!d%O*_H#CjHERYkgKljVmj^A6kFIG!C=5(_zmuBD;j*Rr54Jt6AU_]D)y:OgB!iS.=7)2KIpk3*8WVo[>&^4#gV)*aM9Ec8(Trt8%N,Id+3*UOu7^Ll3681O9hR.PEyt0JVF&@:ytD)vA.:aj^:aHL]0Nlm1R[cbtO4cVB@!NabjGMJO_QR!I=o2xR!Y8:$wn7u]Iw5IP$uRvD[P>9rxTBXSbl^uJ#c&K%^j+=)R&BL%7fMYT1ophJ#KKWR[pOvUPFcR*Z,$2.eL!<bUe13Oi@)uY5wT8CU]gr<XRNZA>+pJXPJ(t2CEd2BR&wiVVGllRl!+wiWjSHFZSdj>||C|ah6BW.1bAA<TU3wJ!EF%KTtNyqcyeHD^)M)&;?Fc)h$u*v*B>!H6ou;rK$Gu>hy67BKWrU2$OZxV>9!XG8CpjQ?+>_uWvNXN[24[j19rud]i:%8fjd>IVyM%q#;*o6PJO4m%YS9,uSEaHpA;G@27?9?3RpRL2sgKLNqTHp4H4Ro0yY3%sB;W,zP&jtyXKyo5xYfZQ>PNB[uTFqk.,(hDyft9#<(Ho^zPpF3n[y>+z*=mFmwtmT;xzFA*aG[0A22#s5sBX!@:E4z_O[Y+IJ!wiRE.[e2Sf@%pjPZo2edACLg_SET&b%cE!#307W$;Pl9]u0Q3zm1ro,IVz$Y?Ah4&A7D5(n4rmYrMo]+[Ue@RmyxQCY+:5m9rfO0NG9tE:SR^]v|u(k>HXedA[Tgh>R<S8#qU]]@UVS;G#M2f?yIF.RD(1h],g%AYe.Lzgrv1Vo;5gh.mu*:p(hJT),20Uq*Wc])a!dk;erPND(FTEu3h,cCXJ=kS+j+ugS94G3N?OKXB%!SuqDw,eS|cIoo=Y@Mqb(&oQftVHQ)Mnop98VimB*AyC5CIl1(o:FC(A8yEq6U?M.eM<]VlLeMww9xNY6w>9WFUBz#L0N$ZiY%wRSp?<xxG^nruTn^V?,V*X]kc011ALO.,VuvzmW;mzp@Q6upxTVM.mqv(^:jtSPm?g_v9nCY$ji6Y:PMTVsabjPn?4?XA0=*wV^g<U(gECm:e3&kCGtiCftJZZpqeWp]c+CVeyCYOVXL[Z[,VN(I(TvnrzFyTXk>S#ai0|G%qBTk<T80RoCzcfX|G|850Gfuc0]^(n@.j1;=O^V;5skkY.$O%_OQBvcH;JXp)mAb7Iyh>Uv&3k@(o|XMW!)uo2D4Y9&%RRB;uNC;_o0>uS(C>usnk6e0[FKOXqGdMEAA=uempvK<nD];[K1^@,[?e)0Wr$0wj=_.B1[D.D&XtJOnO8>p@!tAtv^]3r0fRAAkLisNwY3:J8!4l;:R*I0!#GryaWJQ9yAW#5$zWEhq7Fvp_^bu#x_UA3n8oDkA(HKZiUEcW;+i9_Jih5>hv#vRoy>P=A;V*U@|bdeRtC>&x<9r?=u5@#67P[Wx5Ox_E^QHo3@q[]9i|<xTJEDzx%Ko1]lAtj@r9*$@#&sJ)SFo&Wy,;%e&_I*#cLecv*DC6!x9P[;RK]O2<uFO]4:JZd6G[*P>ioV:vV.UIhe$D=lA%aDHxBi=n%[xXXM58^=.iFa3r&DP?xkS,DFB|Fj_GtC9vDKWtJg*iJ79M7mMGWcoMNUy8vHgN,*H!Va]!xk07&_T>uhDVl:+dJBu)31Iy6.396L^P5NQ7s[NTrhbNUp6MT=3e>a3XKVe!!x[^cVpiWDI05Z(JHdrQU!TVYo7svGk%Qw2o[2L>[QHCt3yjJR,[;x:+Dz1cP+KUs*#Jsqngkw*Qq3d$3kW>4f!X6fkvchbJ?0WrS0&Lf5(A9+AZn#;f9B(R:[(nv>x79SXth:gcB&E_6wwR?WcqVCSWH)V(GyF^!wDS?9XkONT9fQ4$feq+U^Y1POt7=];bPfdzal5[j6!$nKY#nI>4ag?BLs|:bT|d*rjse6x?>AIgDrfS^@jQ.A#gB<#&1&Zedd14B($7!TMHz%iPl.]zQ;i^czpPr2F*3oqm>cpcZ+.%WRv!rVU,5:.j>j:hJ2W#QHpSNt;|3$Lhf5q%AbQYcU$xD$MDgZ5be&NJOw7q;.]TD#JrtD@G]^T,ryOdKS^XM41@4qwOvoR^,;1P=(@W6cwe;::WX!OpA(;]lNFl)p,E35y31K)#m+JQ&8DYmW,uW#76jgoxf,[V1j+7>8VQo8CS[uJD2(bIw#S0EIC(Oa,;ob$irw_6P&;h;m7Z*O,2*3RjhFn^P@zKuPPhL8FUk<r1(JM*Y<)c,Xaa6?[:Vp,+|z_Bo[+q?vY5wY0<*ABsxz_u4zR4HeX!eo+$EZl9vTeJKzowJPr!R.mj9nlGRm2PCCzZ@3=uK*4A8ydBPHJ:K9U(rIK,4)vpTGAm+O$Ts&92XnT4|kgWvH@@kgBeaL<5QK+]^R:YkG9O65<0ZH*<IXCt+KPd>MrItOfBf1LK(h^mZ%kvu&](&9$dz&1c4&D(NHbqTl!1%saoCDD]uzqjaC@H3[7S48UU0NDdK6udoTf=MSf%6DIoO!*9t90N>D.5N=7,*X5##x+$RS]qQ6xottVllm#4fHQ:q?XSN8R,PzY+MOB9ipk.9%%O4p=FoZ4^fdu>sa)Md6cH_myY:ZE6Xwb^yc]M#*6,J@&6V4._V$AiX8.a;h<0He82b7itcj0,Mt?N]T^$Fl)&I>7i4qx^(F@:iPQT($+t.I:H]gYlR[#&1Hia#Zb=eA77jDJLQ[mTYDjegk0[;f7=6Hl+s5+dfZzkyBK3d?TvcLJ,h8)WbQbaWRAO4l]_;?,astn@[GG:?5t^,9O|nog#,QxA+kg,CL<wBC@N,&ROYSDRuKeetQES>)A^Cwc[$6M|k5B0p<lQDYhnp)k64vA)&Y9d57B|68;gs=u;YPG?a<|?7H4Ap)?1;5[A|Ob%,>zR3wK.cQR%52>$&Erh*gI[5R&wy]&6Ex&Kq;LPMbF<_o6(unY]@Pi6#DW<l?%gTFe>C;1zzltm+cbtOM13qHYltW:sAi2cRwAm:H;A5hzNUs!>gQ.U+zLc@tVn#f=cpwBDtzg[g8?k64vA)&Y9dsuo2dfjLKS.wWN4?t(7y6>Yj#+L#s:(Du^WUbDhob[![.3DD#3BKndaB#jn[nnV*S>$9Ie]i+0?7C6#rFkIH4;7i)j(CMk;m5iiZ=xf+NO>YST)&ZYZ#m)b3bQ_dc^;rW?g.75C(ppcDpk?xcixN>@UUxHtc?x@pAnzcPjKK.#_>c6X?xvr|j2TPNLKmu:+UxB,O[O:ygk8<30bFtRxgNoT..:u6xs1=IK#I)I8Kgb^o_P#^bg+&&Gp3eOarJok*AZcM9AZ[!UT$c|vt2Eifc+%a5LI2xTi+yVGk)aR16$L:VZlrFWVfT2)YJqg[@h8I%?=(A)Nml|fd?4|U@g;3,Oju4.>EgI+hp]=PRh:t@m%,6H8MYc[2c$xb?_sOz7Rgh(.L>8$lMaont)aVPsx8Tu:F67Wos(^jlIZ_QmYE^76H7TLJBWAii.a3Yq.wf1(7|.)4!KdD@P70_!YHsRdPv]>7x)4<7wp>s?jE:&^Tt>Is?&6ZvXg!MHXzvb_h<ElMKtwd#UGta*8ExdQt%*Iu.)C;StGji4:pP*Ak<Jn]IIv(1$7659P]Q!9M[,8bT:Q]H6Sb3%vG5o,zLVstzZb]HnI<cnnFa#M:^5ku!vD6iBEJ=MO%T<PZBsduz%(f=$3EjnX[58.tI3UoUi>xU[#JCnm)TUu=c=&xww5t^4]oPSS&hOKEcPXVAJ[#Xt%G3t.:?Nw#N[aL|>gQJ2?2iwK?.C9(A!nGc;c04@gav8PcVDT9Thn!i+uPFDdNEM>IdyJorDCHBzlbSfhynPlxt,gC!p$<50wO4A)X?^d3QO@cPtbx)i@t%I5SE!PfYL#ha9_h^z8V&q<=4CCf@!F[%K5N$JO9l$va|kbU!Q1wfn6xM%+:LCIzIUv@_2oti*]ItonAqiV#fj$n,aI:wC|b&sDRFg2uHoF_hH=<01=I$gn[oc(u?8zrZeqkgprhF%u!c>R<dR^9CTkll&1Dbp@rH^_IKEMrm?oNrRwAV>3![$m:1wJ>a:A6E+n],P2nfyt[y%y?CS_pIkilnqCY22+U%>oba>uTiveMiXgdgs>=1+oMzcYT8ECLt&qZLYcKacDixAr2mxap;pESoh?NgulkwEe>MjRqPeOzmEl.jOlN3]TDUo%(W*)J(ATI6ZfFs6T6l)97qmUOZg:evbPO_uPnB2j*3euy.C%w&tZf1ub!eMz!Ouc.s$HafP1:8Z:2%ebLS()Qu(w6Gvh+>;:ZY@uu6wDrX%P,Q+cXOr41Bdjv1]4X6I|P5ACiKd#!#cECyqJpPIa>Fv3*b_s%T_At2dtgajS0V8Il7Ub,LOS*b%]a8Z5<gX?]Bl+e.,_+vf2tIois2!f0[TDLAkRNpC>XnfRflqBY$UR_^8<KkS@UN.sC#[DMH>[kSDsau2bX7XA#Z]r2T)hJk,.>C7NhIrRp+Ln_b=v4GMP%=N+OC+.sjm$n^Ga[<a|d5B|GE:akM&jX^#_;Z^gTIXqRC.2V*rc#l0g%SHDP9O9#;&p8aW!^Z_ms^PLWNSQww^77)BEh;30#?Ht1HbofL]<+Qnz)k[dMU<Cd]#09xjMGjhZ*V7x5NwUHnB=rK:4.K1@oW<11Ku]&1;=dG7B!g+*9@pM6:6G4AM7&64$=+Ng*8M6sUWj2M,t[E>8ki9wo]EXz6&kG]Io|?nS0n4_N;[Bo0b=Zq$WPj0ibmANO1i,,9X(D&=eQgf7QKFke9gZiu!^l9^X?K+c20$p]uakG:40i#VBCktIU0#?#ETDXiJtIV&S79Qlr47(i)nrRQ&EvLueWbg]oKEiJf%GTjF_BRJsO@*]#tgM=EYEOF>;E7OPP1^xFmp7B4$$MTHT6qb!|!)7.c<|z5GHS;a(eU3oF1V2MonqZajly^&5_ABrg+RqN6b&xuHJau6?MGBzpkja)*[FLt7uJ4V5_$Ex+BNas^G!5l(0lGf1(*eu8XjJ#Mg*L|Dgcil&S6Rci9Ljm7rmi1aJdv;kGG>MtJwZ*69|3wLl,a^P_jgv)aPY[cLLOiUC^E[O?yWScG)AX^kPI_rieAZ_WwXnFiuDYiBDjI)q|ejihL@>2Z_Y3G@Gh@e75doiHhr(5k%ZrME40G6fx^R+FlO)!(Q(QuoF^2]$pz]zu6L#!&U7Zb.nsVhAjW9Y.l+V5Yp8@kMlC^=nbJ$3ev9qbK[510uFVnG3#L3Rd^X*bwmWPL(Hq])XGf*nXART^+U?zWNvx4T9nxAQq0EvCvbJc9x:e+G%:1:$WAaNy$pz]zu6L#ambX.>w]^[RvrSAt0FkoZ8VCziT6936ryDpCrpkvWQrv8LhO7+e_Zc9F3Kw^OtUQ:+rO|SO[U]ncv9hk.;dK;$v^3[sJ_j(xX#<8!wHk;R5LW1,.G1Q=lSg<P]fs[b?jglvv?uHQrrVZOVcf|$V;8Kmdwtf.fB^t1l)I#w5oUw^MOpiVpKB:Dq0yOY5_7A[lQO=Kh)NnY^MwLhB:(Z@c_o5xpW6UJU(oSC9|9FF[b?w;oiu,rl8GrCAmDBh$)LjV^Qt,uG24Sck=bS(b#SY=&N?J<]C8ssg$Nf,rf<a^^(h|<(=$W_Jz*KA^2$C*nmFenj4d$)bCzbh)q_%z5OxBYqek8D:,=]].$.3H3h7U+8,yCf.cT&deIaZ[+n+v0hDD*;pPHD:@vo[!ad)RmD=5)sgfw7W0POgcu7tCc5bj(&h@4=*VC8jK5:e1g:$snD2Z,?CNVs+|:W3&UF@b(gpIUv>c8^VLqtux+4[rrPOrQ_%owWh18U@+jLgL=Zk=fN#H*G*x)E?wIpdDA!F^|)E$kZWeb1&Sm@?emms:YDiw$:+vXs1(o;$qvD$dZPExX6A0t_)J@QXAMQQ4LkmAbf70f4cJ;]Nxs#K*z]utb5N3[vMCj;PMaJKX6Y0Qru?+]C!>*a_go%658<3:rbv&MeoPlvMNBU,%:23OD25LRPg[J%n*:vB3mRYc0$^oFro&[5^$W|!xZXqulJ36[.#NQTFjk@mxE*yx9wHbn$STe>_=3IIxV4dI7jiXWXYj#]>xoBiSWRw]Jq_SAs0e+7qQe=8)rMVKgonkOw7E2t$WB=CgDyD_;hJw4A$NaTFLq<Bxi($nk(I_3q.C(7Iad[r]]^!]LVkm4uquL6*p;Wpv,&f^fE(pitvP,C.NU![S89nCKBJ5BGM=D%BNkuXzv<Bb|6L0x(t;<x(sX;dMT^%xcagimlLO0il6h?>_F5brT.$8:5k+ylQ<+4+>M&?e5kr3:C$4isi9GO]+8P3@01566?|8Juszd#]siTb8pKp$4y;]UVhF?W>b8oiHlMiyM!UU_FB([xM[gOdTGbeCIQ[xce)<<wb.h8(G6GYaBL|Scg!$=rxO(Ck&Y2;B&PXHOf]87#GVoMbcR:=]0^aw+]|,KlQ1;WLAG##KAF!=36otpOXxT5^7%+QhU.eT*1Rnjp?^M<KxM,&%iN&lFnd@gr=uo&6?IyF<tW@q%JpF=|7hU3,^cJI,jU1[spu)&]_*LGef73W2v<BG;w#IsS>E:];4:%_x;a_Fvx=$eT!R9CAGwNW7la?QVozu3N6A<4ml#),aFcXh7j()obnjAM+GDHZgtNBUVZM#C%Cghod47iN*M.gFE@w^H<thZ5&k69vQwh)o>oZJq#Rx0e1<drzout%t.M22>l>Gud$u8YC|u9lFVF3Z|G,gxf6ZMiN%;,Dp8xk*))unTOvcv!tKszGP(d&<*)fmb)EGCCZ2G8g))8k8B)]BCfI,1XCYF>YipJ6iJry3b#mey,19iX9UeBq0JkC&S+Ll0<Cms$;vEwg#pKlD*[3X:<2mxPhzC@G(N;]JKXipqR^<_4dvbMNOd>xh2SKjEZoS!4rt8483][Vj8[j7C&$>FoL%9h!;oMnb(k=xIGO8jE_n<YS*Xym7_z0Y]GlX2W%<vn;p0(.AvRl>wvt1jkFQ.w9:d0PYMv7=[GxY>UeWUv5Xbn;k0)Q+odpkwsRLGk1^fJv(,TbrQCc:k^7%>%yAeuRHixJROY(:tqTxfk&X_g.TRwvXiO0|<$1#42!cPpsYriVbagVMUH;A?FY!wG?>*IvAakKQPU|@K^ZLZS]>8H,2sy&yEhetz$:8f*"⟩
theorem paid10 : verify shared band3 30 price10 := by decide +kernel

noncomputable def price11 : Book := ⟨Tab.ofList 0 6 camusNats% 4952 "M=4#)0Yp3;iVbnsIxaMRt[vJCf?98?MUPPS#E,iCgXB0f)dl24[xR*uu|sA1y82IBi8z.>nM9a7=aEj1(+oU,cGBf$w_Tc2v[h|lkoq2!xq7G!GaLg=A;<4q7Wg.jn!xM5pf=j:tuY9HRaQm5iCHFp.;KxCp;52ijpM0!p.lVh*W6K;1e?c[$K+4r82bS,+qP<^,XVDu&tvdPM0(0KKyvDF7HZ$cWM_QJdb)R>ec#.KC]Dbpe<1=a1UQ)L,iPcZ,>2]OetiRd+n)?ZN@9(&,@bU79^eH.=]Q][#n_KJH$t?Ttk82#J<196%uQV;Ko0c[=Q1N*:VjaZ<m60C2B59>OfHKb)IXcD6eOZM!35Ga!BKWf#ElEy(7wGn:7+ej1qMj@1s6=J9e65So31wc!g^v7!]3[3!]9WA!Ni]=)gkpp[HMnr<?8u#:t3u1.F#tDO5Q^$I)ZEG1qMDvI@%AO$C6at!r8sT$KAB%9m=Ad!kYU0!kYU0!kYU0!kYU0!kYU0!kYV.Nww:9N[^QP;T>,Vk([y!U>AAsaqx1!D.76%k4(jevFLflhZzC>xhAf4@>5?i90?.>M(HQ.@yrV9^grKc?3L$^4H%#>ibP20LExQ]dCN#%vvytHdaj484f%x2mt6[FldO6yg?L+KA4aZQs!)qdQB4J1pWAlzWq7g1MN=|b+n,m1$<z|aQdbWYFed&KQd_c|FK(FH5m9p8RBC$Fa#|F);_4bBnJ@HSie<fwguBUo4n<D2U|=%mV)T>:SopDkomx9fsLJthme&[Z(e.=u#H>Q%8Pw+JhJHOwt!f5je?1AYHxYmzk)HPOD@DYj]^ID<=bvZRKE;S1)<)wX9sk[M%NGxeV:ULkfzC3?1VtKk#Ne$E<h&Tu97Dto<_<0ybIHtM>H,va5o<|QYNHP0MHZ]U;#::#QN#_2*!mB?3#]dZ@cr?:]If5Y@:dZe[cEj(kR@q$?zIz;h0XeN;.I>.9n3!gY6%>Fak%QIm585WJIOL>A(dZF;A(<n=T;FX3CCo;P#YWS0z,]OtNw[aAZ7uG#vCxZ8r6q?5Elmx_X9^(gB7POEo>0sJe*|cMbz8UbnpY3pq8.+j5Dr:+5v>KS@Mb<&+h|*EFw[NK(|jT!@|C+kh9JjR3SmLlAcwo@tnG_[l.!llA_lTCgtZuqfq7,Auq5(bb?,4g59Kd2p1)cK*%OGZX)Z0l<PB[=5+3XaEB&EMh[?8?<:ydgNk!+Fh6QHDf6,&+!8Al%uD4s(8;ZI@Cj:C[zKf;@CnJr2Q;OwAA%t3sJIyAlqw;CT7vmW1k[ELJ1<hxP3pHqm=A5oB<vY;HNV1Bgehry1%fX7#A&6tf+q;yva++4kPg=nZ_+aT=^J[^Ed<|!c;@J;xtfLWDg1vA)9TsYWUOxts+9C:uN,Zh6952Y5tq&X5tq&X5tq&X5tq%g3Hu2iAQH4T!*z|KKjW#S6Vb3Z8hY0|pz0_QAoqoM7B4ni_)EH|ZKJMdA>5CN4uQH:=4(W^3%XljF6t9|AS+K9E)caEE)caEE)caEE)c_n+PHa!],An_],An_],An_],ApD?<p=yW]<F8!qV#HYcW15p_)9o3s87|%P#9Up*(Ar<f)qSTN2j+1DMG4>(;tD;j=je.bm^)sjqC3j_iA1YgcQ=$Z$_R&liW4",
  Tab.ofList 0 5 camusNats% 17757 "M=cD4,FF3<vJ9E1d$6$GZ1^f9WzZ9(Eq!?lxu;)rq)OdWW=4nwhVAN[y<N]CxUK.K5xghdBc2QedQOJ]vrReK9KCbzK+RCAj,6ooiNhBgj<3RUI$?fk>K|gQZF>@1IJ1n:KN]8$ZLC*J,V3UaHOh4X3^v]>J*mp5q789Yn8yCpuE]1%F9J%slasjN3d:EKrzzUMiN*n5W=LA8WtzOSMhQzt$aw.+Dxr_HL]riKDKckS[P0[TP;.&MK)fU^v5(*gY7Jt8iB3i1%)ZyeIgUk8Pb[LP3Z!4Awo1Qrr^EGjXJPA<Mq#c+,o7np?XJ;]xJsZLA:wTgd84=o9TP,+HpZ]<&oFrx_hb%ElsdYZh@KGfw$4S[fz2f;Z].7,rn|<#Q#f>O3)lfxaH)EMMf?&ecYbJ8HZ]dH>4A|5=!qELF_&sl;xy*]trA|zi?r!Ogca^15P0I+#:cU2y1$&my45Ax7WTGesKLj]X*nJ@_6eqNu!Z@_PbuR)NoBWyBcwuMwGA_>IZ.(J24itAeDg@[b=Mncy7PQc@J9#?9+hKK:LSN9IxqcI:gBAw5C9#Mhr=3spcFv1SKbY3Kc|ww]iUXvEmbbaXW)jma|5KyO:Q<,l>(*7Ap(+)_gQf!J+TZ?#RVLcR7sji#lM5_6ag;|BMFm,6|w#n4bdG[:_B9.:z;ix+WGVKQO*;S;(>BRw6wK$;za=WOu6QQx[N1kM|qLb.)lj*S34$VPEgd?Bq_ic$6YK52MKLoOfZ)b:h*!dds[@O9I>hPN=pBOHz_.SE>P3Mj3O?:P(L$hlS;s>uCsUQq17h4.1:F==bPUz4Jsk%P7mlfbLnS1F?pUoC=DyFr|5!1m>vqSxnpOos4AH.%oB#HGZv*]YU:Qp+wsQRI7z0n8GI^r8*V!=F(P;.1t4G:Ta6xEK?VFpvD8jA:HSW!6GtQjW,A[SiqYdC:ofhN_=Shi#9ca>5vlP2TZAeS2wpIAHXaL%4D>|ptwQDHnzLPxFVhzm4?Ch2!tg2<E,|TqK(U#Hx|*luxV!k&Uh%paQC%L+(!&a:hl24393pG<I(UfiSh@EaF?)gT72ACuAKa!28Xr29U@nSp0*N:&9(@pDN%MLmtTp=?rjhDCZI#.pL07^@k#>,,V2p!+aSy1;%a.&E6sE6Q_b72EsOWP*o2i|Zr3@Htkrems+cdOd.]Z#J>.e2^%eM+EiT?>A8sj1FRU*hrl<64q2vOm&cZH6.Vuze@<=bqY7.x0,3a|7!$vF#owY%n)r!u?%qBvS,#_)*luXy5=r$$XrHrhw@mOqIFX^5C>=VKF+7$ycBe%dCC&6u=D!kcL[b&XNxC>=qDn30V:BKP4ZE1=<rcimWJ^T8q&&zQCY]NllZ:#p=!FA0WeR=0_0xPP72F:f5iaH5C!W4)p#DOVWR9RtMp7NCnq^WZfnRiGI!?|;R<2m.5c.Qv()RRZFgu@bj1sWE_0EX1_olJ(,.1h=UQRWez,qVR|?j;tjrJU_Rw)iny=lu*|Zv9XJtOz_?m8EV[O93WM=O@6XQC0h6z9>oUMXRmYpIMg!d4??woi.zMsaQU*pLU3dkj4xb^a!,>%+=rWR>SGaz[HX2I4rQGZ@pcBM=St2*!!e)fg9_yVvNDn+1p]>Eb&WDcnX1hpAN3Ln9YkF!v:qjyXmd4S_fWBo=:Dq*xWs9SqW??1DV!R]#JDs;CuP*(5DJ+x#;&qaj4qC%Kh+iCf0#_L9Ul<1TPjDBVQf8E+EZdpY;M5]_v@|v[M%(d#P!G&P=T]EZYC+Oo6)bm2u:eG)ucZVa<;jsO4<Eh0FW27iLQ+;.DC|[$]W[@.mxWrbqaqz%5!5aWek|JpUk^tp$sbs+?^d9_O+]GB|!Ioq]:m:Cs#MThFu%rp%Et#XPpGXE7JXA,c5I)!yeZO!Mupz6TX.4Ua$$Miol.mIEKvSIjGQP^nl$=*nq^I4&3Wjg.Q*D,0(t?%Q)O]sz!Fw4;3S(p%Et#XPpGXE7JXA,c5Hk!5EE6c|Arl=wod5!;#ICVASx|&ww?3oLA)679=yx807+Vc9xMyU2If;;;?0c+!z*JQ9NgY&rB2;Vd@?uePp7%:)Px:gds1d0e0$(jRBd@JpSM+gk_X]x*hUaN8cWBv0n%HBf%FI%,DnI=$FKNZ^s^jPRE0@59Obzc0N57M&bX.j&om@(lxr8(#=>!=rAlC6G(Hp&.@|o)GGjTJVJ*=hEx+#OC5J*8hDluL_PsN*a#X)e;CK_xTcmvsSvM@]>3.Hc$nJv:Fmx8<YNl48H?$E5kE8Lx0AX@0?_K&w6$NJjB#J%<!4ToR5+0?Nn|_oe=aSR=9QJaLrlZ9x+yEYcVDe0r(GR7=Wop)=@Rlk42ahlDyl]uNPjH8PwVhm;)A@G,L7]5).=E<>n((S#rnVqb#fGYpo1g3dU@9+C%tpRAi($pFpX_*K;HOBnxBvW0OP>|dFU47u)?KS,Nl(m1ZonBd%s<J>uq3F=n9Iw:fHrp+JZ0zF1qdBqh4AY&N%3C5IfI,UwbzM7#Nr2A&eji1rS4EOjQB_5^U?n:J7DS2>?_O#r_)[1p^CxBs6gWBsrScqV:ten|Lwp]r(OJg#JrirvC2Kc;SBIMsbJ*s#3I.C1#y=*IHJS*Lse$Ogx7_C(6l]@nHrO5i4z240bw!I?V|au!EiFQqyck97yjX5wT;+VW]@[C1:8b8p?Q4sEj87;__k^,W1i&y5?1?+ZTDR]kc!_.<:4F!q,Z?u0LrYvfE)lMjhs?la4@5x?tmH&eNEe;l=c&s=xDw6BOm]=Ylrm]Q8%luN^Hb]7RKGIb_v8iY.zG[;!dt%F|>A2zA?orqZD.W1K9!JxTl@#q69|t8*[=9LCpaCJGa?4+niXP)CkF&YE;Lt0G5sggB.|rm0bVc][eRbT6+A&H1!zb!fflEW=A@y;O|QC)4eZXV!C]2pQ[23SBtKaq%a;?7WB0Yj.A&pbntmF2Gl4wyelHt1iiM,<*pmqMqkQBgx$H.nz&wpC.l5M13&?)@o=QWxqM4F,_!<^lPa#RNM.?u@c@?:2*C)Y%VWwJy;4JA52!uv<6jG2N$GO+mBq,TIC[FmR2DK?o?hy^g@%<+G,ZiGC|V)t)#L1q%1SM%yQW8vxXNYQl%h=da=ofwa8b._u?1%(H4)ZSSr&4+7rQjs,#;9)TX;%<l!>jV5;W.Eja5;W?XaJ!zlb5GRH3=KIi!AHm#W4Xlh;$3drJ5D^O]<+v6vkh+F9tJyC.[2]RcI$4MyG+H]Qt!S4ufg>ui!BkFEHg)Pg95nN*AL0@p!a!.Nts,6Wcs8[nFSC^|]>aR+LYQMUNJ.=tN;Z5f*QS:4JgUo9%LcfNpMr#fJjh^=d=;)rguW?Poe*sPV#)AGVUFW$L?Q!e?XPKcpgA).=RJGyE5dItaWJ69K=XP@PaC*YFrmZupG1yT)w%JTX<kOlb[5f[Mwu^nx!_BHH3Cz(r&N=]1tg$<NKggOs(Ur%,02)nUg3=x=)f$y$LP05QP,=3]#3HIfD[_F[5#TsWgEBTp%D,fdtC^)N;B6&MI#.ArO%3xU2A5(EUUijkHG@ImY*mX6we@H_CAhYj_IvC+D4Ivp#:J[iS9+HB%!C]J7&hz][U_?]!uwQqPcWQGbg%6<Tvh%<&hxjv+#=q6+buTnH),@Vk&?[zJXON$r%;*t<x,Dwap+H:6[.n0C%oZgBA!KB2nB%,s19Zy&eJ6Y.,Nl|!g!+()#]U]irIlGcHBd@%hkfEcHkT>bGr^K3JBhX;KA%GIE.w&J3TA6<$=O7mmsH),6@Q&=S$Xp@0)JC;kyEzKVyRZ+x@0OPc6x0Og97hU%+EyGImfrBs&zhrSnOq6ycSjRKD:Z8qjsC*DE0=h0zsdZj:QlMdD9tDutJOa(d<x6X6>W,5(BElU@3G>$NhnlEbv23k,5._B4v9iTViMuL#R8NV1ZPNfj@EPO9qpqyX=zK=2i28@=lLU,GHq0pppyrqnx?tF?IdjM$uZJC$dnM[B#(r7Q+X(D1<swq8_2(nNzLdg|bW;,omHBgw8gxnTH#JZiE4Cu$fU+;S%7Ol+T=#=x,C;?]!V7S14x#_ET*L=I9m&W+4.&tJ.Lj<]%)q[E9rt:glY:cpb^8hsW4L8hTOPUiJEw4URW!QskRv:[N>!6z_A;d.mAc(Id3>AOu<tqyfCit.I|44.BE,%$Q_ewx?^s?StoPiK;>*QKmFHkCllv,2g*$eh&Br8*)Gj;A(RoaSOtHZEF&eygEk]ZQicrok[@eEEEzlB)M:=owlcorh^OuUoN],41u4ouv+XJIlkE^$C4p6A2LQu#I,uW,H:tN*9NbR6cG7^S*B7;KA?BZR+DDvBUC4Y]1ekOoXd#;b?N<j4JSF^RW&lciR5HPWPpEf:s[*qp[UfE_t%qv7(G,dLh.j=1N)4i?f+u>Jd_=EDqN,_&M9WmYLqsf])TxK|6f$95tYq*U)k)x:(HkuUoN],41u4ouuuSJIlkE1cbg6+Z.prRKpf]iYbL|VI|=RD(pHM>nM;d$EPBFx[p2]heQ1skK!wrrq7(PfIQQWdAUK]@]jvq]3kd<F0q)#F,_..dR7YiVn1q:IDoNymU6gdl0Lk1gP_SwJFaUc4%gkh^Eq=v1Q&j:22grb8)R3iB^f<&Ne$eH99)Hd>tmJ+@E%r)%INAkl=)zDuTLhk=ARoFrm|HDrSDUD6ZKA)^u%8+tp+>Fk5,Lj?_V;#MlC!XV:pujZb+w],>TFG$HGK%dp;PD0&tFC_j_nJrl&6)7Qy]n$XK28jSx(zj5ZwZF]pxLhqq@6hGCo.>hF?DSEzx2^sY4^GOWCdj:8$Y,sVPqF@V+y4Ay!M,YN_$H<.)fULC0^A8N%%p=Jztd&Yu@kbgeZ#$c#bgATmK$SdCQ3:&a=ovC?Zv7NdwbyL9wDzt<PLP?XZ2(+|yV_W;O^R;Nou::pHd&5;!K8#MEO)XcQlc5QWXBU1Sg,!H>qFNyN,VAFDoY#fC]E9An_DSNj*X9Mt_,8+cZ9]AN(!%aLu*+K!wKD6GSn>)j+!d;Iq?KhWHK|wi6X<4H:lk]NoT=_Nc]suF&K&=>eMvC08P_[_J)LPIapF6iw@SJpx>=2*rT1Yn4KIvR5?DcuTopx]L^|6|@)@9Do=eI.CkB(NhSB<?9RlMFL$BdVqM3=vwAm>!&,<HF8uh>vy51FRX&gbEbcyZpM|&*_.$^QI6C6$&qI$UTLf)49!Yh7.?Mo?AqMJk72fM%8OuS21^(aDZhvhNVfLt9zN4ts!E;bjBSUq<EW6JXcV|sULwC?q_[0EvOH@A3.ie|VXM_>G.gypNx)s:DG[2W0Mk6@A@YU7f83xkl&kyGM2b7g(GIBkY@??vu!Q^A&Spuxd1T]mm(rc_.,97t1A=;.(uey4Pb]8J|YEo52)rV+jXC*2Q83d;Bdopc1@bEy2Li^cVr_J!4[?Z^^.@_V@x8MPfcxQu6cXeq!CR5C.A^1MgiYvuEv(>h8%(=:$b<zJOM;q;q3Hd6jA<n.S*63%[.7U#OsEjFAF%G&z9$jVq$2lpcg5#jKHt0h;3B_UM6KVJXX*P8w!#3(8=j|crSel)<x(@7;X7!kL^IEeIT>kSooBEz=q(8!H65[U|g<eKsgS*;i#N_>ILicO9t@dWkFt?ei:G[EB0HWb5uUhbYjY<q;]>vH>.Ccgc[$$@f3A^$$LCv%QRu0e;Vj@L4UD#,&LmP3eJ^&+Y;fF)$j?w<kv?VxohNXrU(,xo51ehVTb,k*4jTm1JGZK8?wwcW9tG33L?7IAm?@e):k]H3?9U2<U+L?icFLB8LB?j[Z?]>$3h8Y?q&L;7yF,zh36*L__^0ir?CY$xL|<nD2k<A_.LM5Z;ivc5Yx9MTLUgSsfOM4BCIK8_|IL3H*<vX#RyLjV:K>V)pYZNPEu$XE[u.ec1=waBLJIZNjQEUke(ZI6Dy^eP4%4Rnh;nV?jkpM.U=eAqMTd)+UePD1I;uuPFvA:|Z)44c&]p*YfhZMDPVt2T$|8y]43n%G+$EvfI1wB)YyiI2o_VO,()n?w(qtPkND[M8^iYdJd!r(b6jXFcYcCsEbRVBHf.xHv=iv>Z(XP$!2K2,cR6bf$i9GZ.D&u]f&RFv%jMeRIo95x$k+Fg.(ir|*1KeQd=LZbazlAJ3.g?m_%kT:J!6S7S^S,mtXgK5jay+,vf?dViT48GB.aPbP%257sdF*rb8Kil_|JX5EXYX>?PGiY6ZT8N1XLuGf&Nc#)rlj2BvlNOs6a<C@G0s7TL><]#IITgWS4]OfmK[q<l#UuX>oXn,uy*Pb6Do|MRvDhgQ0Bm,&kI|gjm@l)fEv)S?X;XmdjTt<+k0%NE_:+$pWheF1%^g=cxOB?*S&2fy[>FbKgwd3qu^sC|?:#)c>@sF3bJCoU_#5hL#o)u%<0F)6Tb:|hnr@j_NClRuy]]V|nQwWKu@kMHMVy0sLt]0K]M|w?Wa4]HcrO,b3qT2@>e#j%V?Dl^*pvnrZvn,+S^h1xW[>fZyNF#B@_,M,VhD+d?tNft^?+k7ut_i:SQ;T_@M|kR0<F>[h):U._IO8agS9rDVt6>uVbu7YEEfdO+FNQIDnIUT#:y_?>@f0,N@n%.dWos5?F?^]5c0W3S[PdHOtSKat(|;R1&_JW1Vuxsj+E6%jMQFJD@dFN*@BS5m^.DV6L[Qj?9nO8z;dhOb=GPzFQr.rE.9*dMZd#5SY2rh7_Z^Kkn%;N(kzZUS2C*fZEQ)BIZqLv$^Pm&,b!Lob.n3skAESbD[HQ)i(I:74Sg5*o+.,Z]=&q[UmP)1MFI#+@Lt.O)59)X?vK=VgEFc$]H|61P.:W.SgYr65Cl*HWlw7IbP[^k[#5QYS5H)>q$pcWHjjV#TKTfUF>98GV7$Y!odKC$kE1nQG(GVibiUI$vt9uwSp53;_hLeF3:ajBa;fTQp6B))tE8%%Gd+lo=XV8HJ<!^M2,f.!hn1!_)c#=(.b%.zCMzL!F@i,HIGm;Z3,FZ()v]l!OIdN|c=P&gj&T_>^m8WnYP%mxW_!iQ)0CCTDsIjzh@Fk)tZ8lDtbIQgU!P2T2mlIiYj^_n_LmEBEjuIRT3(%CT]Us)d@:,,?G:0EceW<,O6>ju,1;V6*?=xRK9MO#P6^=zoVG0LHH24f#GzHP$+.)>oilE1Sse;PfwwyJe+XVVdt|Gm$ts.14U6zssto^S>g4EgnIN.#a4y=7]@KWd&#cn(HIg0Zuvw0.;&#P<V0J%qp)my2MSEi3@VJslZ8ZUb[F;8Aq9_@b^(?30%i0rq)Hz9+Ymukr|?]7_?SUBo5fw?.adAk=h*%!=Dck<I;<4jVi5GyF@Mi8$^ftmo>$=kHw9Jl<Gu4wPsdX4KEs(HTxBogWVi]B(7O8O+^EEe|KFE6vlk[Jo2rAFXjJL6Ji]G67g)D2<*m]]i):JU9v>d0^?^|DB@p?#%0Z)GcVKZGXHtu:$80;+IALW(Uit.5*&Y;3oxJ4PG>c)Lw?AO:1<J^_t9m!n[A2iFlG8BTY,tgAv.?q33fqa#5T5KZu,Oq_L2RqJQ%8?0F[k(k3P2VEsbxO2;Hl$4f8$(I8wEH3.4;+kSvGR!yNs!^kaZcWh#E*A8IMFMhcomLrvvX0]w=(5[gp<O*@L!C4og8p[K14x3P_TwP5g%.Y7R|0JxtQri4xG?gAW+Vee]t*[5:c@.mRdI:l[eVdkrs6W4_3cwaTz=S!]az*1neWcOWU6GHoSPtl9kLC,x)^^qKu8Rfeny]]aqVRoXCn;P##EOf%o.$IKzU5=MQcnb*L]rcudVx(;$BP7&?h73,i24!*MLzBp3MPWiTn>xCk)zbhmS!h)[us;[m])ir>y]_g3F,;nY,9qIbOzH<V=prf73yZPo$V%cWy<Xo+jPh&]Lsv6,lR6@QBQF[$pCJUZzlsI_BW_JjIJE@Fe=2d!bbqpGO][<tam|&Xo.M=Vc6H=D[VK@:.3ZWFrm,l?qD0;UO]<ZNB2VKD)l&!c)Z=HvV$w;AV?B(v@erOzKN@N692YnXyQx5+zLOpXjD_9OLcR4a<|HbgycS:@e)yTb!9;?7UR;>cI_M<94<0c918VEQdC1O4yEt?$rQ28&n,yddW<nC%z;|oCwtS3vS^D4t&zBW<B(rIJ]2B5h^n:+CtQt5oC1JI,VSinE5W7f[!?o3<Nh5=;:MPPCev,6rd#l5EmdehBwZjDkn!Je2[i<.P=<s*<btQ8o<Gr!E$h2#fP_Qe.]JWP%TXeLkot0)OfBHuKxh&P78<b*AJyZe)!,$bt1UsOxi0>NND2>2RL,anQ[TX2do9Ti,(y*oT:g6xF41WHhlFl0D$*f.2Q1v27GGl6wABBca>Ei3KiH)g;CQyJ:Vl!R;nP1bd)MJU9|>_[?64wp(7Znf+)b[iLX#@#9Y[Zd3cA@@swPK4bPq5(z+.+rLI.51Yn:CF9[MUV@*kY#AS1M6:OW(.LuC&Wars]+t==%n1D@d6aezvoY5)Rof8Rto<L^K_Kw$8BpFS!G<p#&muLPq;X]b|l](>Tohc:Yd!e^i6h31ny3LT8;>9?!r@BMnO(J..o)x0lpThVX@E6eyt5F(.%WAG70wt5eCn2GzwP]qT!Y4D35q3c;1n(gad@nWDK[qP,+J1TmM@i8<j%Q8*Y?^jgrS608]M!;humRdnqHW)U]Q5[&j*i3>rZ3zPu,%bz=phaWZe?J,bJO;oAf<&brYERPiTR[duEjSGx]w5Vri%(644(k)50Vgl461[tpgV756zfv@!et<&!;zfr5C#TzBvK0W%PSGl$STkaFU,%ivD5YVhOtR4L|lR|3gK0_Ln7v3M&jmMwq5[H(+&<<iv&84sB<nM,F6n31#k.sI;Z$&HjM+qFGWK:7RPzGWTbTr]6w=eexiJA^r%Cn=F_5r1q1#:DN|nn4J|KmL)qxF)=+tRDN.G[q3Y[zhhxZKlpHNh4f2s4#rAt]FBvNsW$Z3E6&RAaH[T?)^4.^0YO+WEPgRe:1T&eWnza|E@MSn&#EyKL8RctB4o(p:sa|p1mvd,nf^NqHu(60wsY;2vc$LA2!,51J<&Uh:XsVJfp&s)CWs,+.E9|nS3_U:Cy5:.k18j3_0Rrzj4w[66Gbh)CP8%D6aqJqpVr^84Gp$*YB]z=q,W&I=]k4w]s<d!>R+O|.v,VRZc0^_m]#vIhJmBQz5?U1EJM;X|A[OCB&z,%;GT^3X.<gj[ldX5:8Yy0EZrwLCcrD3J+&lI?[gp*GO#ZUkv%Pv=9[GG%tF%b6)m#P$1Y+i2N$j*;Od%j]QNKx#2A=dy?mIK8d;;=M68XaMD26]vr?mtHM6E]Pk$gR<I:Bw6?2i;8x|Uu5Bb6W*p&?TxAzUfYuDFy)K!^V+r?8^P8+rcC@S;88:d@&!Jgkh4>6O:z+Q+,<_i#K)m=<o+qMIMwH5d1[xS8!O8REufX8@M$]=@.rio+O8es3_4k.ktAq<p$.*%>e=p=![QqC,L;KfQ:*6722Yl.[REL%XKfB[nf!HAzDKYvW5uw@JE%.uXyO:KZC,CmT|&lq9K6TrN$#K7CZ1mxb!qea_J:b0o(Z8>kebmc7X@$E|jd2.F@xSQeRZN+U1CLZ]%AtKI7O(i2UMtFJ|.@=P10Wli,7s^v]L>KXm=0I3eK5J+Rs+2F)f0LS7dMdbr<((C)*0k,]OFq+sc(R^GyeH^5_UyWn,FR&GUQIezkPgS_Nt#PxF7BtR=Xgoew2S4Xs1V6Y>#:_xXgY$vP+2Aizx=.*b"⟩
theorem paid11 : verify shared band3 33 price11 := by decide +kernel

noncomputable def price12 : Book := ⟨Tab.ofList 0 6 camusNats% 2183 "fHl1Df$uO%vH,VY,i+KvcZ]tISU:q!MfKX!?2I0cFj=?u&Itn8tdqnE9yT=sxtP!*(|nPs4s(8xfI7SF6]WPVjMO(@rLhgxd5qC|tjUDT4eg!xMnH4N%4:U3%7fTL^:][$pUp^JNk=o>*!)VLt:6(0?a15$=J8Gr52E>,2gxxO;v[R8kU|G8EC6jRAE,7[AG=q21%faQZa9e7HuHc3vEf00dc?^[e<(VZ[Ie3C1)V=W!1mGxx,6CW@[&c|[wa9T@[)k8tk3bYd*0tbeA4<|Wj,,1ER9MY+vbLLP=u8dI?&!hi@m:<aY=C@s@XQD<EKsK4wpUEYO=1D3CnV_I0iE2x;$9YFz&6_m.EZ_K+R6un2$)J^T0C[*SOCUh@xhs*SOCUQfrGVuABG|2n?3T.fiJvL51^4WdlYHiAu]]lFkD(d;lBZ?j5v1i2VEy62oJUak!gYWfl!kF*Edk=6Z*kIJk9>fmJ?l4qT@6=aGyJaL_WfsvC&v",
  Tab.ofList 0 2 camusNats% 3673 "H0y?sn(s1cq;lvE*,N=ric_IT4Owpg.<umFGhwO_UXXG3XvJ8.xvlWswXGAgW2gH@?K!uiE)YOtGC9PKDpflsr4LGaPcoAY>m1ivOIkD85#[o>ncQ]WKo@p3$@oAp9@mP:(]&S0U6gxqOLNaU53SnTu&T;6I8qfbWicPWnxR_]N)=?(cI$NUg[ogM[Y==JX#p@8o%&W3x^BD@R9.PEh+dc+NKNBmwI+Gx,[paJvuA)C$j(1oEf_R8053P30Gav?,wCC&Q_vVJkVOTh9Sy:JJL2w?olxt5HFkLAy1PFYpXUa^(7^v$Q&=DFc9Emev4F>ZsSAh:vL8a5rVq?&+K.:U%YL:CfQ@FG8DF.cp7ct=iUSVZ5P^h)Uq%BiwgkLM6@4Xhss[_7CCp?P7upM;,cux;8Hl!+;6;HL2^_?|rC6jkcwVc9tP^oHO5wm.J+MHZkJ2EUukK=^2#30OE#3mZ=$v>x[)a%IwKC>W+cjl@>UG6JKdR8=Ez@bwsplu@O@%NS]:8Ym@P;IFLq3B#CQKTYp%4*:c_V+O?vrB2#@.cC&OKHhP,z#Pd_89$QVixBG35s:b!@e(U_YtaZ3T^N]_niGdu.|y1RDRQA<G%=MS@I6]NPrbi%xpvRo4apdj&JKizkEF,?_T_rc.is%=WT;:l3jZ<!jE0Gy2XC,?_T_r_wE&KViopd00;CxqtT.4.RH3ql#QCezgh(Y%oGTH]0cU91Bc[C8eKUZI[o%p,9a^v9k4TTU2rhBw_c%.WAGP9>n@+Y_;)ithHGw+O.V(8R!dImvzN8TS7<D%,o;*]+BU*>;$:TDV)_|A8kz^hz:LRu=+o#WDB&f_$eH+b$A#ns]J5dtTM6Ut;0^]k>Ns=2H&B32XQZA6:ZW)b1p=]=6l+j_8pZrjw?Qr*SW(;fBx$]W2vab>VpyuBt6n&TDeWubVQS2bf<?5V!R_!l;[#ao83@dLe7|on|I)?wP:G#c*bm|8UBQ>oxC$W,U:c[:nh6W4&ug)oXJ2G+z4CZciBs|eP*SDYL^0K<#)8t6on|#4iPZWet4R,59D9IKZa(4(,O=@nwTiA>J(]vFBb]ui3M5gCDH#eh!7?aP(^<&M]ds*MKHe$8@69Y6|O%:wc.VgN,|uTHy1Z9$cK8Ig:21Y,=!yz3gHlVH9Y!QwQY7pfOcjtFvZ7,s7ZGrIm_G:oL]@zoc_?vItXy(wBQVff1%n?m*vHJcU|.dxXIVzW#c0p>uA43?lW23FuCi<Je(]Q@ogjVi;T)MH_Q;tWaJIWG:o9=x.,yNq!|<Z_KYG+kT!rhJKlBxU!VEr4n!Yo$aiBN,u%4KCnTwGIK?stlq$S4ezke@tDj*jd[lO(n$bAQnquNRHl2?i3Y[J:x1ac1^4_b<_u.vOPwP.@y<6y!"⟩
theorem paid12 : verify shared band3 36 price12 := by decide +kernel

end AggregateFinalWindow.Pass3
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 29000
set_option Elab.async false
noncomputable section
namespace AggregateFinalWindow.Pass4
open A156.C4 A156.RowsClosed.Calendar8.Grid
open AggregateRatesBook AggregateRing.Strong AggregateLate

noncomputable def price10 : Book := ⟨Tab.ofList 0 6 camusNats% 4952 "M==2Np@zKriVNbp_R+;=W;U2J$6@kWp,4Q)<$I92_o_zDgM6rQLQ|eidSHY2vB=REmV+gWo@)pIv6vA>MmFc>iN<E2xKgl@sIJISklXl.m[t&!]CWa$ik:9clz<Ee)=Fkk=X4[bBmBa*Ke4?Ns+;wJvV0,13EGtrL=9YncUjpN_*B(,kw0hnh|hP]$Q.TibfT#ASQB9v#Qyv?J6lITUL@9^4O2PU4^H4WAK5l#*SkP,o2Udx&PS7:[zu)Q+&M1=7<hvw:0P9<$;1feq2qyq&UW_p4R!JgIZU!Cl0[1|pQzJ%F*1gqqgssToL;!eSXqz,tzAtF&5>HH:0Dns?lNHl9l(!UnH$OW,&7jGI5r0We5D5C#YBEI)LES6>8^_c9UTpa#>B<A#EgcW(h%Hc(5E+@(5Kt*(XLES>u6Rp<@rPP0$tz&PlBn5.F$(3O5Q^$I)ZwW1qMDvJX?gS$C6du!r8t?$KAB%9n|Lt!kYU0!kYU0!kYU0!kYU0!kYU0!kYTA#Z:F_!aDk5RIk=kjf@o|Wpr4|vKCukXaZ!*S!(Myl;Q)^Ejcl]dRvK3U6>t8F>4MBWN8uvOBS@5Yv@mEQakW9OziV8x]d$@^?)Q7*Se+OX02w!FHf?a;YP6TL1&2?e_m&%5]Bex_58bh8L&p>x&V[^uu*<o;?ZttsG]3UdDX=wR3d@|23x*>vhy0=YIq6cKvw2FjGhmtFbw)+uBqci5mgmk68D%bd+K<Nx7sY;jBu8=oBSX9:UDycZAMZ6xkQ8VbmR*H1Rdn.O)6K@:*((PP%*]rG,6Y?*d^)o]x5^z24rlCbNQ^zHa8,f0:pp!<[0t9q*vpYD[7zX$c?y@3|rXhvN8n>y%p:h<M0TTe!&SnO#qbUvaT#W!vZ,ji<mGL<LCW[ZDD[yuP_nk.+uY8Y?*%[#81.1,jFX4u#eXFTV!l+Z,.;$E?:R]SkPuRW#byJ.Q.#ym3H6#:dJK2b2.5cPM:lhPLAl_6&R><G,*a#q6Kx#%>G+Q1EE37.hh&UKzHJ%)5!+X9cK5CI=6uZc*<:#C**9.5Ud!pG,6!ecWkC7hb5TO9_Pt*;9gnL7!kc)9z%#r*jv6OS%WKruKG!?kR7|41wM4cBzXt.u;Ku5=][dO+FnR!K55;#+4PE0qx$D5lT_#vg_cCCLD9jgK!!I&NFK0?CUZSkaiC_Y2%yBxwBkb?wzQ+54#&ExCO[2HobhEfAUV.)&G%H6LB!pS1WQgx:8hw.#BRmfE^%M>ppdB!>wgT;OdB[Q:6_*vPtmkAU:hjwD<8(!+Z16#[J<R0Wl:4,MtY@f0qtUTUlPAms$v3IP4c|Bl[b%BGQc,pExbVfR_D$].%(B&q*uEC>3vnEqlXL)U$RjTwOpMT+l,cbd=U:3qu8IeSnW,S,2CYInbvN;m02jn_zaK_FaehBj(&Fa.CEXR3FA=S11h.Kja_pyUN$If&((v1=UJ4bU,9@eSz6x<84cPz@Ip?lUC+12K&+sN9MQ8|2Lh6NfK|1]+megg+megg+megg+mehbjJcxrC0b@>C0b@>C0b@>C0bAkS#2?CT2E%U<LqA3r+N$>)nmGaxyg9Vn3Vk88JnBDxExY8rM,1HkB;)m[*_#]>sbs>X]]UEQ0;#%3ped8c,SGbH)Gl;a^^TtvE_7;",
  Tab.ofList 0 5 camusNats% 18011 "WUtg01.W)SrT+G5*;95fQhJQ?FD165,[Wh[w61FPv>qfWl+yK;PoEH*wtR4q9UF85Hf$M=.)f[|vmDvb*8]_ssFB%vI6|KCb(DtQUA(6b4:D!ObjU*6q1Kl3mDJofnBAvcsy[:zvB7=:)^(*+eyB$m&MB%QV+?[;LGe[iRVoV8l87cO^YXU!dC9g]Sql%7fNuMzYR,BWCmnYGd@sCp^c#NA<6.IC1JfQ?VC+IR2aO;N&KRUsPscc%ndL4^njmUWMHwRGFp^j.nU&V@u=3SW>L;Qcn^:j&tSc(<3Y^@t?y<NDS0cyi6^LsF%eQDZL=RJbueKgsoYcV%4GUsGwkWFknk)7BdA_rO]:9oNx=2o,lGWsDQ=p:8siYiB80HSHvUbuW#8,&F^T2<aE**.89l,6c@xG3<Hy1vSXG9!Qt.|y#*WG3>kh@Jg$nFAAM2D%C(i50Fp($GHNfoZHy+]5G^*KEsIJM7*tKLYht&_ja9%wjMqFq|GWzC|VTm>3^.2l+YN.Zg|w1|Z)l_Rjx7AdS&y<HuNMlIyQuH)z2n9AtkK>vHZBNY1oVOp<qsFCSl^RDr+:>x!o>?:DRy1kLm<vSIAi#TE?8((r(JA_DClJUO,]HPwG<AHCWmdQisu+%Cft@?z=oAKJr*1e&]H:[PCGZlZCeAU[bhNeiQ]KgUxU<OT]*2^eEZvUn&0UwND5UY=kx<_e1EkHkV*.WmSV$FzskMz3x7X:WTra+kEt9=l;qGo9Vkwkmw(xJDd^WnD6j[43.MIA$?M@IPBE#YcyBEZ9F<x!4&!Ak7s3_cqruhK:3RFiI|Pj+gKoXeMjs3a0hg]89Q6jjMAMaqJ,xfX_X9RT_3%[>[ww.&H+3IF1lMHEtGB);Ov()Zy:##]_Z,)ENo@&q,J$9oduioR[y#^^5UncQiDDHxhm[Tn#j03Bp[Z2gTID,F#2a&OqKf|88AO?3q13+[)>=e1>=dYU#o3UfKs&isqGNd_2OW<mv7XBwqiS<%K<#gIBPw?e>Ka2p|]7wy^=R?3qwlIrDtBx4XZj$!e:eo:tFNUMNc:vJbFEuwV5Sem@&i(1&^^^UpW@&lCHJ*16pP^$TZ=:d[x*aEzlN_fzPiwTjHE1gyg8r1Xq&68)T[4Ce,#X|h^Yec?T6=)?<%l*.m]QGbS)40MD6![>y#d$70,kO<8cT&+tI|CsNOS^$o+lr#Du[ic(rz8:%S^(Cn5qJ7Va2=5NX&8#K4=)T%xWZd<3f_yzRz$INjmrZa&k$<P+zHut%hbi<awKlqPw[A>Pe4,tHa_*tY$|.gfaN[b7%iGJH5[Sn$D@OBt[(Mz!X)>4Ea*q2AkoKiSA8UJ7+V@]EwmR,W#(S<fv,xJ8j_:<!<K>]Pi<M@Q+[uoi.mCdLh=]VF**$_$w#zv*PJ|QU,N1rt2>bwdaZR)q:rKKW55;DY=dok$jVIlI7ctEI2J$L36k+^rfPAGTV$0:cHzP<08NDkBwybMD+nly,MaEM#g+feOjTeE_1LB2fFODz#E$aXqp8$Xr5r^>q=<bcD+cu7HDmg+MMQ]$[J8:gHb$B+DIz_t^r[EXx|VA6Hl|X^%X?0t&?@P,lId<wvbFp(Fh26f>?#GGN_Yu4j5tAI5j>Hbd9.crI_p8(wKCr|cI$XiuOv7iphRk.,fW6lZ_g$rOfLb?I9.g8(H]OMj29m4kQ%Y<vbxAPXN)>YgjKns%>9XfN(]#jCf4f<B3qIrnyOm@&x<|Vo&ElI6Ay]e<j|nVG<$L]Bv98z&]iyO<Ej24I<Kh[J4+$rAAb*6ujih00VL4;.fOL74V>W@PdhurSPLwT_r2^ZqkfRl:hOHKgUWt|(O=Q_Su^N%Kc*eD_%Q.T:Ud;jI<YNw,hGSglZFUL<]oJt+q4VsDC^z,u]|hcW1U3Hk;#$X2q+PH=ePyKi7g673@kl,m5FH7GGguEZPYY.#yMFNVB$rM32_|nJ9=*QT#qjcTFzq0H+W+72b#x,19^Rsj#CUd>3FUWvtAPBJ!V9;f&;9OAdbw!ByVHkbP_0$?rw)n0>d;:*_=|uSTSuaC5IP|<vgaTjM_55?Dl;sedAlY<et7)X=#)H(62PO[hk8Bs:R+m(gwUAKW@z!ol6;WMT<CPLf*_W8t)]10aR59(60lF(u!.vsXle31R53C8f%<qW&1CeJmO6P*S[]D(FS^&?UN|*Xz|gzLWt9l6Wq*ynHKrgBj=URPn28Gj|n@J!_8>SS>!1]CKz)CKf,MAN]>7%(#H*j1P&gq8+DkVW&36fmzEoH>%|g,#7;7F9VR+Nw;R]]SD%tao8h2<v_@aK$X[3^=U#ToG!%%;p9Xto]eSp4Ont%ZplurJ:|2MFp$.+NPf^pkR3@a9IR7qw@C[48)&?Na(^dh!Dxu%l#Dk2%,S>h^#NQhfeFYdW6i2QP6WwDSBAm.%MROQA!Q#5G0X<OUfKL)#FwB%1uGsVr+8Ki<kYg)P*i+_C8LDksrS.sx).3RiAi[@N?:Rz<EbvbN&6Sj>AB]TZiqnYXx[lC9xe83dufWK$_|e@z)GvVd]npg8Q9y=&deO!m.U0WDNGx(E8X1LZ^_rM2GI1XWHL|5n[_awSnjBAr$<c!aIH<H5IZ71Qb7ep.%U:r03wMY=Ug36d.uM$l5Q4=qcznYK;=)Vl[8;W$Qt$ibxyHmn[glb@r=PmQ+x]nAht)=#70skFF%f^autE$&^6RjoPy@$<fCD3,#9f]lZ3#,N#fb,$>PLz,N|XzL5?:_*e;Yr#D&[gvSVK(U6*;Y=Hgr&7uXCNz,^G5T2EH8y?iQi!_zM@hFuZ=75fCe*ZbQQ9lbNtIs?lcSceKqHhIJ:IkMH4o^[*KD+L17PGFQa%L|$Y*xz1.wf=!;p?nMTW$oL=M!E$JX!ljDFKa!Qw>6jx<o;dN4,|qYghmbgS.W%PC=^WCjM=<$n]p^+fddF!b]U#^|$6]wH2N#iMfIKRjPd^9SHpinP0_?|cpWj_i@G9n)ud[Gs!.()(pU(1!kiVUPc|^%6L@>Nq&E$g+K]qbrv>fr#D#pako2aQk:I?aEnWL7%]dm88Zhz,;&9t25cKRW]:f&9@QpSlWg[&wf&^V*iS^^<$J18j$ABXRcabzCfB#iP^@IP[YaiZZp;HR7B&]0qfTyIR=]R!|C(uOZZ5j^iRIuH3@sjtH0oms0!nGzA1o0La0LzFs<GS:1^(QQkUKGC[6uOJ3)u:edePE+CPA>Fl8v7>8Be[TwarW_ZQaBgHng,T2:mT=?73xlH>=F)M7hssX,IPrk;InU_k>&;3%cLOu;tuo|<f3D$BtD=5@SAfXQO)Y:xStNup,U7qz<47$ZkY)q7Os:0GKoQ[SPXRK,H_qnaiTNvSKXp@4%ayaXC>Vm]cZEKzHbz&#kaPBV*MyL],LJX2v3x:?fW&stf8eBm24xHH&A&KPsAHhTG>#n6b:Pay[wF!z@b$EhkPLuO3]Uhk03?bx#BbWch?>J7IYmHIJhX1g7Ql67eb.6;PcOP6[fHa:+WzSm65P@Sj!KxMKq.vIa7W5I(4fA_>&nt$h$(!@^vt=PB|^feR%*8VeFscJX.db;_60OK_9.!R%gZG+65Cwn<zUgIN(m;q(uBO9%][?,mC=O:q.pS]QlqC4Pe8:tVhS2747LdWQdI,D7%#Qs$29WBASzLiK_Yk$BRF;MbDS||!,mRd(ufI#XlK+2[U(>6g$ht$PPhYkg>jphgSGr+2E:$)<MOlQk0kO6h>Ffb8mhx^$,L_BbNkKFA#dd5#Ve,E@LM0^f%LNlhFrUVuJh:ebKWX+!gM@%b>S>dULVNGQLh7is_L>],459_N3fr[oYY0kx!9bpJ2tq0H>Qs&T4B)B@,XYvwa1HoRDU[a:f!QY+K7jid1(Xvq:;|E8XiQqB6lZH^%6Du>tKDk$Zl;e(O+A)i(0(eJ]3DJI%fRTe#KvLeAB0B!?69R^w?t%3.CF?vvmMD][JFCS&1&FjM*cCfU>_rmk?_tb67def#&iD$my5IejYm$*uiN2UGS38Z+T@|+&K2GC_x9KAXe+ZSYGb5KYqrtC7?]2k]=6S8if)l]pU*L]pV+bJC5Am;<ibB3.OjHiYKVBPenjADEJYV_uhWaOiGz^XGNYD>hYl?kW@&)Kv6b2V@c5Ylfu2(9tlr<Y!fMJJT&QZADB$s,l[uhYK)=Ur6bOANvxUie<H0A6!#(Nnc(&:3rml2tLp4i##ydbol66Aogmt:t+y]VE^lrXE.,nuL[lyqqcu!KGrOiNkfe=<7_]7urVNWZC9A!0KFKo%.#qxZxl2ni+QHP8(J[@m[YcA8!0w3n4o9e@s3h%43Hsev%u2lkuqR*b4<]cpRAO4lQ0|Ub,l[uhYX_dM<(Ds6j(p,klRUaQbA*C5#%[G266B2c(b]PT^>E3KYIPVJi[@eCl%AtAor44+ByXq(Q7l0HS&.u0jH[**8if*5Y]ERF6j<H:#4.V,>e!f?e_F?kN@+l&j!$IDn]]3yw1|KbDs)WMH54Pumxc#U>8Co#M^]$2qFKxXM^[WoFzgx?Hfj|:p9gUlt|s@3^AM_9_v!sY[7o,?Or|x6Ln(I;w6v)MC[?Eb1.4@EfPi|x>E|JhMpz1__aEOwx@S4*9+VVYBfE>uCEw0<H7A2n>ZNdQ3Tn(OFS?J<#QBSSRNR=tS:$$yiaF+5@RoP<6,9a##v(Thd>^Xhn4Lm^&iWyK07M#SZ,asRir&1577_b:n_v@sIBBba6%nX(DH@ma=zB9ZqLGuAuq<S(VWD[|i.epv6!5|@Nc3LVoM:Lo?K!ru)J76*h7c,F^&cnz(bHj(?R7zMjyX;SvRgfa:I<f)F]Y!qMKvDQFx?#v8.EZR!I[i@WA;XT(]e&j<*ME>UmJd^gd2(,C|TW*+;O+.cXWr@l)MO<mI#TUI%9wJb[Ntl=$+6@RlC>phnqiL:bwl&LPYU,3d(+6_a(I?m5*N#KSzd#ZTt1x0.RE+wU*W<3|w9)ZCC7wVV$g[0c5l_vvpZjig:+)jn>Z9=B(u0WKoB8JV2o^^D&%,x(T=giWW%Pjn$sbF3R3Z:4zFXN+2sBDz5&s[.]m1W<!gWkO82Bv_3aflIbW_DlU;huCn=0LHZVyV>h^ot^e$7dSRR)sQKAih4K,6gez9JrV3hNSer3pPqjqi1kDjpA=F+]g3k;prCOylM1=(%FDLU<4C@HBr$n!_u#$:nlp@*bv)Qbr3,eLB)j+Y(<pA5u7Bt0M+>tV<es5rKT:)D$!WS+Y9_%2D5V1_oP59]wY&t%NgCcHbV:jDGC!3m=Pi?QI@Z,VaqOwQD#Jau.AyHmD4)(2aW[b@d,QMVQ_i&ECLGI+dMGo[BNwjxed&M97c&BMJJdA&To[$y,;Xv.Pc^;a4+JV$Jh6+Ek(p:zeJpvIN_dwRTJRs4n..14NhFf0E^&Sqy.mhf_!y:4GVOxocgOT0?Wdp|Y*QE0)68<gHpZAZ(s<+upG9V6Ib3v6:l1Aed)J8n+O?^vv(d]miDS#iz$jqzb1QIzC,iZhN.,lke=xoA|a+ZER:9z=X<.vU&bwgaS@BoJ)k%2:YIPK;?%,a>UbiyCMxx%$1M<m&PigFj,b:C?^u[nWoQ&G5|^:Njq,531@nYW<_SA[FxVYhZB(Mf9h=.cyLw14H&oW=#]>n<[[d^FwVp;B=xe^X!==?j&LJZe2$L#h9+Bm1t)D4mqZKN9Y0dvyLMRyP*rja;l4xn]UR&aoSY[$f?zR|k_!4*#78j.;qEr!z<b,Zx:hqEZ8s[=zPKA=i)rFj5ua@b+Eim1@([<_[4SFh35AEYV(kY.@xFjk29fE|jG>?L?<;hD?A_C%6dsMs721Z]pc7m&])yUM2w$qAlNcJuSM(J<h]y%<zw)2oPJgm]Nr+iN*|6Vvz20,gaV9rp3!Dp+*O0HyUe:B@5V:t9=HdQp)hA=(P2n#:!ixhWk9GwlG(GI@!]NjKRU^dP*TsY*E@[vp;;nC6,lWpQFg:1!A?CZQN!9>65k6KokMFI%Tm7w$22RdYOf9N6|EW$Gj=Lv9k+kn@|tfNyKnT^d|!.e$nS[i5*Nxe).wRA=8o.D$!c%C0TQc(ux2lo3p%pQmTzeJg@*#QB>DDNF$k:+0Nn.4MP1F8oe%9k?F(=mp,^*B[;JQ,$vIYPeL8#7oBk4l,+IQc[,y8&6<B]Ay@6Ts#t]?Da4GP=<9lWm:u!i)hALD^3G1=klAn<5^So2RsGDbutY_#D<A;aW;EYL=$eZ9)?rB.XNN3>&Y%;i0jN1P?VQ=n$6(z*me%tG%=1K@9bvmkh_!RR%y8@f1Aqxf8)ACPFe3ujtZlCOi.8zI^L4xN%807B_ym4qcREAKRYYAc#,skw^NH_)ewuRxD.n:&HFvO@ByFd;Xwv^Qsk0]ti6)qIt?&pJaNWfF#+kRdt8:aa07vK?^qR:?v1voR2;MeZ8<H!d]P#vMXW4_7&#&ZhxY2gf:[0dF?2tIqCvQWhE[rD[sXVkmy*Fv6tNhP>9$F|x_qh=Bl@VIhX^n7VVgpIJTM64GMJjn<$Rt>dwfApqw?<gr%U8tBSTkan6<]Qg:dX9mvf1!oT=MKOMbwFExmfp&gou9^$S9]e9P4;y.n_MF994UMdKi*!Bn4?mWKV*%WO_8D.rup*v]l>fY1kZ.J6Dq$UM$KXscVQJ8?r#uxXIQ@SmxdFq,k3aoml||x=@2q&0vSS8&#;yc2bxwm]#RiRWn$@@^.zbxBI:&tPNkSWDHYGUURJtRnq#mOn<cn6PoFjHeJlQKhQmS^)Fl|4s3G=ZOZPNkJvo5po$]_ujpa1,I2@IfJ;E2g80#tUr><QRoHH=#GI,)(G4G!3$f|g_Q$2S0)d8EO:ve%Jp0Fu3NXMRiV|[!a<^#zV=KAU*XmH!cUGW|+>?Xnj@7qNn#)^t5MlKpS3Tjb.yMXMlj^m$K#Sr4X>EroJI[TbpIp&,Ca1CW[m4MyqS.cCWf8(&:VNp3Y.zQMB&<Aa3|jF0;G0dn@H]46ZbQJl*:(&BC@J(k28:.?@m.e_K(!M9<Fi8=0|Rl=^h1;e(mdmFSuFEE]FzQV5uA?Vdx68=b;GVnxm;mO9?#GVqNH%sCliC6#;*^j4(LKk.:5B5nCyzXMFTI918ZkGRBZNokwhS|o7g+iog&5z3BM3MofIlv%jHeggN*N<<4LUSEW9[(4!%#==w=g#m3WoCZ$.OO]w8>v+,XMAv@F?__pYT,P|efLDNpE?wS%#29VSI8oB3Ar*h,w>#LhvDX9%%)iUlgOhSxyFaEJNXkQ:nZ)*&f(.UVqH4c1:aCs$C+:#$I932;&Q[_k<n+6&W:lvT<u83jt*X(O$aT8Z=,..(|L:a$MFl1BxUB8n8=+74=yBCOk(Cz[TKBFgdCiGis)1b:Hm+9@T_FXt]nIEJk7pQ&P;UD7D4y&Ybc[:6R*4]UL>QQ>dhMjd5Qlg(_u%a=CGiU4UNW.UJo:.qaCaHw+OY4.r3I[Y%)C#o!^a!$%ITR1l_KnpX$*iFZ.JgOJykrDgdU3j$bKh%z4RiiGnWU[Wkhy^YK>Ed.Ebs5=M8qCg:@C%5Vb*m9Yy.r]KhEJKLp+qt%4gOzU&T54A>0*G10uWjc^OU:Zn73q:jB^tcbwtlNx7j!mmW%Oxjru.Jwc*xs&([IAT4%#6LIQ#0hhMHpgmk?mp@PUSI<N9Pmrtcgu*U]MqS4>tHfg&(lfDu<lVfzA&he!Qq<8=j(zH?Rw|G6pR;@Q<#QgITKra)Tn.1r<.fQ&K@W;x?G77ghCAX&TOS*]x&A$*!YLBGBl)_gfIn%1*ebv04spV0D]WVR0s[Kr*q=]Em]xJuq,UNu+HDjtpb[K7in*$yYWOzA8;We)J,B4Oi+Q@CS*#KsEcF9cq?0wNWIUKqdA[L)QgpdkZ.|_eOsa:8LMVV;Wv8bkOK9+0)grI:?bN0SxbzL*ME9:h[A2n%ftyi^*5|40@f?L@QF+GMLFGn5X_dPmH7XI(0KRYRp>(f1$7hPN@Ubd;aK.IU*s3EsO)fa[CO.iYP]ZoQ@h9Z+BKrMa3iYa]_kaoR6RJVLn89=U8ayjoSHNFmQxqcKFczdk>>PHhC*PTmr94!%.lyc4Fa23R43+TeC3,4M8;+[p?%kf&At>jytd@[*MIq_CMoy3x#<sFj746nHuCesHnO2m1coq&VM7&wJET,Y.&0fYc3<MD!Br89WkIT?Jbq:q0jhts&y9oUFy>5pR_i(?XFW,.wLcV;[_g3hCaTaIU7pj9j?x.5C?xm?X5d_DIU6|5cmiR(mknr@&sWP[jyN$bt5c$=neKNfE;k1XvNKNd,3ntUE*xpn|+1j:DI:jSk;e],AID:yOVe>yvz%5mGLOM1%E9lweBW_wag)0Jx!eMBUy^cx7?v5OvQnlmKEiZrsBPAx.SwmFnGVgZV+_a5z@FMH$Una*m6)3tN0Ob>oyeNc:cRFUZmUWUpZQmVBHIhA1,kP??y7vr)Yc3N;ieYx,<6wSTx];rgVks%9KXHx*c8d>92xhHoBI?k%w(|)03d|dv1ux@UyO3,wmg6DUbiKm6WhtxFvmA4bXch|YqxWjYtu>ZPYBD?rOr]gt<^Rv2Y7J+Y6*;$?srTY[ol<%rL93;&z#7XWOwiPBM^2G#k6wTa_upx61L^l6?xOLV9vf;|PIq*!,SV*v?bKqt<S9JQl:aqF@Fnb0h&,thwO=TgabKJ9WiMXgEI)!a4%tnR3O:):Y_>b<O>u1?6i;hGKa9?7P0X8|g!mT[@#Ahi$U2z%uFt.aou<a*lL79E@+0GFQ>FdR!6oBt@oSa@g#3e]wkK4i3f^7t^IxH]5!xx@%"⟩
theorem paid10 : verify shared band4 30 price10 := by decide +kernel

noncomputable def price11 : Book := ⟨Tab.ofList 0 6 camusNats% 4952 "M=)#*rsR>ziVMcSEi^KQM%XYr*o9mURd!m_:Hmc+a+084.eY+*jUf:aw2)I5N&%8^ff,rlX@Vm.Z[_#B:h(tCqJRh;S6MSWKT>p?tUAX#MZ9:op6&>$K<!ivq8TR4t^KuIQ3nS7hC_Q4>arT|WXz+2dDQbsfBD=+.*xl[.9Z:PKaKb7cJ7V:s|;!zvTN[wv^oc=*jW*SZ&y8#(#$1mSmay)?P|,]s]pI0v8i$m9cKhY*ICb!I9Anq#.<^^]$Dr7$sZmz,0urXam@RY5;To[g6P&!k5tm2$I8Z_l0ZRkNG^r2iNp@]y%MC)%U4xDKF]Xo2*KDsNj[n@WFpS@L%[H2Xbx+SNLG>5,&7jGI5r0We5D5C#YBEI)LEQb>oQ%mNLGF*ogf@3$WaU=$abn;0|Bdb.Eg5[XR6^H7&2Z#j#ArW:8^<C%=g6I2N.fbZ8fL7XOsLckL&)4,+Ph]%7YX9,Mt81!IFEz9cF!.!N>L.!kYU0!kYU0!kYU0!kYU0!kYU0!q7i>eg3p=N[[J+VLWCwTq&CoYUk;kbTmjmpQSZ&bbj^|p=o7|SpVQbPrFO+#j,qv)]J<H?#s@<@#zD|>pDs19SgFDowxRe+h2#iDg:ubPdjcQ&37p%(4#+KIr!5K.*I.qxlEwci[DGEZK).5lUj@ctET!a1e@hGM3E,HQDHjwod*Waj:,?=5fLDnj:*%E5t)5Xci03s0fYyhGi&7iRdoZC$*!&oTou,vM,M3I(Okd=Pe%|IPe!CzYk=gP;l80SO(f;+Rc;[LF1Q#xl,OQsPhGs>w0:F4ieo&|85NvZxR2)8GCDSY_a8hBq,Cp?2SM>euv_WL<(gGnDQ&AN+M1:W]:,6^FI*L,uPX@=3EYNI>T1BobK0Rm>FOl24ddxRuPX(!NBRkNM2Y#KXJZt7Nfzd_3=p)CAt%:d_NgGIEbqbph*>|b;gyTx0boDN(R**!5#<B<X%nCvI^>;Q5e?QXF.j)8Jqi2w,llqtu9MHc(!t*c%xwZh)Wa9n%P=68T3<.U:5Gb0o7@vx2Xs@NKCzUPW$&2sZ=_H.Y2X4pAsCOgpy?Kc)b2N4GopxFNJtm@;%U^j9z*!2%s:c.OC6*KO?B2kBy>oRn+vgT>*Ymq@tnNvtaT*Yah%A[@tnNvtWrfxmQ=O_m#9[!!Do!!d0E:kGzM<G<?[jECU9^Waj2c6JX3Wa;P;vW+[KtcjPfYswu31MjPc(z4.JrlCr1d!^Xbhq7GJ=$F*|wXKo|SU1L**0<XL*ZT(1;5<e1T#YuQ382Xww=az_idLBC[L]PIvEgg2f+TTnaGs$pOdP4czem=A:DA?|IX,i(^Kglo+wtQTEknf]M=A|vbm.@6Yx%!sQXj?5Dz:?Z?vfGi9YqQM8Y>XUIHLAJ!>jQ%IDSk0_pRctlDasn(yVst+[Vst+[Vst+[q>b(5DL!Q5!#foLSM&qcg*zqEnU&.:7D1e[?8]YUZd(<:_?f,2YQ?rw=J.^LoHS1U^cwN&Lzlo_V&x6XDaWvn[jT[,)v,B#)v,B#)v,B#)v,B#*!uLb^GPd4^GPd4^GPd4^GPd4^GNm>b0p5iK.>FWA9Nz%$7gj&T:Y:ZmQz]EU5FCtro;P_mEx9DalbMeHa4xLnab#?wW$Cm?VZJHZ!Un4w:v[%g|4n|h9ZBc",
  Tab.ofList 0 5 camusNats% 17741 "Jd2P^3b+NNwb69I*W%<k79#4u#y?e(AL_k;J&<g|sSyf[oje2kAu2q[xwXDcnk;zV92O:ztbRp[3L27erdzGz+W@|XcuUi^^m*H?vw8Z*HVfR7t&VJpK1UPIvbU#YRbm,tfT4B%uu1RckD@N%R$UWTmJ]863#BW14e6Hk8oY6$OEzkX;y]2B:l[tFc$RUmKe>6|DY1Vf^Wc?^GQ0BRt4[EOq28sp(<Wf^ox[REEwh(Mo8*OTel:D>FbaJwxbdpl%n+[+pgC5OcQJv]QGFW)sN&yQv[k4%DHg!$4pR&7KZr$b)Eg0Gb&^V$dWY$kx;KOBu8TqRy,CAdnb^BOx8chcu@^!xMyUU0icAavoLlx;wcTa|im|wTLKyWZwqcqsl2:bTu?HBH<gjgTO*$A^uiR+.9P;aExZkG|fujW$#3$%Ou:mU,Wh(M2u>J=Ln4p_;xen(UWK2d4CaL0Z2ZR40*JNq[Wp5x8vLWS+#L=TM>]E6SU[oQFJ#IpcE=agBq2fz&N$v*|xd6Q_D3^RVMKV7Etv9iU1Bto#=(EJ<o?4EUsw_1wjA(Q%UZOJ<bNb>a*pKQLIK6llG(7OmR,W9j6fVE,HSeC3_m_XLX_3zzRPUw[9L^f6*dD?mol=k(NHK&S%_O=.u3QTOFG00._xmKB&&fQ&H&l>C]+:3=nY[GhB.I|%h]Ty4S>_luiJj5Jv|j=_V<,XBuf0ywfHZHBN>6wo3UcEJ#0+gaoTpBB09|#H!xmc8W(J7mCB0Il*tYPA$9Rw&rrr>Vm1zw;g&rUAU7sM@Jp.)xla]hjdt<rl,y&+pO+s*doMXRWiBqccrp&1qlKKIV%rpjd#kY[=w6$|(Kdrk;t0w&?*ia&L2k]7AWi4>SCsdCP*7b=K6!>4!uA9DmNRx6^JU3w+q#qjRO1+fzx(AtCvg<X<voK0YFdWtXq+M2>Bev3e>r%7y<Kt0a>&LHNGTjSVqO|FS.VOd;_U$E9ARZc)ClsxwS<%K?#k>5&w<f+BsM>qnubl6?%b2si0GzoGrV%)BP?i;lLa.QowoTeR7+[Ygb^C%nk+#Z8STZ<?s$mN3[+uVn$Lo?Ccs7dFc:vD?[lAx^c0jA#P=Fg+%M3pwxEx76.dUPibk:txewfSK6KyvVc2r(_Cu=_$#5+_BC2cX(b%c9a&hUMs:x8r7)6LsIIOoQ%e11:l5+os1,Old$X>g*Wf4J,.31.%UKD4)<r5JXa1@?kIH:,[utsIYQPz@4YKm,sKVrfCalONg[]@PK+ZRMi*il80Map+2p48MFynS^Ry$g)(R%KB&$^*j,GRZdP#tm&Titl_joKls<J:jXT*^!f]r_09ulC>>Q[c[!kZcZY@OcKn,2ZtQYhIWE:PWt|y%M=:w@YiDCik8?6;(lSU^lP?Al8C)hp1Rv;:HtRu#M_r99A2#F!Xk8Cmen4=VQeQO&=wm1hMTF&onS<J:NN_j4cLMN!5W!se]8Z1u.g1Nokkj5ipwn;:)3,kxkkBaQ5|bzj00D6m^RoJ,K(QBmCS6a4Pi@rFQ(8!oKY*jru0L*1nm#6NOs7n80q0<U5tIinWclPOW@&t|CIq0cQFlplFY5LnIz2Ts5yi9MO+r(24Qifw4A[pUt>NF56d7<Ysl:(vsvS[LnHMkPCKRs.CFdm)@RwQQP&4W!uW]j[QBdy>A[<fw<+YldjH]l5UaRqP)m:Vjn$JCC:C+xDcJxUZ_Et6^UJ4|XJ9#3n]@L571pVg5Wqg9y%Uev]ZDCeH0enRiC_uDd*h0|:r6[h5_X9z8;g>Q5mLpMQ!AazcoY1dk9a9KsV)pNSe]hy<BL|zMmqu;IKG0vZIEd+)VqU.@9>@%EQk|=<lbeNwA>L<1v#HU@TS^qOLk=Wg6Wp0N6GX4.x6d+nDB!O+3HCX,1[M3mtf!AXcN=3nQ4HyY%^YHuq<6|X!jCf=*Pa^wE#y@bIg4t*t&j7Rn[7Nc4B*n_t_^X7lLeMwoXZ(Ka#nD2cWP|LdG:0<B?(Rw&%|G_ZPy(7a[<pz#vKSQXNxG|.6Izd=Ar915h;[xq9j9J:H+(eh;N!g;MD?;HHc.f>#sO7r!^<#^]vusIs;FvmlH7TJwysCjmMm6bN.J,X+3RxNKq4kRt,nZcek7ul6J!Tn+JqY^wzvkL2F|g<=@zN43ga^W%axJjejJ#DC^rkpQuyO*EkzCJOsLS4u(1OVK@2yoMKF7E#HFi(fmHWca5&ui&TOOgFno)PER0U#GmEIEzLwJi5Ia&E@_Tl<YO+<8f).!6NMwDms<^3,P+f8S>sV^>k&.D=Y(,3!kif_kZUEu6x&^wl9EgJ&T$@Q:#)&HhC!|&](bq7I;XINFv$^PA;$>i9=x#P*w?B>Jd<c_o^ljp^sn?&ibN^JpM|[KqpU|Up[zcM9,_#k*VNU_(vL3!NV[1J@;*0g7;[9(r|K:6TLS*IBK]g>r?JDe8%!Hf;J4P_K5lx|_:sb?A1,SJ(&&HhU7wq(4mgYA%OZX|rpb26fL*Xr;c4=@=$It4&6Uwq33n19E2IT]PM8l==hzzhP^RAt#$9.U,G<rCHPht#f;:vfH$qQV7$Y[sFmFqS@<(&nWY5=mGLl;C85M(G!qA|HX>d+U$<gneI2T,IGZb1ObAI$Ib@iLzTu9PN65Y#^JCIq$#]gUvw&pnlQqYaqXrDp=HxTQ[w.tRy):[^ZR(nDz)zE=|pfTt+h_,+R4Z9i^kMiha<_ezcd$J8dE|!(;kU8W@xjw[khtNg^l>_l9OuH]|oQBuM^,hb+^.<?Q[@YA]KEJx9b[3[V$%QT0bl2ecRn+YLrg#]@U7Vuiu>4TfI:ZKIS62wUoiaHh%A<,<P_T??dXtl9c0vpBHn3g)6;u|GEAyDG[Wa^):VcSlUp:RF((GAsOG_0[,DRs#lfIMmBq3v;)y%E;%Nmz!dpCm=8=vPP^qK?N7=@yqBM|%JN:DIqO+Q38G|CtH<Ir4rQrnVPXg]%>:U.s7DEJKhE%^li8t*fv,*A[@B^vnzCOwv!!TIEg?l<RZq%rs!,vpD*s$)5&okYgoOu*cEO@BZg.rk^ag3sQmb$vbA5?_163>evUI(.h>R+hc%nFOLU@iYZdcUkt&$*nX3Q4Ph&@EDbU(CTpNW:wEVtE@3LLO6GsJ6[|hfwck^:S@lM>2g[SNN_k@FrqmDCB&|aC_a]SaGhveV:)s7ruHn.bX_%kpT$oQW|tX0fJ:]NhMuVW45,K<wM(>uEygJa3se=zuAA8GJpv;zwl%|z@r^qr^xMRenFEC$t@7Uy*US&7Q4Fxv&lwoNKZgR!TcyJ=Cf1);!^ej21DFcVT^?uowdJk+EfHQW=$.]^ai7>YFil]..N<i*R!J=q?AnI<cBT)kN)XhPd%tC4(np%ltv07.jWD00i;kB1T.E6tR:SbxiuM]S2iZ+kX7yRB)jg[sSo$&M,Ga9Blh30Y<q#syK|F&*WGCgK]l0(Jmz=F%nTpBJ(VTHNEGWE_2BA:wRcOA$LpUy39;YDyo#WS9bjm&_5M.BwoU($:vD!z1l_m,f2J0pC$<E1bT9:Gccea=DYv2I#*u1(gKghVM)x25:EL2]7o?;deCc(Y<^Z^IPqo9vLo447wjv^aiR]R55tNI.Brh5(<_s?tonPWJlQDu7WV.u+m.)D%R;5nZ$h3mU+5+DkLDJ1_[co&iaWGGf]kOMkKGHi#7>T<,=+^Bj@jM[CYq+kwM8,HV1Xv!2,@AvL2BYP>hit_*6lE=oHK8GRdo*A2N%TzeO?R4Mpu,&U%k2:8VIT^D=5Zn6uFVMfY&TF|B8.SE&Pf?!m$@QfECn%R+Hf:6a&]A,^.n9CM6eO)7D[]:BP#H@EbMeOV#tIH6%ME6NA7Gmh#Q$ncn&YAo<4xeX^KG|Kkw5sE4+3[4!uxcQ5i1P|Msvyul2q[X)&g|jIUl^U#AC,2CTrmtw@2laXJ*atUV_$XDa&gX73VHr#$![8jL|k@r(!mYQ>$HOY[%Sm;<[UNXG@.,_ryHc?JN28UZtOgef@Hjo<]G>Y1_RyRtD@!H%CPP4KpbuO2jTr9ug8z7wJpq^=|kv)?RG)1Yy2I;c2Z)y6AYp2Gz*W9f|k!+KG*iZdgv%3OJnYEZQSdN.p:66x=T];H0@a0:D:mo,zZc]&eQ^aWRPi&V01zBz4(ZYZnx=k4=jzrb]%VQ>!1xOjc>$]9loUHv+14F_+Sh+fEy.Dp^]o$s;L:dDF+:(QRDp=E+@xF(QPnFXWP:.^.f4fw|!q*wrP],HZTCCL+2%f=Cp7qV:o7Ux,zk5T^&=w97yt.Hv|P=QP)X0ZW9m]vCpGCMm%J6b#AX*xCiDNlc&5heF%xBI,;n%WVC[8^c!l*kw_$jLi^>r(!knX$2qRxO(1s799j$8:eQ8B72XhRw5+6)lrjfa@1)9u(LN^N|axrl=*v!.AMtE!k2I^1R3vp4s^|?7n2%ccWh0(Q>*VIjKLzV@7$rM:<;O#F%![z4|$e5l[D$m#0ypg$5^Of3r:@B?x;mf=d:ceG1J9]i?WZO>Z?,EP<tKHPRlZZ:;g#HxU@&j4lhZax;zOW9&VUJC6aE,to;6uP1Bnr;W<|$3AuZfplU4Af7LWv^PX_&U!+p39Bd;,*(4LQbjHA+rE+dnMYf]x0c)&z5JD0%b;#z>KFxedkc3X;)$E^yxCz(JDm%|0YhhX?GItH#ChBdO1l[PS^,mf<eAba@NV#<(e^lL,]Usj+1^F;o_Y#VAEseK=9%Nhh?SEUE_O%+qT;fa#DwuO%Vo=EYLQT<yBrIXb$fAV0,]b+)K#EX^oZR<SQZ;FVm%1Jqfdax:mK3BuQKSIB(eL:pJaT5)fLoy&^2V*+MAF&k<6#8*&fUJ1xCWS[xc&qUCn%R1fY,:<H#qs;mHWOfBl7_xy)CJA.Zn;;oU>5O+k!y[S5Aha>Viz4cL;bQZlMRCMasY?w+Y9r8^hbW5(NnEqiEu7=O8zK?14X:qfm[.pUn_)F990f?jV7)FG!+ijhnQl@:_R6H6W(FZCqPhQ^BA:!&zXF]NU,krWgAR1;#rAH$DWD.8#kbvAzxBi^bPPp7QF=_!T|[t.$3otZ*B_.qm|Z0!@A]xl9@DR0J=4O5$NyxwNe@rgF41HIIS;aeu>h()+e?u!W^hfjbtZxPfu9H62iBEjLe#PDL*4LPW=BPaj;^8gx0PlFpW_jXDgf66aaCejq)_g^HasiFkXj(B]Cink46yZWycu+!8<?ehHW2FA1IFTiRc$2URd1j)+)jJlRc1[fi&][YDA7wX_,K;h1(6MURVr?uc>ywWi&fS(Oc[W]p9@=GPNI9%=NLpGGvu?[h]zEeX:Yk]dShc|tMLg6wfP>pcLL<gZjSJL8:u@?)HXRB7r:#4%CNIi%PO$[Vsu4]J31.F_XI;^CwpJ[Nh1v485&hMa_8>l<xKmpz]QsVPH7g1J(ce>M^xjO[vOnmmIZ1KbV>BL1^x]2KZk@]uiFZ;2y[)|(Q*ZKpLelcb_hUvIutjUne4^d9RFGsHg?8ObNBpk3_Ltt8O?2:ow65fK<y^=v,x(Rqu9A)O$4kor,%BRE2l%%t_A=m59o,*zvS<TyOn$<kEfV6x*^:zQlG=ocz:ag9s*sw<)9_SpMkp|K:bU$6G|<*JQ+?<o^.))_$%&9#u&4aC:l1oC5,^=!*N.CN2VnhLTrbTlP!)@vd|kR3DFF#OhAW*Xl<RF=8[Jh!q4gXG[rlk[$bCb&#nrv#;V&!(t_i==6|BARn>q?.2+]L+,x6)HCJ6m$rlUg4cJO%#=8?z))UG0xP(!RqFd#.l|D&I8YTw_QN?@*!DkF+YE<@y@X_u?HprrLpEtwJYBNlW%=J?Ml7R%zzW[Ta,uldN:>=uiL=x;ks^TF<ITS6E$Aw^ePX#3s5T9lzQ6Pfb6SR4PTQ_F)8@SCuamjc+;F,Vg0golC3Pb%NM4AkV6IjM^gB4pUqh_AN@u%$Q,=@1D|0_[X3.Cr&|IOX?[_%MKf%EQVw,*XCs9J?|1.]SIF]|E706:qJK>Cg<&fE_oF*)oW%?|8GzZT^Y_a&8s)oJT5jzElaF*PZ=J7[bNt*dE]3v=K^:FfI:3Sb:_KE0nqw2ocvcS]Q[pvd&kbu1iZmI=AkFh^P>jHsAs_mHlVIKe#TW)==!nFAfoO&l=F5E!rIHVP?^|dqDoQnycHaNj?BYFHRZ;B?e|mNRH^p:JvX%Kw$t32J#1pgMw>$pTSyNguSVn7qU!ttL2|eJHEoxga^sECBTtQwMJp.>7%N|6v^!R+Fw7vxJe)E4NXEUaLtCxI:H3UO7^t(5q]9Ek?x?tr3wjG+:sS?0L,v6g=cy=Z7dj08NaODRaRi0UY#zDjORsS>rE_ph!.0va06#Vm<U[)CUW?qMWV>,HvcNaqewp;1xbo4Ylf,8Y8(+QEf#g9d)%izik#PZpM4*#+&A>@o)SW,]Sh7Kp)Ttl<jUEQaROjK?JSeh&KTRkYC?_YY^xp@W.XH=EXI(Pl.xQyq!]>&^^u.QX1n;soBJ?%3mRIOz,wr1VAXKjzFB>3b0HGWjN4t]oKF6zR%vHZ=DEx&Z=9.]dXbu@sq+Fnt6M](qklAd;rv*Un%M@BM|X:T9i=ZgcLEEIfni0xmJ^uK+vbfmbvItT%naOd(|h3KgTdQ_>(k]=)F6X[YUgcozGV&&$0Lg#Ym6j[3U>U*2Et60I$S5Dm8N+.A7B4bhnjnd4wYyX5Wa228.cBr*xg!*Dc[=(#+sj<CcE.A[$C]eKI8zqI:+Ppy6h=?:QdZ2blfqR(fCyNo7!Y#tQy$Bc+73%pLx>0(aklUfepuyjnBGZe(7TLOQL9yk[tdrz#D4+$T:^2bSfM&LVtBCR.,9dZ)S%mKLl:$_v6NSSUZj)hIc<08&d#Oiw7rYQtGf9;2wjJcU+ZQms*c1,5APF99TxVs]^*zol*?$uACmYwiDk]UJlOLIilbRQo)SWX3KP6(z4FdAFbRcFNq%k!$xp_XQMSGO8UsPt:CzH),U*n$vR:9*jVEaX9gZb(>jFI84af*J7dTQ>PE7_j]+New=*.X_UQm?:fQ]pW]DB@HJ5ga)Y._LD!BCYwwe,c2yP[Nv7TZ[iXu.#X58tHHi$hML5ub3gw@mnOdu^[XTs#brBmh23XaoIH(h!pE0CX;pWQo(lD28:,M9tR$x5iVN[OUFfN>+ER<n:90*M[e>@6g|O7%iapbYc##Vx1|I[bUtC:^[(]9,OxOZ,l+xG40%:+_Zpt^tXLB<4lzVEhozsiFzDVR@ckzi7!X77n5&QR;BNh[uACS9l3W9l&3NWNB[umKmt0T%Y%65Xl]&Wh&lY#@08#[ZnhL|Y9Zdsoty?xM5:$u0O7STKNMn3A_Rc)Pd09@[r7J@;+D2(9GA885e14C4%J4W^1Nr#a*=v_.798SekB]ITxfY8TX4%X5*>rp?i8F7zwLyh%Cmq^^5R+D5jF8tbsgll09:zr]xkVaYksO0lOCuY6iO.=Nt;w?7[pKYD;V(g;@i&WW;s6*gG|Wj.[ZU=TGh3A0*2E>KvRZZ]U5Sg46(8z3lAqJ?rU1.HoXtiwDzCA!DFC>Fnq7KDL1X*53wBfbL1M?NULot26YbKm(Z0#pjz8K;3Mg:K6&$E72gQc]n79&+A7VwUoB$_]NS,:%.&oK$$Vt6r*xb.1Wz#j;(Th5n;ZnD#;hh.Jn|6RZKYjSqBVi]LbV#T?$fIxN8Aq(GLo2#9IZW6Ge%CceIbS_#v?N+Y=Q]O_N@J&#e*vE[&&StUwiz!|&mPiHc.YT,ohA%El1zo(_D70S,JNji8oyyqd9x8Dgq;7D<MHjikZWD@_kzd*[$^aP8F_maZ].usEe:5%.cbR]0:rz0.Ru[]wZfsMT3QuuDHG*ghPK|128fqmN.bJzjMWn(.Q^wjC,(Tsk<>x@>36TDxTc.K$3x!Bu?:L#+]L7|>yS:k?gDVyqEiRxS!I^%%gg=xb?sN1_aN<&kO0rU,e8d>M[=DF.$Pxas#AkJd[5(PJc3.X?UN>DL2oQ]ue9wufzDo#Rd+HDG,.emW+Zc0mF[lSW^T]NwtT6NmaQhz0mFoN7?7lN,i:0Th::DUXNAz1m90byfWp9#+!q95bOeQnx?f9RYET0pAZ+ykYp29zSa656O7SL,]9D_oC^iVy4Y?WV;K+S9IpIY(n>_K6Qb3d%=*ytcckOA@Q=o;WK&z#1*_K(8h!U,Rj5#E=u2a)7w_w>_?m;A+t%6Lm]AuMd34+8qxAu^lBk2jhTmU,;L11K,EbXwka+xbYKJvP>u?%60XA,ysehQV0Uwp6qJJWAe0N@t6@Mz?9d6l)TQVxO2h_+T;JMq0aJ<yF&=S<w)rPT6fx%*PCA6nF0ZFTqS^0e<Zuz%TSuhH8TI4tsY>s2pV2916mof[m%&(tLo42r%3<(+e98|^ikHLuRAHiUd+tBi=V0M#j&0vh)phYFgYg,achvz=]>M]|d?Kha85I>6Q;)?tuyeXs+CAVpW;FW,yoQZq_6[wgTg!9f_;;^TM9&K+Qwd5LWyKGMfV%j]%HryD,Sl1DvQd!<U3]Nis3kfLh5M6LcfJj[sEIlFYHI:QLr$k4gV9O6,GUfid$rQQZ6w_4D,v*fQiG;mpd48tqInE*Lg++;@v,zMP4V6e_=wN;2[[Z?F3]HK]Wogh(bZ|>DanE>aDvFEfTC&)f^Ff+W@jjLnrM5xIYd1o|&[1|dDl=feUwl4%!h]+0FWHOXHDA>2RUJ%J2aJlbQ=],8kckA6L?P>yT]As@Jd?#gtFhlg;Kr1y:8I[YJk,eRg9356[e,h5#gKV1m?19E:wjO>wkvdFuQ_*O+SZF$J@fPqoEHQFyLlr)Or;?V=UVlQwo^@ayC@3l*&=9PrhOKiK^Fq*;YRfIP5+|vUu)w!OhRMUlHrbBlct@>I9(bFaqR4hMcy?^t9#h7nM]Mf_S7j1Uia9Nxq7G*hP&zKY^ulYo.2pCZsL_z)e)a8iDDoQ,hSXvy8?$LVgrni9LyXmrOqp^Oil@Ypt=O70waZJ9X|rOtoz!+4>LmKTMA0DKM0Agb+x4B8iWN(#=sJic91RMfM&LtPqMvB53bIZ6tVHl<J4U8zq+PO^6^Yftcx@_kOXMgXW+9D_mK05z_JXyJNU^C#lp.=S;2OWzu1N!NZ&)P_qPO9;b8_wCBtz5>siXeKlGSAy@7O,wq+feGq5FISgGvL7K8zsm^TG>:JO<$GOF:SZgIe6ej26S5,<X&Pvas(yCcA!F[g&3.F8g,|qwy|GTinaZdZa(3aWDU)W9&TN3EN?[dGD@IQM=@z*,T%aTzVI)iXQwa@ZT^qCxaD,D5x3coW?K+IO(P|eBOwn?0dA.43cdR0lowVSI|R*(uUmSneU7A&YwA(WFj[SdW5xb+$yMfLJHW.Bwn[PI^[z+y7Y5IY!Z+3YR[7wN+3:0]Y3V(vzLM:d9oKevU.D#F4C02!SYrm!2QZlB7)#>d>%=%+*X7FfO&1J3?RK|8(F,>BO=S992%;4_ofNYan*:Wt|NA4MXwNWBA;3$u7vQ@Zz(O[KL|Wt:?iZVCSDXQ:mX[6ISgrRPa8UPuk8<tggQrkMoU;3uEXUHI20MX;z.87]FFtCn6&0|hJh>J]RzB8tP8;jouFGhp:Y.,>YuiS!1mw<iIBa?m#JJ!d#WT*Vaja2IeNM%ul0&tS4i5r78oTg9sv2v*Wz=t%zHRM>EP8_VNu41oq:E_U>!4gfiC;Uv_*YrlL^umS4j@k7xl!z"⟩
theorem paid11 : verify shared band4 33 price11 := by decide +kernel

noncomputable def price12 : Book := ⟨Tab.ofList 0 6 camusNats% 2183 "fHl1Df$uO%vH,VY,i+KvcZ]tISU:q!MfKX!?2I0cFj=?u&Itn8tdqnE9yT=sxtP!*(|nPs4s(8xfI7SF6]WPVjMO(@rLhgxd5qC|tjUDT4eg!xMnH4N%4:U3%7fTL^:][$pUp^JNk=o>*!)VLt:6(0?a15$=J8Gr52E>,2gxxO;v[R8kU|G8EC6jRAE,7[AG=q21%faQZa9e7HuHc3vEf00dc?^[e<(VZ[Ie3C1)V=W!1mGxx,6CW@[&c|[wa9T@[)k8tk3bYd*0tbeA4<|Wj,,1ER9MY+vbLLP=u8dI?&!hi@m:<aY=C@s@XQD<EKsK4wpUEYO=1D3CnV_I0iE2x;$9YFz&6_m.EZ_K+R6un2$)J^T0C[*SOCUh@xhs*SOCUQfrGVuABG|2n?3T.fiJvL51^4WdlYHiAu]]lFkD(d;lBZ?j5v1i2VEy62oJUak!gYWfl!kF*Edk=6Z*kIJk9>fmJ?l4qT@6=aGyJaL_WfsvC&v",
  Tab.ofList 0 2 camusNats% 3673 "JjKgI,b2^TqC58nS=$Z5CtJFe9qE+JU:7m0wlh!nQ)w<[bp6w,dSU5_+C.#P.Y*.d.oK7w.o#jVpLA1^R#j%Fqo*pNK]C9fDq*zGdIFeR0Pl:jLb*qNeB7$>K=7?Bqa57NIZ4K<Pp!d@C^_k3YptlLtu:]QiQz*Xw+<PKW74YBJ:UUuK:u+S0Gh,AtHNxpe4JD3,l^yJl(0u5!NvhVJ1rpEi?sg?mbnR.wWu@$.<X2<OXTQ17*3C605iQfOl7;.uMxM[xmf]E9Smf)i>;k;jby+B#C.%&v![%vdokogeBr.n?Fqnd<qT2sNj%6ew$?WEe?I41KA7n3SD<<<A*Mp;FAv|$i$j|nJrZ8T1Q@V,>(P:ZZ9)a.Jou&.?8[@=O@iTY$c&i^743+(ZyK+eR?oGGr^@,^gz;jB*^5dzP],F%H57tgV|Zt&!67%fD|f2>&0d,auUKeZ;W%T;k!XlaiHVelfbqspb0K*i7O?5,qO7T]M!ysUCpodHKBkFJjw8$i_&$mCwsN!7WP@XUuGaS%vw6ShT3CD!e*C#brr&guh4hcBy6P<uo?Gbc[MSBhl.xl(!M!6N>2TBaxl(?meB4?vDlDAX0r;LL?hvn<r40sPN,#jzI?rmMCIfBb[g;DNLNU6Cl_],Y8?tgVL%_T2cpEZF@T?eyus5lQo1c^mRK!b#r38k0N$i_HLH3yZpCObvp7jbbx9n5(N$i_HLH3yZpMgx>tf^DBxuGncN$|lJLH3yZpQ2*7ppItd8QF)Vta1nmCGuLsjy>h.1mwDdeMLi7_m10V@O2FAmn0T=^P%>pG$kCSsP+HECD+]0LjdiywWd)@uZM@fu]6elqc?[HrsEYF_nIb.8mUw68IXZPIQ_DxfZ[=ITsM!%Ee9z:1kyW,%a?.Qc9z20w77TyxC|z.F#sWtrc!@A+48RPppp(TA#]?m4Cw8=mJ^Q&fb[2+iaSjS^Eqo8@k@C)u1NfBJ[60oZzqMbK%m%q,Q4z$_TTiSX:=7V>Xv7AM(e)kF:BO1ZX%6_lG6O&X$v6gM,kPm9Pwv2;+1Q4kbBdAvX1p5rJ67OZY)4I]urF5g%=6Vet4TDLE;OQd5Ah4Y_*z6X^PO69JY|w_U67fg8onnN&bCpMGo#^3Gzc)bIp1)LNHyMHf6NjX|:_kp<1[HwiHr?r1$w$hR5J1mS.D5c]tKoy7j:,B=sP5H|%u;]8*!L[iWu[?Ng8<K^S|jC<O<4ZlPF1u?P<DS((MjRi8f6;xH|ZhIA%ipi3RCSu74FAY2sBinrH=[BpTGB*6Gtn36Nmm]@@HBJSyd^>LcPxiIW&;4okpqjJpzb0#(I@T(:XVw#ElnXhd3,VbHkugE>HsP3Bl?;$c,dEt::"⟩
theorem paid12 : verify shared band4 36 price12 := by decide +kernel

end AggregateFinalWindow.Pass4
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 29000
set_option Elab.async false
noncomputable section
namespace AggregateFinalWindow.Pass5
open A156.C4 A156.RowsClosed.Calendar8.Grid
open AggregateRatesBook AggregateRing.Strong AggregateLate

noncomputable def price10 : Book := ⟨Tab.ofList 0 6 camusNats% 4951 "M=(w(p$DMaiVbnsIzKXVL>vgQE:J9x8Ja|!*Trb6.xN=W3RX#_1Pmu+Chev0jeKQ|KwJx]wQ<W1FD#Z6kZBvxN.oS:]WY?%1*lXL9LCzdevb0&@IARq3J|XZ_W)USHcQ]=qJ$XxS+?k(K!**:in0i][#,MBp,>gg+l_t2oxL>imw<4z#pHK;Rw8>W+vYG8HfH,HdAwiOf7vw!>>.RUSuUo,)uWFh,,B6<IX$vj4?!Phf<zZ8SHtdLRK:CNt]^v;IrQgLiSCK:THjY!USBHdW4R_GS+h<A=]y[@%KuDC1V$#9I#d$_$YdjiOU&VD<M1akWD$Hp%irhF(FRmx(E5ZA$[Q_[$pHmHOOz(_vt&TQ!4aHL!4aHLSEr=SOLHC>!L>M&!Z2A)@&b3I!ef^n!ef^n!ef^n!vc|P$XSJ=bjO+o(RGyh,4E7M<4sEqSDa^i.j(>^::aITQ&$gaUyXh$UplBpUplDD@(3c.tHQnmo2<_INXy8O,EGqZCtzT8?#7gxeMr1Q<4tCEsY%kR4o4U$4O@Qp,7iCBYrjlC1(w;C2wxRoBzL=|25Fv%cQQ55cRDhjDx7Oy)8#2By+),I(U=*x8J2>6uguGa!l6?^4V3WcBOwf0M@mm(Cgn5Qsq>pZI&ZMa2ALO%.>kQYSaa%zftiOX*^<K]l<..b5S.sQrCIR>(YtvjODdFM,VI^%eEeuKG1oVR@$*qaZ*.@g[yQP6LS@Oav9D=$^%%L,PtqETs.sAEUGmN[*ODDKt]>pf.zm+z0<0^ZxbxHgvxgH)]4p1pkU+m&Fmvx4MR[YM]rV1qs|RVqDn!jhmR*.J&TV0I5O?zCDHAu]>qwz3>k<7AX_FGa9Wt6YK]@Nr236MVTf]@;v*L,*7NCtSQ)D?*90[VSqyY^#6,e13ghmd3fEz>hr=tOAQZn9fV:f61D8P@1S6*HPP5kw|+qOZyHOsOqbf(zOpK%3r=6zvwmm&Rc*0u@9U0Z!,&xYmadYm|Hn=JP?^jn95%N!HSjoVAQn4Ans2cXg[Xi[&;kMF(qXz=HZ3*Gv#):]BZ$o&[v!x*$|dy.wh^hf2k3Nk(6_UOJh$.bqv;PVgaXn:r@D:b)Dcwd|rp5x@1**WTY34*&jiL*UBN<QT_!bz9.EG13ZntIdC]4(!S+jdijq(oez+]BHwGp;m,ps4zKufnkLJJ*Z%H@L#kcfI!=JJ*Z%H+DkoHg@]^uGUic*sPf5M,S:4OHD6|P)M;$XgZGsegKMe%tq]?a2oK%j*GI]+8H)PfA60R1Irjil2.BF?]IaD_,Tz#i=[snT6q&K1=8m5E!9s&4MEkX&>hV=ZQ<:>rk!sgI_L,6<_rVD3FR%RUsQTe6[[E[K$$ehqPB|ICD*+KhP!Z?FMKqz^R^>8lPB8S5!fefAGaE$f|=#988cjul[oJ=M@H[fOb1=!Ob1=!Ob1=!Ob1=!Ob1==4GP,?s)Gbu:6!&Ng@9oe*I%gFk4uwnF_hsr,0,J4;G,K9=n(9JP+2|mLbOHhNr|bY,**,KV:htW#xzq<tfG*CO7A8hY=M1U?>s.j21wSF)eZmx=DzNdAR+Q]AR+Q]AR+Q]AR+Q]^>D:kcqrGzHIzG>m2rRRwfbpI6q]#iZ8LGr;Z4Qc5)>P]Ha,2HnaIBnd+@W^M9A0grni;0UImlg3W0XQB4<4$aCSF(:Lc@,&liW4",
  Tab.ofList 0 4 camusNats% 15577 "U!;M9*ij[Wni&f#v8M>JF>9.z94vMVnh=0zAErSxsibBt3]Zk0!l;)%w^5%lr]3lWY.yaho5zP,O@cJ*o)XESx]!#n6f(FWZOOu!W=uE0#t4.ykZ;5*%mzv*r[PEPOGR&yw=mERfEI?;14K_l],LW,*_|J:A6yl@km&t>)*DuRY|cVFgapwWGDzo<UegGysz|()Fc&GMJm)IdUnDD!B^o$cvVWTOLIL>euwKaTJ_nb]L83)8kx)fcdp?4Epg(bU.nlwp032X:y9rS1M?ME[l7Pwet%@NS#ukK@[V!JWL6<NDrosEfl3k!F8kzYpRg!_Hj0+4#9KvCHcOPO6xW:G>oL)E<pg*mE,Yu|NqQy.V8kLR9o1t9+Eh!@WUL<:j8w!|I^q:aqA9H7on]_,#fg!LR30ShVexr+LUvs^&Iue=V[O%YuoVenf6zzqO,saTAp,mJT#jknq^v7vmWs4OcTG$PJ+rw?&4rwmL6JDEXM,w12,?t#[1H4v^Nb52Gkk+=Lb#6az:&#+I6t6g*p7w(MbS3Sp2p:3>tBi%QL6pvN,eSckb]b(,h:%kP<WoX.Gh!QaFNUr|N%,,st$Q5#:nQib=C]Tg=!zkWHE.)um|nX?::FX((pbj.472qWghDVz$16|vq@k*A.6lFv!uYuD:RkMOAz++[Uzy(lWt=9OS9V0XiTp($idMFXo6LmQcd]HTx9fCGX$bLy7J26!cbk]j#z+]nZfGN4k7YF9lg_r$8vdbZ5s26BrgwzHbuu.%^_w5S)]NDgIGnx*j6%U+D*lHmBr4DpKyD2f1>eI9Q7ar.wf),6jM1+<)8Q];[S*)K_603i$GKW>K]YnIo#@s^tM7hvtM7(!,&5^=t8>g5lO7p#=^dfGPERi=4s@]BXML5Sw]h@|o2:r8@w_W[g[hHXF,jP,B*r_WlHfi2$8^+SBex.$jO:#NL6tHOG8Q>axp>!k@<yr?ITQ#HqG,g(PcG9R2N]u^]jX4J.jB?Y#fQZ4#)@DhP:mX*tZjT3flL:QV@]%NI[Q9WjB6Ijc_9eADR#+=cZzsrf2;PsHcp$AdH1()RK%M$y6@uffqS,nx]!L*fZ?wow%XzV_fEWk:^uL!S;xaL+?|FI(OhJkK]?a>]!a&5]*OPq^v|4.gB7S+1,1LQUbO&kntdu|HcUC?#fY$,K^Qk>D+Q)R^1f8X,QsFEe@@fR]dwwfkf5Q36?+CgU=s?2liNccknKmBaQM=UreA1QOVGRjWo@++?6UmDO8&p$5VRrU+TW$>w%2xvKYF#y=j>d86oF]Vc34>t;]!]9%;L&&SN;dD&lv(Zt_<s@:Pc).hJ=o4*eYr9Zg7Kg1lTe[c1WPzpIFUb6]L62u7uSYlTnrocdV(DqXEr5F|HlNQtlK.[yFuRChy3k,tz|iX#5D?Wr&h(dvGTuD+MP]cGD=mv??]b^aOQ17#Ly;KXb%2EnSJ]Gg1nY_9_bpiv!K@p.p;6n#|l|AQyaHCz_cz(UF2$Q$+M:c!FI(gY[!xpCwbm=]D=|i+Nk)iA7;hVeDCOojv^RE2vBcx^8Jgd&!F,Os8S#UC_q2s4=2i+^#yBqT)9*1eEkHF:[DKWv<!AN=o&&kI2e);(L_1E9?N5Sv2vqsiuP|GS[E|OUz^DODWLx4<P|$cTltRin98z7w?U78WOR<*W=ONxT=.:l|5_VE@_+VH0D=4Be+!NLbU0_wEL^f1)li_et5[V(JBLu,2DCuSoCk|@mZY5It1uH#m^r&H?]oO1:sn5e;IxRPbH7rUc(n:VwO3Tcu5]@AE64R!gJGHb)jk(hNWyWSiDYTAa!VyHHHwI$nJ|QqzQw$;]rw3<(&eG.;Qax6%l*$)r^r^wiNr=Qs[9yp0(S7&k9i9RLl(m@6+@Q)we0DQiwL,[B^Tl3?VOceB.G9ueLA*EzX;,q[rkWMlfwy7;UEGtp[5z@:?5iMKh|Sp8TynJ|Kh9091R#oO<fzxB8|0l>aKfvdp9#fk4T4KVD(,tLe<KAE36Hf+Hp<ge|Jjv*,rQ2b@x)odvNi6fza7$sQvfaV07jo]tI*#1:lKtMW7OOs:kC8|skZP&0m2h3]r6K$!uFT]VcjSAW;,9ZM($m?6ks6o8KYFKl^2Jr6d(mSdvxk%mS1XJNwTa:[!3hYy5dtZHaB>XK@+)bLT#v[xss07e8p[N5(]_]+;m.$eB|&H|ZrMhA2!FBe*ZX&]KB:tMbY1lrB<S3_cMXDt0>pV4A7aQM%*4&=v)sUE5G8y@=qCiphhGkSq8G[YI6lu=(k(iI%E%UF2+wuH9XaeZqO2,zV$cOh)TpUOg^f5[5mu_kwhBtFu0VV5ww$V.M5mG8ppOH8)RC18[iFXvER:5=I)f!9+;kxmo>cusIL_<dp&Av4!yAZlUtA[yjwY5_$zMvAVimbc=O5WP2;)PS@<#>g(sx=D;0c#@0WY$L>|_:bz+Ng@X8kC,A=aJ9qc.io?elz.HxhDmy6%;%^*%Cp8[]xG3QRV@G*;ZgKl*gQ)1Wf52dRTYW_MK7;!gl)biMRt@*k7+edL+w;FOzbDNZXLgoj,X%|:[|H1:+=p(Mz]D(tAXqr1ddI4UCes7R[.WZ3R=;ZCw0!F.Jy]c):($USCQ<8D4MRqoMW9rMbG*0G1|l,D*&6;)E8&A(m.Q#a<_l1T*?s43PXnY.bwT^?cqrCvLoEe6I$*ptB)7zCVheDK+P;BtbBkovMkher9zn[:=M(W<#uYO^(>CLDIt=H8)XZN008Z+6J47lm)Nycl6P|kd6Ol7FOs(_k251x;8kZ0JqeT,AMcwDMZW%^Xrz00bOFMC?s)xunD332[mxXHKne[5c#RF$%X*.!uQ3bQBeU#2*9;u(;EFtW4E]%37thh2K4rGgLb2GiW#Ohy,hfvCa$;^k6uKB=l?GUg<&o);6e][vna<)jXSwvwJCjrg[=M)l*8HU8wWw]A1>(igghA[X.?aQv7@Jlo8s]!@RHd#AVN&gF=FEyJrvV%(K=;,N]FeFzJEWGa!mbDhBA9k6K]A%q<m?tlg2cBo(rTcav<E5]rq_:_HdH$,azD?eJW8lhca7?*#%*UgakTUMke_c(hrf?),3O),*B5dDYJPeE[LLnt39KsP,[..<$iW@l:XiNU^5l<+hju|C$rU$DOLc_WkzNie,mR,Kkbbe#3MeQoo2;YHf4:6Yl8y=SB*kZ0:b62YeWdwJ9g5x5cpR=Z]i|l)!O[uHK$Y$n2E#n4Meq)tfuK+6f+Iu|f;&rZn]P@#$Cf5lY]QED>[535F.;lt]T_q#Q9Ps4ej%x1?j.C+MeB(P^k#7,0CeJo@wt6LZ]XbasX;j:QEKWG]3[KT@3D59Xlwefv163uLgAi7q6X4acb4NqDi]tM?b;QhiO?,t(X)Tyana6OdJEgan=]h&pP^oK9,?Z5ME4PXrm*[VthE+:cv]vCnA=[cg:#8w1Wb;HFGWm:@<2A#H1.sy8OE&<u:cY3$|@_yT<1sdqUX7oZ;81DS$Ub$EoW^atD3nR$=Kje[hhtH[pL[z=().6q.C&pMu0[Z6M(<ygLm0<ce]#YN%xH$;q=>mU$<ce@?UwL81gAe;a9;wHdxqt[=!p.U^.eU^ZXxO5;I<wxyk|x.k)XLt^$EC2zz,pbD|dWL,mO.B7[5,_&AogZne#y!s8rSWq_erh1vK>lwO)dO:WS?V8^.0kpATCRLk>EU=A^92zz,pPk#r%8Fke&]f[YJ_I#iIPO98|Rk?Fya,0NZZyz=ao#7#yV@LmN!@;[.hUy*6kWs^C>h2;&U.4$i)!&D:Z;S*eRQoMS.N*UNiEA$3VNu&w6T#)aLCZHNA(?!u&C90ifc=!=XRi3T>0)h089<9Tt<#_Z7GG5eoJj:Y_T1_80I&ZrUqu]P;sGAWEp(gOGM!H(E9r8.[$>_PJ8&*x?f(;qT*a!(sKjEg=f8+=7#xtk]TyhqR$|2,ShsEp]W:PGci45L8mQF]wTaH,F?Laz3+yo;:RBeI?fV=Z=|_TmVhH*e2ZhUE?zODXL%;k&2.aoI4=)!!^#EJh=uCT4kXK[XE0W<9<s,x>7EtdKVi2Ym$!._ouq4e)KEQf!Rs9>aGt4(U8fF@P&1O79i=:,RFEZ*B1w0Ws:m$Y5x6lO%s=nsgQ2at$qhyXXh2BdB9T$9uq;vh?cc2C3XN]+C>Sof%L&QU7:B>k@CrmBJX@sv:nr^f)v]EXuIZl]WwYB3Np$Tj.imE^rL(>dJ[u?.)+Ib1(=CZ21_i$9zksBH7k_0r7?g1^r,V2VTM1P]q=4+kbd_>@(fRwLHtTUCEO7QLy!_VGn1_W(|XwZ_q)dhZ!^8kihM6C]|A4Kx>oEk6S5LT8x6XJWUiIw:.4eZ|nst+uuSsG1G]El$J4Ywi;,dbzy>L^t8L%6dvuR|=wlzVi2Y&a,3,1p!5762sqU=(_X4mNdI9SuKu9T#N&=6>g4+$cN3>(GuY)6RE+&Hvk|V&IhPHxU(NC9!XpT,57wa%Ww;*aQx6qPIDd?A|79eap.I<$.S0($|Q%*XsOP;pM@vm7V*gsR^(jk&^0K!S,,8RBLy*MH6AWmDrnXJ1%6#w>v5|@Y[$l?Yg:ornw3Xv^Yg:LQzGK3$5!>5ZIcPt+uAmq8A%(ZjFB[*XCR69nhx=3mdDrm6NShG,V[[wc0P2m?*0w[bzyhrh2mvsOOH;4Ez&QUOvOdIMKxoukj,_6=xSyMF=]<y;QudZmbVIP8>7Do3L>buGwviJ7u#1LL|C<97MI#X6WVoM9nHdKU:4>y:XDXLL|1694w>K8:t.BV9M*[Rglx|g.>yO_7r1HbxJ(,)*9CxS>P]y7gYS%<ScH:JK+krVdOZU$1%*iBKtw@q3wr+[^xL8N:a2qwryvaHq:6AO<3Dzk;VJH6Z[*YKm_frS^_M&.=lLj?vv79;6C0ph<y;;[2bYy[kD$pQNDeOEcB]0K|3n?KqC6DjswkzX<Q;kh26*vkLH0;arr6UiUu:0iTnfMW]M8b[vNd&L^3o2B2UsA]:[Hv[cA5FCq@967!5=d[FHt=j&7XMm)gEreh5aAa^S2sEK,A4i:9Q[8T.if0^gWpOXdi2$z2GG]=,H4[VSS;[xRaBgUhtRdOATYS$2oCB7C^9fN2?U[Qn(OPH4&!rG@Pr[L#tD68C=;iSC0xvXZ?j?z(LjRe5@bHkOroaLPVHl?QcFuV=r%#Kxyl&&]>Q8>z>QCO[YDkVa.qby;P5:S+uu>P)s]j._sc3|y&,dam8X1_$r!3FE&KAV@<p^w247iHC=RJ#1LOjUWf:@(N$DWD[2H^VX+gft$v#h=U=r02ryKP65R;(mg1>7l+jw+U<9Ty5tPRW;BVF2b.]TX+6fjiDQ#c;uY97)w[+C_8XaK[I8),(e_n5vDZ8!Xkb(]p6Ouz++^|LuaU4HRiP[0tgK[4^<ol?PZ,%D6se.y^7^v!jkZ+eLG)J1iPsMCdVZb$RlkE[hTQ5w46wH=c7]@4ST>i$uv,J&l%Hb<ex>+ARL2#GCN$3v&=aybN,yw1W(AU=y7|TlikE3L,G8MWElw(%MM9bd^FJe<rn?k.gTq_]y+UgZxrqD_,ZTo?xvADrS0,aRL#Z[A,wq$.OSJn+lOcEZxiyPDxvoeYl..K^FQ[5IcHL!CqD#ZwCpIp2s07(Fl?slwD.NfqwjB4tm5GW:lS<|7l&@8VtEuj?jbC*2#o(e:ULcv@^]@b]OV,ows$cn6P_5:W23X+Lod^,>q#ze<1z6@N*^+:J?G2.R4R^r!O$%+zm7@68WCawf@Fh!E99M?c5_.=9>X.AV!.icOav+$7Uxfa|>&a&|mGOV^4ZKv1v+UUm_e#z,vDCi;_8#y)mkNbbsA[RtWLLd4ao%Ab3dRB&+r>X7*5Oa1[7[Rj6:tn#TY?UFDHHa5v(n<&s8%QC7t;FKZ?f.&Z.ys8%5QwDR&ka+Updj#]Lkdn=aWBtl(%*6d*IN)G1[!F_![1|JdF[V1j|GFi(]]n@!eqQL^Q7qbeQA#r.AGDj!9E]H_Je(uq30Asqc7nB0I21bZNbz]bH0$@S=qp8;v9l+P=paYeG^:v&0sfO<C8Rs+]Pks!3Bm6gh7O>g,|HWaYmx?|>.6lGW7##iD1j>DFW(kgIFt1;*n:]On]iuvY5Kh_Z^Ax:y9J.xFv,QG7r>uU;p(pp^v98C<,)Rc7%&Kot_:>@A(cLZ4WFs@O]Cs;VocV<f52Of3H@U#R8U7nCQpX?!C5]B@!0(|OG==J1[cX*35KL!_TO[1XkX2j%|k+0f;_ijTXn]h<MP5I5=Nq>!zP,%8ma5xZ<qsf:hSgzr+cU,i5RF!j[U,bJhSdBLXrwwB7B>bYB!_C.tx>8Qa]hMRyIn]6a[Q:?=!74()TbAIL;pqQ98mit@@B1ze7n]RzEvcVsG[L;DFFhdSrmi%m9nV.a%E2bMS=;0Y,N|JBiQKGeP%n%%b@wuwPWr1=2hYn,LZiSx%x7r)FmSlcInaUj?0<z&Bus=P3TZdrmJDSWK:5&%za$^^)HqbAOuw?yat)jMDKWg)0.p8M(,zPLi$@U(XQ|ueX6IV!*gYWvu8%?ty>8Q7w_u5#weag<0o;2ZB&Z*MF&jHhrB&T%197yyIv;UC.Z%;o1lpXuOlm4U6N3|km+2E%L7x?#Ur|2;0Ck#+OdNpq,6_+T:YBAc)BREre87$nc5c?7DSk%oOel09hxG$+m@$M;o]*gMj]!wWsWp?$at&Px6tjSspojp&hs<AH:+%4.@4<2VLF*fWiNthJ<CEa*C<_XJSU!CRPJx)WUF;a(PAd^IK*Cp]mq@%=[>RrL|cYa_$L*GQP3<)0Mim>X&_2hShJzZ.ubbv[sXFpeLhJ.v|lDhJSIV6wx7pbKOuFh<(ls6Hx%M>fAuG9#.>_OaIp1iN<5LUcM__K@Ys.iNo)||f9mK>v4ik9p9F:NfE8<L@zqEk6ciLHp9L3$aya!tY?u;pRwiNzAfhOsQ=ughc|v77ogs>32@4I7dl.8(]=AH+kDiOuwOls2w:WLqhXrh2==rDt|Pm[V?#rWcEuH#HKJCQ?|Ywc;gUIqUqJfDOP=rVOF^P<uSD&vy06ibvYjE,*$6fktTcRViZ_+GwuH97bGzx;c@[l7BXN^NH2#k,KYjiB0?dc_NM([Y,kUMWKQyDz.a%GJX+v@2#INrM=|6q?_ddMul>dWs$@L?hUdituwPOHNq5UwL^c3K]icAA51StHBF+th,o>kkG%<WXvKT+[6=)Sa<j2(UH5+IN*cZ7jzi!%v$8pewyfxN.;A]5PaX!N*Sfmtj^Mdrwl%ZVJS%PFn$@]*mt%c;Jy!sc!Mp;QmbF7ThS7>(LPNiGVJ>7k:UdiN0f8l:p;3[hh42v&[Y<u16m>cGVrm9umetf(i7PoOLE*$@6l;]%H7$.yPLJT:d:KCyFf:_Cbag[HL.;vY$G$f65%wZpVrj5ymlg^xZfg@Ou$aKKRUt#m6OwjLn#mfd)5|^ri*2rtKR(wSWdWbOM0NDM6@I19i97?@LvPvLKOT9RH+NtV6&q.K0i@J>IcXy$U_MZUv06]%+*!%_0AOlIR5Xf!s8Y(HQt>k!rUgGMs^p=ivLW_m"⟩
theorem paid10 : verify shared band5 30 price10 := by decide +kernel

noncomputable def price11 : Book := ⟨Tab.ofList 0 6 camusNats% 4951 "M=(w(p$DMaiVbnsIzKXVL>vgQ@7r2RL6c*#3kGgj.xN=W3RX#_1Pmu+Chev0jeKQ|w0tNCuh$,=vVaLC[]oetMjiSuCQ5!0=EcTld3ug6P<J#*]3|4gAU_,9F7n,+nI&;TiWR4u,t|I,s@N<PX)=&qYL8vERuvVt4Bx#qR[a)0I>]3S9N_Zkru@sFdB]M[w5kNYqK|?V>Qf_,q!Z>y32$cdB1Zg8hGTFA+aFcftJHJ(>P(Bg!!zW6msH0o(f:2z49$_Ivxx9w7S|^+ISq#Ne+]=@vgCy>fk9@#]@A%jI#d$_$YdjiOU&VD<M1akW>qnueJfQ^d8;6<%&]*:%0Ra@OrJw_PUPv]:7sdcOf?C8$w|_B$w|_B$z_Jd;31lV,xtlg.!GX;;1.Oi0kzbD0kzbD0kzbD0j>(&PwpYVYYw+V(Z658eC#xOOmcwq%EsnO)KEQN28!AxSR?yuNIi5ENF@BfNF@Bf<4xrt#wT&6#@Mmm(?a:pk0c]|###,V!yTs61a_.8R+ZU3o?WKL(Lf5A#hW&ieC$#D<lLEc@VWya_FDcRk@QrcWbmM]f]E(#fl%,Q95[5M883gQvCzLf++<R5iH13:AwFV$.h<iL$eYe;cDDs)mTAEjvoVSAueW&w!Y$ZhX%oHK$qF+r(:b^GG^^OYwWCDQLF!f*8K6;EYrO,[+[Ai@5S.uOl)y3X0LPv0Z)b%Q9|pXhCI1A,b]Pr9abwOpGZP1Po4s^_Nq6umf,U3SDknL4IG$p2(a2%n0R<hX6)TB#oj^LzPwj50b:>FgA+GGgU[A:ro[lRHmk0phw^mgr95_y=bn.e)oYIWY9A=Vg*EBxG!j1NZ#08,8$Hxvn&[tzwNPG,.NXEQ6:SB83D9#B5W7sU]WPGkEqc>P_PNES%@>le1W|gAf@PiJ;YN?Q;Z#hHrSx<E=(Bn92wAtf%HOsOqbf(zOpK&@wT<m+h>QzH:_vgX&fUiw?E<|bf@g#7euENilx6_AUnZHKs&_Cl0YkurT8sm^Ek[&&CXw[M.*%g7(BnzP#)xrY|_vLv(9Bn5%QWX5y0(sVf$o,)?!gFyelSE<67#(]6G]DurG>%ly*=9A%+^[5vjU@s*6&Mo;Ef>Ikf9;*RrbrmR#q]Wf0XzUj=Iw&+u)P7Rcb@7m_l4JWEV?>T]2hU%i&c>k@91)Z^?f.aZYSoCFOR1DrSDR7ZvpxDFZ]ngL7;C7t)kC9Cx6Vdu3[|e&LhTx+(md*P0*XU&nowx4^GR8iyH(X:nBYXEt]E&)Ns..V*Xe)Cf[<U=!TIMfUqZ$7yZYD<[LfkV0m8gR*O&2epOPI66q1.Ur=V2^&0D$gfZIk1.X%J_V#31DD$|vlX=%Qm0bo)WTyMbL4N%h4588:XwYTucZ?YsCr1F2fF:^wD|[P.,Kfqxrxah]DfOG2ua4w]%,gR#$jJI!$jJI!$jJI!$jJIUCNb,Xlq=AnOG!+ySa<cL43GYj[+7g_j%.Zg7VIqCQk7vNVe;Z5=x?RplF_g!_iwfg^J3TY@YZk%=C7QH=Jh^v!lJo=!GdJ]NB4<@9_13^XJ^MrN;=;WN;=;WN;=;WN;=;WN7P#2$262FsKtN^^PD_<#9<&W>6[A0uv=oF#9>7Ts>:J#B6OfhaH!RSG82s)kh[s2X&@]oXvHzp:W6peP4HeL&*6@u*jiGIx!xi1",
  Tab.ofList 0 4 camusNats% 15497 "Jd&K$0y13&rT+G5*;d3jgP)rQ#y&&R*t(Opv!ocabmqskNOYOfmxcCay;pwC6$kQW5$@3&we4uJ+m?lZ6#YAVD&C.jOi%EciQ5PB_$;05H8bNv(CJP$xTotDhSNYk,ukTVg,^Ly[rEnuIqMc5q)5rqhSSpOxJ;zP%VTtL_VSQy,iO@It[M5Kp0QT=g#+V0Rprs0nu@#oR;_m68@,+u^B6hg;kMh+b)#L+HSdLA8PfYbLST;dl6n<Y4>3&jCGti2R$0VMwd.0M1Y+A8S,wu;P)uK#rbi7zEFg:4nP+NKgfK6jgEJbPr4sQZ,,dfvhxaSL<y3^L3Rr%kW&n.5Rw?(qLlc@AtJe,JD7#j;gUQXuc;6wk+Ut#cKzvUX>>vB[k6UT%R|joLJ,Fdr,X%D<^s.|tLl)916k)P2iU.4Nn3cnWu#![KhqWYVu1!v69T,GhbcK[#(#dFlpg>wi<AH7]]p?)Twls!7qMJAU+tAmhnhS&tb*u|4vN!p=M7[C1t*ZMTwW+uVHY%<.rgh@Fi6AxtHyytTZoDEsy;!(^sy8x4Busf4n5Yr?S8yfz2Sp,UPi3=#OqUDMH_$O$mHMTZ_vSD6DD,=D3^>G0sxsBu8qWcc2A)OZtW>_xtE8Z+_zS@tGE,43dnY<hn89qO>_FPRLNp[HP)Xuea=CqESn_H.qvDk=glbb)lkam6lq]gQFhR?|PFpsvfg4m+A$3ZguX(_;x3ECt3=$VwVRxUSE_%cIoa82h..TsiG^0e8DA3>cx,0iZA$<Xh>vFAJ_<e80=mU6qmJ_RK@up9Td=wtAQ=7.78SJbiw6DA=oI;%WLNu5<FF![DKoIJ%;K|#Rw%cEKb.VZ&SmHzd0;tu8mTt*9VABG7mk8b0,qcuJWl11,Wxpo_0eu^=8@[mSHfo<T1eAYq$.hzMWv8p>8zM+flebq4l^Wu,qeO[#,j_TY)Cmg9okO<eG!4qx[|^|8x9$xI>U!s9iblaG&yMuA6qNW1q=r!bV?c*gRPAeG=%J&Bcm+fV8P=]Ptd$oYOs>ZUpuZ.uEmg5btO(P@,4wnDVDU7eFDnbV2hUPSlaX|qB1KN)A9&*A5F66yWAk34m!#wd2#G6MEk!$6I!Kj|5Ye4NWk[z9i>;eBCa62kAS6UsH7>t@?kl=uD0k.g7CXRnWHFh|6DG=RwVyVho?S5x$&|yVbayY83Ht(osJ*dHs)!.!4encJP@u#kcB2VmCkPh7*svIy@o@EPLYBS;bg5^H,<.DFj3G]4X!|9gXt)!U(!GO?in.SK($TB+u;y97A0;,Sj^W8tRC,rcl#vd:#n]FKTL>n$O7gtAL0wsW%n>Ae7[&gWVY,N:T|A!Vg$xHmKiJU]TNU]TKkjQcf_sEc&odmo&I%+@r]DaA>[qg6>U<gFElKGwKo7W[7rthmF#a_j9!(8gj8SsA=jF6vjTuo9D,RVSDf2fCD@vO_8HeQO6WESHL2_a%kcF36a81=SPP[JduYbq(J0yzM4LR*qMlwoi,HH6qo=kZP6wx9YJ4cp|^ZWGrlY:45rxJhcy+9RJ7OZQb6ALMYH;S|J&8ghm#&Y_Z>b+Vio=CtAokaos&:Yh=on;2kW)YOHqSjoELn.d5w4c42BD?&$2=n%4i(539c0;%ZeJxbPU)ctzm07J$[R3gt[RXtL>M4@gKg1TEgro@[_a?;m8WgFfNM%0TluYaFlmuQYBLZKIAxj>mm%RO7LjMFw+1yRe*^Z453dt_a>Rr9BR,mc$pA7,Y&4AMVc,7x_MXtj(!zR;kP^&4RiS!T:R3Qm4t&j5+Hx.gW$454q_pVXOmd.x:cPCqK=JuV_p=jrob#nJyj|nLo85r0?TR)jTsqy#Y((lHm?BTzr8P>>e8>0CR!^>M(vdcO^K_fu=>Qs[Yiblk$o.doMd>d$)Y&0!^#!7mM4@a7uU%@^Ev5GE@2YJ7E0)L)M6;RbaNv*2C[ddoEwb#lu8BVyBPF^RBZD_RaL4lLutw5VG;s.Z5qY&=ZP_sVb!5m(,.9,3Ct^EY[$)X0c$K1a4w%q^6u+ookeKh]tX!Y|kP<U*Xe5;:X@e6aM8TCw5e[,i6&@zDSeYHj0WxXIJ>TB*YCmxWy&bCOYtVWP>tT&@U6g&(Xp+$P&6PLqt?#vQJ_&C<bCMCT03Y5d()E.4H!E(xv_*GJdX6._C9:_9Yt>P3JPzFE]86PmQc7X98,cBTa+ny.[g6@]|KJP4bcmxCoG+Xv^!+PL|jrWvlS<s|&+qMQJTDnol2@LOHP]FRYt@Y1n4]:|=2?*X>4JK0,Zj+1o+f?R;Px<Q*rO6qD+IQQ5wIXY4O(eN*:E(vOK&GixtQfRc1jLA!EX_5uYZlV[_;sjAiIq)5FpJGInC;$?H%7U@*RyM7UFu6!n6CpPa@q<XWUdY$0c5p6>*rY+9EqPqmf@d]^61Z60hJ;^F&09J0@j#9<p%b&[SG#;jMD@;+=@fW[A|reKmfm0);%O.8&$Ikmst9dM0BCLhtwSAQiFvFo6CMz$!<[[e<2n7jZ3uK)GjHVG#O@=3NlN]F|ibmYbXOA;0l,68U>v_sneW3gWutEYE;?J<%5uy0=L7CLM!.TE;ltA]m<]:ZBwN(0rINoQ=6t_WoVLUHjoi5RyDAKnYzGMCBQE*;3So#C3d+w^Mky_o$mXMlWWyS0!!FJboSWU[%za#?h$e<8=RXwKg@|KdaT[[oD|Lo,T6u2)##1Uh*)e+MwN1IeDtRU%o^)^MYN4it_6d7P#Gync#QK,GNd#fP3w](eM>tHVK!ZThTw6dr+2JOZ04r6xlCC:7uYzkwp5^x%zQemI.C:(=_EfK&t#z9n:C2?DiAk:qE9r3Vx_mP#9fgwEosBIs5w:El)PsS4|VxzD;HZMLMYa_)Zf)a&Cy:4K4rGwLY;fG6PzpQ_7j&bd^2brEoV1AtR!+[Y^4Lx6]lBZXL!?mT]nn*dpYv&!s<<.^!wvYc6!JOK=0DP=]23Z@k*W>UOZs]AWwkM5%0OcIaBvZ&1%oxsQDEiQsHtVUkODY0@@%L!#L66<H.^T;a@zY+kYJi^iSvNtrVM(NOx.=!n<;3vZn&BCN(T,eVAD11f8Z!8w&E<w<AZO.;+b):lIX@ZbAm:#%:h(1kYRXac@g[B+,;cF]7.+Uxk$MWHl0_Y?9OrUYxA[3KD1&(^G&K!M0Dl&<zG.t]IdrMgr:ARaCo@@Nj[Ds*cUWTCUu7@aA=Z&Q)R%(C<EXXJ.LiTNfJ!TQx4i1baPE!5tg|xMzUa@j@HwqGm<e]?PSLcFw,oN.2=a3JcYQ<.1hlLlOavlH%wow(,1uo=DOH@+fWivnjcxkY!vPYnaKpYrn,XPD[yn%@p[L&N*41N5SQqQnn&Gi^oi(eMqjc5VsOu>&|rufP[w@5>sY>i>lXmXKHW&SDa(>a0F9gg1lJy;1uAq?#&xf5NKdG1mLx09G>+boz!7YEvN#?8mV3SnTTKb?WbRDoqeO.,bAG+dOLj%pd8wOwv^3J:a5CtGbA=Wi*D1x^rk]J8mW>elgU6GCCiMN(r9P2wrr,qI8;+)^,MM_42:U[9NfxkNf,Pjn!oZYj7=b)lH5<rXE|7_p1DPEU5#Ky<UwU@:qxN(7:WrlO&EU_<XIry+i>rKmZQ4j7kZ@&RZ0:s1]zu+3^,G_.)vF=^KGdir#kCpU3k1MaMIs)LYIyy>MS8&lf__iJPNIW6ck86TFdP:1n:m8>Ffq3uC;EVU%;c=XoZXE2nVoXj](U*8)w4q)5b1G#Uv*&:|XE0TXsez6KbWe+i,$,r?hZ1mCsm4_GD;NKhD.nOtozf,7a@Rr)<6Vtq3>uZ(OxzW>+=jevc|#Ek[PJ&(k+|r.KUVs7#Q$0Y[!<lt]U&3u9:@!j^&QrlA_Nd_rlh,ofi^dY$Ip0D:fnQg&_,5g(o1EIkj$L,|JAD7zz5rGV)D_kP!Xfb(xg?Xx&xQOY>>PDtoH1q|2JnZqmVt*A5%M+b=+,]1Oy]8Z]48EdS#nMTkf#My:Sq=CB1AO&x<d$RfCMgkFoc:P:Aa8Csvi,4dIvXHK2Qd?G5U,[RCjpl!7[J>+8t*4%>9M6mhKiyq?am^blQO@Nixi[)x:Kd*Oq|eX@0=)fd1!$h_srF:tTm]:(iXM]fM(nNvov3KJbwsxHn]QtZL<R]o)4u2r8XX^sJn@Dlb%yD(@9s!*K[].NPB7z))&=x.0xn<V==FCGxP$xT;!|Jz,bmHpP%Zm.I1p|rKb1s]Gj1F:AeET%OZm81efrBwRYq<XOj1G8]T_5V%Qzk7_+[sDue#9C9wIXc=16$g@)DB[9x:K%*1P&8(M3>oXA@,8XQA;Gomh)Knt_hpwBA+!XX])_(1.<TA+]DwdzDQ^[kUjV,;&W,ilC2tJIOG|qj8c9q|1&ytp9T$d#Msi?y@m)Wvm,A.3OqipD4pr3:&)togG,),0|NL+gs&>ACj|mE|?BJTL3qPc64xZWmC@Nv6:$:PffYEfc+Ksl5E<28YzRjrwS7r3C<5>qi5S$,M$1E(VEG#gB_Xkpt@9|R,VGYhGt;>8!)IQRE:;|c<d:$O2Q%XTj3u6nuofau?<TIe*RY>_Q3fERf(WSv!kQWLj|)rE7?>>uW1*AHfKSL_Xeo(vT|JO1cj5l+wHVBu!Am#5=|PN6>i(ENK_Mmt+W_5^;4rUK[+479=[;<^MG&tMC@!o.1I*Cn&wOiM4bQOncdV>9:#ve30ZLG((b(8nl_+b%LO;?v$!x@MV:ZPne1zTgrFuhj&>.=r2j+hWIU%l^YfEW!A.wl,?flW4]ds]W+@g^4?*O(!t.Ywt5n_Avf8Bu9J>!ym8kZOuR(@YtXJomX*H|*iQz_@X.Gu9i2HP3d_6E<iuLX(iQBvPqTsK*c>f09em@e?kD=w!X:%YcX*Hr&iP[jom&GJHroUS]@lw9aMvB&Pp!Aezsd)qR^.Cg@+?m+8R5^76Qd;LG1tXl1uu?o9xCLih:>dz19heMCOF(pPs85Eo]VUSBp9U,Fc&,!O?mk)#Oj_YA>SwKcv|+]zT+1>NFg4vP5VI*PwHT0Q4Mw4YkrE;EizYsUBPrlDff#ao+2unQfHkB%]yP!.5Cb*denTeMvxsmJeE8Oy%Gt3v6ZP.vrOm$ht=o!X1eA=VEyiNF&Xffs,[JM%oef%Vfph>OCUp%Cid,dMUV?*FY^zmGi8$,VrCf=J3m$MZ.E<[)th|XT=JJ|jaKJ&.]8w5P@*=g>)Z#AWVbpHr?|m_CkNGlow$VBc82fXkcnjdt*y#]_Egu|oNqmK3Xi1GOQb9+IER^j0tQ):.VK,Z6TXM$%)fj*+by5EnWQDP:@;lb:A>+hJof7OQ?tNXImzc+nX?_IC9E14=HZ1:0A@CL$M:O=I#u&75avbW0*0px_=2..$&IC4*E.C]otW)q034>#Y^L[EiwiROLrELv_rUg1UYp3bjrQePfsN8Tf?zJPFl:ZWKYAPot67p+R1W;UvC4CHe](<(gGT=pTr=.uhcy)%gMNzg;Xkob9tbU44!eq_vMJ]G:Y^SmMx1*1|TKCVHoY9Ytc3kunh&djtPBnviI1J>7p0>lB>4Qte<4&ZCx>3dO=HJ3*wj4kUPZr1j7?mzvp_W)?7)<f>&fdaEkdvQNwNL2UsT9mtH|b,^wmagD.<oz$.>Xv*p<Y10)ia4SfZ,sDtY_5ZYwXGcs6,)]=I+2aqJe.9CP6O5*3rmI*;[ZqYedZR;!@giqByk;!EP.WARPP&f*4:G_=Oo68!%pltV,,plke4xxa(fbimY]LOVfi&Z(%eg.WR?E^[uTiIsU7fJh9y0@;hvZ8@Rt.=4rwpgQQ9lOyk>;Sj<x=.OfS2P,w6Ht5qx#l:peNf|WKjWV%RU$8c+L^rlL*A5%FEgOF%yZ3$wcJGxR$KL53jVckAiHwLh]HM:G4iK<xRY7FYdl%,$8,j0S<wHyy18qvk:Tp63sJVA.D^o33jJW1]0E(YPQw1]y&,1hITQN+s!r1R=8^w+!s4OW4rSAc8U=C^+c;YIT?!ol]S3U2Uy1Ucr4WV>21sjtWagp>BlGMD=W1B;j.+QQMo5|jm*2Hw&EDO;y|qQ6l[:],FV1Q&f+k^T+irb$dQ;3VwE3h1[XF(7Lq%noQ+nwh4z(#qSSl@Ki]]acfZG13D[n#B(3E_Co*:2LOO2.O3wlnzZ^lauI_6R1UZ*3bEYh7lsrFkvl;uaTl24f>=Yt7[oJ1SBa3hJ:x@NDZ0Tvvn,VK$P[%hhArUiH>LcD!9rLKwA1zCqO&0PRng,B9h(W&BfYF,]K<E51boCUShwdp3eigcnIjH^VUH_>0t:<Zu|#4LB&1JQ1RRgnA;SpRV&|DrKA=b$O4b&R7UcPK=S3?6GS|<0+B<[USRWFBz<SrXFy3dva);E%9tSM>[|*q@Xom!]fTtWD5x$=GjMCiZT_KK1q>YPS@C@atHR=pMGFvDov?Yu.m7aGUl6)X_uXQTHbQXuFkd$:y%5)KsnABp1.0>w7Xb^<dQnpHEr#L7Whv^=03S4%*E5??s2^NZCS+rnF>hACc[Zb^+;qY_8J[DiT)UrrRn=+01X.OVOIrr#4!5wAMe#rjnwRsn@ZL%s$MTgzhSbPr#]f)y#A)2[GQ]QOn;Cj^@FQlHp0r|rFBSZ,X7gbUEy(D?HtTOFRxpC78IFaHxfI%5)!>aZ*SS+ivUQvx$DTxMYV(a0Na*ln0uKWeHKgs|dRl@=8k0G^48|CMps[i$wB;1+,o1oFTP#Xpbpb(tG*[?Dh3r#p@rYMCK]?W<tf?$B]KjxmgLQX86Ezn(N!z:GsansgCl8k98SCc4)7kNMD(f#N!adq=.jPSH_OLG52j+M;$GFR9Kq^P=h1BeK8k*97Ck7<(nsXfg!F[L|&]n=)PEKW7.^V%Zl:qVzX5XjSCPfK[d!);M]Hh[$*LDIJF=anw%jQoBhTT*Anm#?v&2IJI>W&qM,e[8#sE_cQ]^=XOC^S^:iwsM2,fBPj[Q0j;C4EBkvvttAUgDYkSM3)vP($AG%JiE|m:t#,LV(y].iNM|=1,jBnxx56rPx!wK(jB#r?hMPkeE,ns1>26A2OuXZ0AJIX.jtz(09;qJ[UJxM&Tx>ZN2wSmFRMTAftI|9iRYi6P#rgs_|pLM6OfuaB]B(JgI8wRF?OO0N(:Du5?!<iG?(_R;>_ejXS1UrGG?uJXX!wU5Ry^0fPv@11)3N@|qqUW3*A&RV(Uf7sZxd2eh8Vu[%E,5U8o<[LZ_|LOW%|&sT|cJ6O(o[[RZO21&WGkA9C6;2tpeqRR@0j[Lhfvn=n[sCl!9d8^pl15)PCn<&0Q4%oCAnNJlPay|IOn+&xP]OTx[&M4O?7+NIuWIcaq3%ldW:361(Mj7Y(+ZFV?K:>1es&#^LH#_+&MN+AU5^(FmeKuDMGaPiB?=|>k,s3uK0$9+;LMc2eGWipioLXImc%=,@;L(UFM9>[u$PDUk?PMYgL[HBnuG]y[GW,aT*Syedcc0)PZrvkod=8Oeo+f%C;2KtF(FLlNwE]<>$5^LT62)d;8ehjMkh(SisQfn_fQ:(Rw9)0Dbr?5gVX340GCq^gQH+iO[Rxw<vreNljLl^>nVf,0x)cU42q&Dut&NRtP1AeAM7$Kx_ULB9Bex1gbQQgjkN34Tq.kh#.4MOqjJ.F86$vTTM*:[bMdJ6_Bbo:kdgbcP@e0r3J1FkcrH*538LVj=rK2eYl*J=va1dDZsn@cu$AujA8K5#e72N>rieMB|k[r!&,&m=7D?=PD>+n[]T<ev9MZGL6duA4|r$5_juzr9L9%Hc2B.7>]jWg%IjgMGJj<MM<hckT_r50YZ$M+2[X@U]oO,>h4UQYXr<b@J<L@2B*rB_NxP^Nd>dYv+opaZyLI5EyuntF<6U[(aWobw9LfsgVh&k#h=7xJ+>?6AA=x,;EjMcshZI6zXI=S@9:t=<8Bwhi)exX[&A4Z>Hc[]kk$RhCASrBWye,W|7I,FvVoGAOWtuH3i5@C=D]GuqRMjZYbUW,ObZ$U>a[tbZpp5%Dj(51NiwF75uJK2m^>vb*Ov;v6xXW7?3OoY9OcG@U!mn@s2P]ok.fw6LIbI=KQ@]08$T(GxtG?]9wh..433#MNBN+hOY&b$_TzP^d<sRTOJZCL8c+y;z,.IQO(:h.>_**!iD7dBLLtR88S&qG@ILu]!?_Wu07a:j6B_C[$Dz4F?#GX@,xB,)OY?IWQ78,I18kgFIYy43)P0RLA1|J_@oRXUQu<dR(j.A!&p2303mzozuCRF^CuZey9IG3=5ZLC=W)c2f+K6*f@!7xy(R*"⟩
theorem paid11 : verify shared band5 33 price11 := by decide +kernel

noncomputable def price12 : Book := ⟨Tab.ofList 0 6 camusNats% 2183 "fHl1Df$uO%vH,VY,i+KvcZ]tISU:q!MfKX!?2I0cFj=?u&Itn8tdqnE9yT=sxtP!*(|nPs4s(8xfI7SF6]WPVjMO(@rLhgxd5qC|tjUDT4eg!xMnH4N%4:U3%7fTL^:][$pUp^JNk=o>*!)VLt:6(0?a15$=J8Gr52E>,2gxxO;v[R8kU|G8EC6jRAE,7[AG=q21%faQZa9e7HuHc3vEf00dc?^[e<(VZ[Ie3C1)V=W!1mGxx,6CW@[&c|[wa9T@[)k8tk3bYd*0tbeA4<|Wj,,1ER9MY+vbLLP=u8dI?&!hi@m:<aY=C@s@XQD<EKsK4wpUEYO=1D3CnV_I0iE2x;$9YFz&6_m.EZ_K+R6un2$)J^T0C[*SOCUh@xhs*SOCUQfrGVuABG|2n?3T.fiJvL51^4WdlYHiAu]]lFkD(d;lBZ?j5v1i2VEy62oJUak!gYWfl!kF*Edk=6Z*kIJk9>fmJ?l4qT@6=aGyJaL_WfsvC&v",
  Tab.ofList 0 2 camusNats% 3673 "JjKaemi0d6vS,EpXKNW9SCELA%_SL5w^:(P[a(t]$cKr9>I_S@w^kgHClEg<:EUihpw+TEb^ekQi?^HQTwbRSGNCs@x@,&q!y4:k3pieO?03>h6@2>G5%D1fPWsBL9.$aS[dqS5vyu6L0oQ,3XwoUKTgK<IrCv|<nz95i1at!@Oa3S)#wZ1Zq+Hra6ttW?K)|5JQ,MR(Du9K;8K9x(AbtzWM,oA3v!,.lMQ&!e@:$G_:;mgLUjJhXh8|9NUPoquwiueNNKgkTAJ71%<%eeTqE|^XifcDnw|*Rz57YfU=(a?b3SNU;:a;M[42w^n5J%QvKq&!*ZO%u)Bx[P@dR%[5jtbA|A_K#sJ#X9th^jDODMRPx>YTIWnybnObt%h_nuH;J^>0tx2DxRX7PKoyCw11VtFIj6B71YMI+,Y0HmdHK+Jrj(MH3kKX^NnUkfs*|;jj=)HxvBJiBXncv?Q:X8dCj^.9PYZIjf#[IcrVb$l1?j0[o:c4$EzUVNJ]ZEbK2f^?(6Rd>CJw94p@w+|rwG%AG1iLw@qUii4&;J.$nFR[95gj38X0lj94GIGzEME_K8!FV[9@E0BB:4f@g,YDJX#mGiacniMH#P89+xFf.fK]v@J,f#15]r5L;**S7]QwZe98LCAVWMA(wycS)*U;>&^>LP:NSBnkwxv$|<5L=5U&ta6cgufHBOQ8cj6LCAVW8[]*wVRNVLL.nWpa5I):i(e0>u|_s+vr!25uimVYLK,+H*UMBIqqgF>inXBC$)8IyBFSV:KDokAFn1zyru!T5NbGCVc=RXkbhuGCs4fkzZqxu^ouuIW[;j@7MbUr&UR9&mSU+0G&@vb|(8h3fe1qYQC1ZiTa|FrPioRTw5BZ%K_,%r$BsG#ec9EzeCN+_HHL|TK]Qeh_7f?QtOFVPBC1B<=A@B&hcJwgt8(|<OL+t:enO;$X&qlj2fOcljU$rZ+v2q3;jP#murN:gCuAXyDqR[xSn1t8qcb73uw^v1Hr3$+%cqL>#?.KQ2DW$C@:,).ZalE,nwFYM_k[b,@+=tDTM2boi;foRRsH;G)T@Q>yT:95,Vh]yqce[CFu*_o*;z5CxhIWLRTG$=]PW.By<)NK(G;q@wJ.6Clgn<eBmGNb(0R;x2,Zk.GdRsE7_%tIoMqkk,=9.4m(Ke^*8P>j6FD$@OiNiK9bX_xpM3*;%SnEzRPZx)E0_IT+noBXmurjwnn3).[uFR)t^lltUREoNWHGW6Vd=c1CQwA?71eFs3;;YjK)=EOqt=I,:fpc1x1]S=!AD?.2e9C?YZ?P%tGfH*FaIoawN*e;X*ms>3(7d<]FB59qlhAg#Zy(;JwA?Kjal0BgS6$Ys.6^RemOd]Mvi>nOM]Bx)^@?:K?iRP^wGQacEMNK7,xr=D"⟩
theorem paid12 : verify shared band5 36 price12 := by decide +kernel

end AggregateFinalWindow.Pass5
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 29000
set_option Elab.async false
noncomputable section
namespace AggregateFinalWindow.Pass6
open A156.C4 A156.RowsClosed.Calendar8.Grid
open AggregateRatesBook AggregateRing.Strong AggregateLate

noncomputable def price10 : Book := ⟨Tab.ofList 0 6 camusNats% 4951 "M=(w(p$DMaiVbnsIzKXVL>vgQE:J9x8Ja|!*Trb6.xN=W3RX#_1Pmu+Chev0jeKQ|KwJx]wQ<W1FD#Z6kZBvxN.oS:]WY?%1*lXL9LCzdevb0&@IARq3J|XZ_W)USHcQ]=qJ$XxS+?k(K!**:in0i][#,MBp,>gg+l_t2oxL>imw<4z#pHK;Rw8>W+vYG8HfH,HdAwiOf7vw!>>.RUSuUo,)uWFh,,B6<IX$vj4?!Phf<zZ8SHtdLRK:CNt]^v;IrQgLiSCK:THjY!USBHdW4R_GS+h<A=]y[@%KuDC1V$#9I#d$_$YdjiOU&VD<M1akWD$Hp%irhF(FRmx(E5ZA$[Q_[$pHmHOOz(_vt&TQ!4aHL!4aHLSEr=SOLHC>!L>M&!Z2A)@&b3I!ef^n!ef^n!ef^n!vc|P$XSJ=bjO+o(RGyh,4E7M<4sEqSDa^i.j(>^::aITQ&$gaUyXh$UplBpUplDD@(3c.tHQnmo2<_INXy8O,EGqZCtzT8?#7gxeMr1Q<4tCEsY%kR4o4U$4O@Qp,7iCBYrjlC1(w;C2wxRoBzL=|25Fv%cQQ55cRDhjDx7Oy)8#2By+),I(U=*x8J2>6uguGa!l6?^4V3WcBOwf0M@mm(Cgn5Qsq>pZI&ZMa2ALO%.>kQYSaa%zftiOX*^<K]l<..b5S.sQrCIR>(YtvjODdFM,VI^%eEeuKG1oVR@$*qaZ*.@g[yQP6LS@Oav9D=$^%%L,PtqETs.sAEUGmN[*ODDKt]>pf.zm+z0<0^ZxbxHgvxgH)]4p1pkU+m&Fmvx4MR[YM]rV1qs|RVqDn!jhmR*.J&TV0I5O?zCDHAu]>qwz3>k<7AX_FGa9Wt6YK]@Nr236MVTf]@;v*L,*7NCtSQ)D?*90[VSqyY^#6,e13ghmd3fEz>hr=tOAQZn9fV:f61D8P@1S6*HPP5kw|+qOZyHOsOqbf(zOpK%3r=6zvwmm&Rc*0u@9U0Z!,&xYmadYm|Hn=JP?^jn95%N!HSjoVAQn4Ans2cXg[Xi[&;kMF(qXz=HZ3*Gv#):]BZ$o&[v!x*$|dy.wh^hf2k3Nk(6_UOJh$.bqv;PVgaXn:r@D:b)Dcwd|rp5x@1**WTY34*&jiL*UBN<QT_!bz9.EG13ZntIdC]4(!S+jdijq(oez+]BHwGp;m,ps4zKufnkLJJ*Z%H@L#kcfI!=JJ*Z%H+DkoHg@]^uGUic*sPf5M,S:4OHD6|P)M;$XgZGsegKMe%tq]?a2oK%j*GI]+8H)PfA60R1Irjil2.BF?]IaD_,Tz#i=[snT6q&K1=8m5E!9s&4MEkX&>hV=ZQ<:>rk!sgI_L,6<_rVD3FR%RUsQTe6[[E[K$$ehqPB|ICD*+KhP!Z?FMKqz^R^>8lPB8S5!fefAGaE$f|=#988cjul[oJ=M@H[fOb1=!Ob1=!Ob1=!Ob1=!Ob1==4GP,?s)Gbu:6!&Ng@9oe*I%gFk4uwnF_hsr,0,J4;G,K9=n(9JP+2|mLbOHhNr|bY,**,KV:htW#xzq<tfG*CO7A8hY=M1U?>s.j21wSF)eZmx=DzNdAR+Q]AR+Q]AR+Q]AR+Q]^>D:kcqrGzHIzG>m2rRRwfbpI6q]#iZ8LGr;Z4Qc5)>P]Ha,2HnaIBnd+@W^M9A0grni;0UImlg3W0XQB4<4$aCSF(:Lc@,&liW4",
  Tab.ofList 0 4 camusNats% 15577 "RIc(E.AH1fwb69I*c8xroudP(5bmg,<A5=2k[[P0FNfJd?.ZF8V<Iwd.=633q)y1bfx#ab]6^CZO5RNJVv_6OaRw>_DSq4GtW)>ZmoS|?*wy4Z@g)M[g+gKlwB+wBu=H)38d^G=ITGq@g,eC?u>2N?BZOR*8jL^Rw&Ze2+jg1OV?ah]vp21JX9V@gr_wcEgmYt$nh(;4m!+Z=rKICj)^din+(n[Rx;=qX11x8^vwK1XMKbeY5PNE,IFaS$<)Hhb^QqLOjji88Dqr;1f.TzgTHyeDZ)@6CGqN=Q]|L_;(,)NXw?%wmwqUMND%*^h+hlhK7CP|?e[XP7%H4HgWp6.hilM=>seL6[HDDp|iisLQKZnX.iZ9L:Ja*)V]7[E3tDCn(o]G;lQ#3Y.o8t.hN(mf42<Eb^b*(2OKJbI4v7mmw]rynsjLGE7*<(7>l(wvSp:S;zsL=7<usNd89.cG7J3S?YmR*m@#e1K7YM|)Z_2?]EmSqivqDZ(sQuA!>C,!jd7!cF)wnh#3J;YN^L3aupi[h.2q@fpl!v=$ADl9o5y8^+8:uVlXXR3aN*lTglUv%a?BjmY^O2Si@jCnJ_Pz;o#5=x<yHt4[jMrIQ0hHC(kT_7kx$d9ipf9&,8OSULXJb4TbUa*18].4<Ah]m_aa8Dmg^VU0bKpFuRSFYbg?v76DL_%h<Ls4Yu0tmm.X>,;+YUcQ2wF.Mt[FS((H62jFiC#F^hCz%92iPh#ZE<K|.<c4hF#pCUxm=xisWIL^]:vh$J.,%ELyG2y?cXt3IS+o@1nhsf$(L7GX@h!wK]XAyf2Sd=o3)C>x^Q2EA!WoO%2ubCrf*Prg,VjyCI_W@@on4.NVJ!Y1,4+xhWmfY0rJGQtM7RrK_On:Ke5)G0&Y,.R+.=7R_3Qqv?E6XAU6]G4P!sPa#zZq#Uad$BJ(IFCU.e)KeXJ+$OT&te|r,JM&nut#;e8Y96c$[6@(ADF(L:4Pw[>i>YTh%%a#EM;tg?ZKf_mwOp_8tNlFh*AI7;>lMz%s31afhr*OmwD%B|^1YvPiK_S;Z.3qNYdrw+V<m88y+A0@(?ii*?A6ll!f4wqvrj9TmhI#5V:^(F9IogHDZaa)dT8.H$:,VY*amMst@3#&P@<rl(>|xagP.<b|@<7|#&Wa*DOSJN+^U;L6s[RC(D!GWyM2CDJmIxtDuf7adBQyE)*VT]X>5Z0YrE#$wn&dE+Qup]lg4TTDY_LE*XVU9[EAMr&K20hN1b,?H85vR65cp=<O^)HD%FHpogNgo@Ex6HG*IbP7F*65sY6jm;.V2!i(exL;&WtmD8cr!G;|5lzmn|mCJzr693r7oNZSbF,Q^8C&bM3<:98QO2s#_(=DHlN,SIj!!joLi?KafJbK^5BtN;nHC*4f7qw!aVwgTuXM@kv|:k?.C,GxJkrFlD+Iemd;F,cCcc&?H$p&N0>mE&gWTQ^&%<pZpD]GD&T^@c];AQ_>T:.C[i.e^mE<2tpm#xi(:,HZI#VvmJ2g]$G+EDxpQ1%YmXUUNB&%m.D?XikX7=E[A@)]Osb,Rq:Wbd$Ja_61%p4kzUAp+OJxj3EzOK[hywlin:DC99C5E8wp#Bu?0jS86sG#JJx:&q]|x3BBaOx%_zIGE94D:#@2B>.JCwi8rUU%Jq3kMj@x+IXGd5l^q.=!YE=6wQ3a:#oXhgNM;>,7lUYVV2K85.__mi&,n&c2&8gsBDs^RtMWAI);iU3FOm&x.#|Ptl@7,pz7j]6tT0oGtsx!1rjfXHw&PIpQT6E=^g5A<L%cs0tXx6zNvlUPZ3Xxk|#80%U?Z*,p2of9RWM[7Air*:^u^T=R5],mS18g51ES#|!.N.=<!#YA[TsUxA(p9^S6l(@1k(441t$GZCQ0<PfLYt*VjmjIw7w7Oi>lnqRK?pnA4FRQSD>,^j7KOq|!Xjw8#!d||o>8fE7_P,NOJ5MYsDulR3CN6r;of|i$!10RFsJye9x=Su?Jv(mOGq9GOA(b&eRVMt%_B0=8>,<rdBiMuM,ynoXD$mV%Vv|Ovqa:[t]6vyoq_G5t*,[b(#DvDtV6es8Dpp|#XKQ+wjY?Jw2sa07Zfgf.y1:Yod*HGrp#WWh5QcwHIUV=[!LS)+XvP$Kj;FOK0wq_N![j<$^97.5[__UC<c*xePt?ipEbpovNfjq4k.3(sXM|9CLW%%^aOb6Uu9sc=vL3D^@#uUf4:A|@+f;b[hIQJ6?qMX2L!9C,^OK:EuI0ULmuOE(4!g0.>EgS#c?zG2jw5L8]+IzAvRa)bm*o|BM&_399qarYQ<?XuC>KqFO;u%i7MAhn.QHC^TRJM]=BU[PMQvi9.o^0>ML?OQKyaRx+wofrA+VT@OS)<QM;qs@K[BW%7)G,)0asRi9fIAIxSi$q:J8cE8$E_!$S::l?DT5GJYG!uFoZ5cX0i5S?n!Zf[D6z1k6S?RY6F;RWQ8DRq%6tPiAoft4%s=k$937A>q*duGO0btD_zcO=+VQcbjxbK=|h,20O6J^&oCgYjaH6]=5VeOTZ&hpqKIiFx*uk2wEsL72Q#X$^yuWr$(*BZ%CR$8IZ30HD[s+9++wNRi1L+KUdj:K]f6<HU#Rtl26%G+^&6Qfk2uQfTcb1qH1c%d==yyewkj<),&$7,$P2]ZL]57Dkc%8*yhe_#y2ADLPaOGvcXw(@!e|([(Zu|6Qk^YGGl5>KVnavVWr;QFX;PPCbkVn$@OU74[^r#(leqD5jUj6co&@$;d#*d]oLuoXRaBx[SMNEF1k5ZCm<_Mio.zQ(9bF[Z.51G22o$^[duSaYpHjQaA*T%W;s[z=lh^%EpAbYnY_y7PI,&A$MsyBDN35M&EEymSIN9m<?LpjrO%_UmndTh=yFTbCS]:hD6t<Pj4wGqD;S<_F3OPFq*T4f]&p?1[W7ZsZ>U!1lu3*Vi6YfQtC>SdN?x.<_D(Ck&PQ^P*N=MqnZC@_VW%r=rvtBoRvkeN+>vIhpxdu^X#_,t#ev)2*:4eZZ$cG8,w*sMqA=06IpOL]PaovN;845nc>JA)HD0#PqKs:#AU5Uy29[f=;GE!2ws,TGBw)5=&j0>J!>:4ft2FbV*<Y]%o@CgKoXVSUIV_K1,yLzg6Y=h8v)wp|Sg,Rhj?&jq*[Y%4r6).onAC0vP9iL+7l)ciqi$B]B|*!FF9Fab^U=PVhe9F+n#W>&CpJagS*g%gefOg<<X^=[0NPUAufB[)USP|@Mufpn(N$)7)D4[C[9!]&WnZyqiC^a(94zlajlWBO,h?X),r|TNWxwfBLy9DxAlZx$#F=ik?jkq+kG>b*ZR0O2vOfBhQZmDSik;d.r4[4<)Czv!+0@#EsHa#7&p2F#mNF?HRj$;OJq[tUH|<>;Y,S1Q*O>L^qsot&7vbW:XUmIXWofH::u5LOP*nnj%YJXKg,XjEv*?tX_d&tmaP<r2dtc4m%IUFlE5TBh[]]z2Kk|3xF6?O2UjQrdVkcC1W;r:efT.K*dh?dSGk1EEqymz#H16MvvmHIc4EQBFF,U?>8ed?644NRhrPDPFKhxs2bX^4rjZBAaB50X,CJ(iC_To0LP03D.r&&%T&aK=eauikasIjqC@+kG*c#H;BM]&c2cQjFm%50A@?ZhaHIr*d4pipUk$=>;^_.dJlEi|p.[km?KP%QMh%UVGQ;Ym8yKZM>)n*4UG]ZY6ke]Y:0LV;_O^Bn|8c*%7vqZd2VAt6<2[DpBi2lieVM0ci!*YcHYQ@_F4Zgfjt+m^vvpsnC*@yrz|P%h1hdR|fld!d5<!3JFJ?3fN)%;l[aQ?_i=8yJn+e$w,s<je>c8LudkWs@,+mZIloN>L6@LC.aT_j3,+JqT;(lFfoUKU1[JeYk!a@h##v!]SRr6;qqa*7Wne^Iz#>#rD?vjHJ=0KLo8o@7>,Y#Mb6RGc,mUGlYpd_Y|:t@Ubg<FHx*>mYnut_m:fBw]Z6e;vYMGm4eNCWsG&G^4C86MvK;0VhU8nLWp;u=zfUYv=NTa3+z@;npYMXP;;pc+]$r3V^8zX6322*nM^78F;B+KdK[v8]Zub7i(kb@in|USc8+e[Daq.d6Pj7h8&rCVH@|dIF^736kHb=Wg9*a9b(86O#V]S>!lhlb<<i%cot!DPvp=^0^7ma0u#3;q>ZW,9n:6(UWwws=sS0FPwa+fve.E!8>1ae6XWY[:=@bSbuzLCxnX0Szt!jznky,#4jqe%PF4$kG98bR^GBcu0+D;M*SNY]f!e_4=AuVDjn!t+6Ki$pR?fPENnzy;5cpJaswjuX>C]VPCMXf?GG>G6U)Jetdv+>pShQ)n,TMVAy)[@TN^O:0DrSgyGkoXnRff!Fj,nV7A0mfke%YE$<ng,(@nkjl063P2)uwpUG$EqyZpe3?^wQwFIk=@?k_r[O?bC[#urWY^seLttb3<6u9_f!#^<$+GCEC%yG0zrYORmV)PX7g=Land+uLgCkyJ%1;Z1Z$r[HmhYH:,xWvbyeg3jwI^_k:Toh7?t5j+ev)^EZ$J(hsqiSsB5.];RV;pn.|8]7rmaGo>vbegn_qk?zfj[v2vG+iaBoD^nm3x2s7TRu##7$xT&g^9ary0^2vYmxjIZ<.%_^Rp7U56xhLyRE+J6)t07?R>aaHa9]#oJjde$AnGVj!JVBL:Y6OIZ6#,(NWZHs+s3*iYXZ%U7v#XvKqChwi9PoLB]MQR0o8tJGy2!LjrnU$tqTyk>y,xxO$Gpww=2lmgxhLyKqLJ)A9JrrvS<6r4uCYOzN+X$FM,Nq]wAY=DZlWM4Lk4vQk0_*O%*^[d*4n.WY^*.K=5kraO$E@PRds!L)@WHmRsE7p[Bf#f8[eT?,=tNA)_lRoav[_(=|nsxp$tL8;s43#YBtBH87)?4fSs8$e%<:bfA;qVEoKO]&!Gn8E,P.S*l;NFp9H$SD6b+UifT$kNee]AT,nRfqNX>W_ifOzk.&z.Wo(DD_^m4*JtL?FpqLU)D(c2K(Lwme0QZl4&tGX3xLVMa#e5sFW|JFJ%^|GBPG&N6tO%?.S()O>w)G!nkxkm7sBKD007y)0vX8LRULn_a_>418Y&>a_82580s=@T6K@zMHm&2vCMw@A6Bpaz<ODx.l_wl8z]Nf#7V(TP|f+FIW62fm]H[.Z,@3,nEderLaN2evwG.)tilRn,O)+g|v5O|e9oH=c(6WUkXQdRBnoTHel(t*z27Xg#cfecVg7tu]sM5FV@bohyGKRvB(mTtBG=oPv9T!*y3V!MT69BWk6cRh;ED1.1Wv_4q;#_P@v1;vXFS8(v_7J#,#_0%G])@CUSD!5!&!SnbJ02=$FYXi,ks*aSkb:+HVvg?zl3C#|gvlnzw8h?bqvOx(piY%s%4iLktEC:A7aTHR(Oly6Jp.M][))tbE*|[:L.rMGBy<=c5HODjRG7446Ky]b;xnI:QBMP]KI7wvuZz)jEd_KGWI:h]0xb<tTqTvRq,?n7F7TZlMt>iC7x:!ze>7,=Ju@!;jiXewnWnzK=nC!QFX0i3TU0I[^MxqFPqPcMqx.m%IE_hqJ.4J4Py3z$VQ5<XGUi!,$3#]c]LN%#630U,Sld,T2DO9r%s1nAD![2+Ym$(zXs3T>Nl3o;Srfk0Hv.OkBst:]]1sjwey51bywqR)|gvz4lK+5#Eewyk#6mS(P[5yW_<HIP]K$vMcd^,&WPI4>M*!N8T_Y?%l,YM7oxoky&cqwwyEaAg3VoWqWNYH?l8,d7U8*y@XK$5?3$TQlS&g%19rCQ)Ev@_^E[VNwW8p$X&EtD%HpHs@q,bwg|8Tz?r,HVCv!H_Yh<[CPZ(f1yVpx(N8eTA0Nectvz+XW|sC1D^pomkGOT:InQhL^a4u5MBs3Y!U;4^$.1?EyNq7>9ymG*kT]HEG6JFegkzu&dcWlcP!InQ=z19fRc;@eZz1JQjumUf=MP,L4aDg#IWJjP]F_9(dD0i*Rg*KYOXvim)pKp#H_siW[ZAd;R;3n)M],!&pV!dD=0q,SoQ&xU+X?rFQJoWP.sysFk(rrxl0EL7^ptJ|ATx?;#flHy6XVG+z?+l&=^9WzWAE#H0|06U^Gl9%A_?f8RQIANOT[SX.Y4QAvPShohzmh:d(_,VF@<hSO%WoyFUGLA,HxZ!Lib5[Zah=b:AOcp5h>?^=yAplOxPnv_VTp,mWe(W>IoKj0D_c<3s8.!Y#%F4:Sen:lsc>Ngz=bQH=hWoSZN8dFmY8mh|1FV)a!+mXkL1bLZC+0K:N#YAleC0Z3Gm69J8tYRpSBO&QT5Hs=^nE908JMsJkjMa@u%F8$k1QV?fUe%6TL9[OkDN$R!Cp$sr23ZqQXB3IIwsqX<IWqcyBwy&Qs,K]sq@A+gJ:Vx.5$+KixSN<6da@HGmo,)V5%ZlU>I;|y>aLHYo^b=!=E9Drv0D$9V+*f@$Kz![G2$&AcF^jIx775=cNMVzpEz._;Ws+Ge(kxCeB5aI;57nUtavL.t_jK.Aei^V9.$]CXS+>SdaSPO>GIJS=3Ttv+<Hv:K9,W^N$4#>(Xy]3a>lMA<d_D1]C(?IOH@b%IKcq+v4odv@C%7#L,f0g@Ri6RryV|V&[zoRY!>!|Xk=u7ae$I8<&;#?LRvj2kgAPHy4_i0&Aj%*cd3N8Ex$g0EjB:uTP64,Z<WoH38|^Qd4=8my:G)cbG[bBB6X#ZrTtp=rS.firkHHcM7J0(96Qw+C6wDMLN?1JvTesfs2HGsDz!Fl:|,?V6)K.$Yvp6w8_j,.X>!,iR;9wf3c=Ko[6Z+zto$:YB1RQ@X4BcB*]nn|>aP9S:_VV2b+eika$ezJLe=cz!xeCkGDD;zu9X+1sLvLaWcsVGsMbciu_rV5KEjFMWa[flqT#Ttp:@0P1a@Ty)2vT?x|kstLO]HdiL#a%A%8@7AnEtKi_wB|mlRwgv&M]Dm^Jx4p;P]SKSNjMv[o4pWe&q1qS&ukpsE[+H[fh2r*.?fLO^?#iQiO_>RC1W6,YEzg9(o)rn(OomL6Z@u_qim;7kdWseA07LC[2i[Y=C)hR^V^jr^%[t*gKo7B1O3iO#3ab,x5g4?p$$>DKojnOl&kWa^tSqLmf=w;3$Fi@[M&mutQjaM<mMbJ91zIvk^=M8x;<wgDvfK,MM$1#ZWRpqFS!]2:F*sPxBXI[,LvK0T+afXGvcl7;e+GXX?;j!T(qRS%AAQ^?J[pp6Sbt.b9BMx8?oxt@9QCoEc^M!uo<jR(2#[hm$9@>TC5kb<hvgvD(0%LmFk)vTlq)vQy5:6kEj+r$U#rQpYTEWb)&rfabJv7,l#xmlCs]n_!Hd]GSppe5]t8#c=62G@);UN1oCjT1cMh6:v8RGU]d&qXFpB2]%&_%jXHHC%i<LD*=N2^#2m[9N9qe]AWoy)PT#H%WSOdX07A*uMqUMunHPN,UStKFRcOm8K]mnvvbq>+zy>@NXi&>I@h>,CM|yHWTR0IvI30Jxjf2uzX$<urXLhr1jUDsxkI33zL2G&_ecWvoWCfh!%ahH8f*m98Fmvi>V$@mW[6zBV:m?6m:Z5:LjxtIhFm;9ii*QpbHlT=E%hh(B_|zKSmD<i1=<)0phl+[<+.0q4E8c5^iC;Nz+f@T1yQCY@xqQ6OzMvba.OXlntJrKA#uk86I<jWRS0YsQyUBPJGO?IaQrsIo5J[81WV[AkDC);L8@D(|#5?r0Qr64O.2..9DpGIbXWI44i9dh0C|LU)%V0L4j57i+BZf;SDOJ2&WRIQ00_esI7QBxQCBx_;HceK&J):6$s3y"⟩
theorem paid10 : verify shared band6 30 price10 := by decide +kernel

noncomputable def price11 : Book := ⟨Tab.ofList 0 6 camusNats% 4951 "M=(w(p$DMaiVbnsIzKXVL>vgQ@7r2RL6c*#3kGgj.xN=W3RX#_1Pmu+Chev0jeKQ|w0tNCuh$,=vVaLC[]oetMjiSuCQ5!0=EcTld3ug6P<J#*]3|4gAU_,9F7n,+nI&;TiWR4u,t|I,s@N<PX)=&qYL8vERuvVt4Bx#qR[a)0I>]3S9N_Zkru@sFdB]M[w5kNYqK|?V>Qf_,q!Z>y32$cdB1Zg8hGTFA+aFcftJHJ(>P(Bg!!zW6msH0o(f:2z49$_Ivxx9w7S|^+ISq#Ne+]=@vgCy>fk9@#]@A%jI#d$_$YdjiOU&VD<M1akW>qnueJfQ^d8;6<%&]*:%0Ra@OrJw_PUPv]:7sdcOf?C8$w|_B$w|_B$z_Jd;31lV,xtlg.!GX;;1.Oi0kzbD0kzbD0kzbD0j>(&PwpYVYYw+V(Z658eC#xOOmcwq%EsnO)KEQN28!AxSR?yuNIi5ENF@BfNF@Bf<4xrt#wT&6#@Mmm(?a:pk0c]|###,V!yTs61a_.8R+ZU3o?WKL(Lf5A#hW&ieC$#D<lLEc@VWya_FDcRk@QrcWbmM]f]E(#fl%,Q95[5M883gQvCzLf++<R5iH13:AwFV$.h<iL$eYe;cDDs)mTAEjvoVSAueW&w!Y$ZhX%oHK$qF+r(:b^GG^^OYwWCDQLF!f*8K6;EYrO,[+[Ai@5S.uOl)y3X0LPv0Z)b%Q9|pXhCI1A,b]Pr9abwOpGZP1Po4s^_Nq6umf,U3SDknL4IG$p2(a2%n0R<hX6)TB#oj^LzPwj50b:>FgA+GGgU[A:ro[lRHmk0phw^mgr95_y=bn.e)oYIWY9A=Vg*EBxG!j1NZ#08,8$Hxvn&[tzwNPG,.NXEQ6:SB83D9#B5W7sU]WPGkEqc>P_PNES%@>le1W|gAf@PiJ;YN?Q;Z#hHrSx<E=(Bn92wAtf%HOsOqbf(zOpK&@wT<m+h>QzH:_vgX&fUiw?E<|bf@g#7euENilx6_AUnZHKs&_Cl0YkurT8sm^Ek[&&CXw[M.*%g7(BnzP#)xrY|_vLv(9Bn5%QWX5y0(sVf$o,)?!gFyelSE<67#(]6G]DurG>%ly*=9A%+^[5vjU@s*6&Mo;Ef>Ikf9;*RrbrmR#q]Wf0XzUj=Iw&+u)P7Rcb@7m_l4JWEV?>T]2hU%i&c>k@91)Z^?f.aZYSoCFOR1DrSDR7ZvpxDFZ]ngL7;C7t)kC9Cx6Vdu3[|e&LhTx+(md*P0*XU&nowx4^GR8iyH(X:nBYXEt]E&)Ns..V*Xe)Cf[<U=!TIMfUqZ$7yZYD<[LfkV0m8gR*O&2epOPI66q1.Ur=V2^&0D$gfZIk1.X%J_V#31DD$|vlX=%Qm0bo)WTyMbL4N%h4588:XwYTucZ?YsCr1F2fF:^wD|[P.,Kfqxrxah]DfOG2ua4w]%,gR#$jJI!$jJI!$jJI!$jJIUCNb,Xlq=AnOG!+ySa<cL43GYj[+7g_j%.Zg7VIqCQk7vNVe;Z5=x?RplF_g!_iwfg^J3TY@YZk%=C7QH=Jh^v!lJo=!GdJ]NB4<@9_13^XJ^MrN;=;WN;=;WN;=;WN;=;WN7P#2$262FsKtN^^PD_<#9<&W>6[A0uv=oF#9>7Ts>:J#B6OfhaH!RSG82s)kh[s2X&@]oXvHzp:W6peP4HeL&*6@u*jiGIx!xi1",
  Tab.ofList 0 4 camusNats% 15497 "H1P3.373glX6^Deq!X$jUIm<8LE8L_!4JxnL#A=hJe00BpI1;d9^GU6y;R$gV3f+g+#7*hchwi_&:8w@PEGW^(HLNeP#R|aiQ8iOWWqzTE.MDkcQ87|xVi4WhSxq5X)Sw?x8UJHj@!#n=B|95LNi<BVD7DIlDvkuaDa?$skEe1Lfxj:kX|]_8[lY9+raKTUi|(^l&cKpazc57b#eJsPcrAlfKH[FRBaxKkVNIxLD8YfVhm![t:2MfmKDJ*GWrvbeLNS@p%R4^upQBlq([b*Uj?RKrb@?c4R=yeU5BaUXeG0sA%H0js2fj3B0TUrBQk&18C(dt6qU$r;:^vcxBF;qqEnW0KDJcA6a8CrHqW77jN<3T6mR)iuo|<BvH9CLqgac[Ehs=:X0&(.HqAe[4;Pz+ErLA|b.N5hd%mD,b*Uo,q()kLPpj4dM8G1KRi.I|+)EnRm|Uh&#6ew@2eobaK@gH_q6]!:WfgLjw>x6<X<ZW7m<ItrE;*v8hd#,e?z&BFvO|u#t@@WWwv8KqChi4gX+4J1_CY@u,Yki.M+t(E98C:dTzyjOa6l%bnI)@AN]y[XG=.Qok@70Nx1HPuH;iOHC*O[vFSdZ#@OryhEh8b*cEOQ7dR+lNT>>t|)^P&om_HHl&Y%WGq7GanwE^Uq9LB;njzCu[ZmC!P^z5=?HmzwVxwOBSx@^a<X<;Rf9=baxhr1CXapV,Ig$Ljb4!s<6]mABk[>K=5X9|RTCz]jWaNHrJsdH(1c[P_l*D;;dRMP>js_%eL_54mxvO_:,*N<?43A|5yxqNLNC4rx4K7lcm_9qEH2hkk=_mhRaX0ux^oAN6dt;j_(eSukr>]5>qg75*wW0BoEj&CU0p;L|r7<s_Q$SYtWrJ|mxZ+eB%LP^[zE%9?Oq$KgkC|<bnIoTL+.JT,!qYPfsxw*ksBnRmEC8C<V&Rv@kk#NmrDwO[X##2MKG#S:|O7i_X#n93hpG80mkbaxOd(34v0PBqtH4@oK#&.aA[TH5&T;yzWv?hieqm07QtRjx24HMAoF;08ZpZAID$75tmWFVY&^Zy1>6OtvU<(#V>wfIrh2Wcv)RT%mLHp5!Pb.cJ=xz*YIN3oCwx=:!t94<r6vfW9E^gdB:h%tj+,,J0z>RX1tkMRINYO,|1[Z3%f^Ui=)YPsN0i;1,Vg]N.];M&(8x+UtEHA&v$BR@Ff6R4o##TMdzc+n<N@BUQ*%?NgcS3X7lc8NI>)woTn%|Ic=K)44!@3^;Tw+l(9$r^S+Asd8=(u[=pGqnwp[v5&mL>G1.!_]!W2xPb@[969^aa_5yE1?n[5BDAiuSlv4m@Mg3tRm!r0b$O<]QgfPBMNAKUMO;6(O:_;&KUQor*F7|(O8|Ko4P=,(gGSmX42r.+<tsUB>HnNh=)xQfNS%<=Vk9jSuJ=wWi8Viw])CpI)2mj,c1Sw&8VOuP?6GfDn#VH=mq9xQwAJjT:wnWHHX$t!DSO3f+ct$>VfwBIbrzi7NXos*LYX?!Y0OeE0UO3jzB+GH0o:yii*Mi.@UbS>s2GO]G1d!LTfDvkHUA*(]$IKU6=CN%Yi96x+u@ga#+QkS,qnD9,s]neu_UlYS=lV+2ibw:wI)[r=zgan$P@=xl%aL$S(DA]#jiV)<VdpG:32C=wGybvgHinTP(D8qEd!aGuZrylaQrq)fD8::nt!Fv&3NsU6^?,.V<+6b$7:NcumlCGNaRz6?]kWTEW<iCN_u<a!N17v@66B]AFdkihWmvE,9HgdFSfQhK+Ku02lp[!81p*Ezg0qX&kXC*^LhjAKCQ]^myGR<gFDJ3UPch<x%QU[Nsin;Z.HV%|;^lN@TDr9L9cq$e5zFgIn;+W!p<;P%5t[bjMUwfPjg(9PCW*$Ir%82ka$_wY:S=!=y.bILOuCgU_hf+VPTl.91j4BBUt<0,$OgIEOk3wNNSwtgvL*1|WktB6?y3Tv_MSdz:gS2<Zu6@93#(0CyH2F)4@!)R4<UO=fx5IBK*$1aXM?h:2TDM|v|9GSKmnX@yV>5Th2F.eFCqxNl1Top8QFLx1UiHCHB>wx?tbwOULH&Ae6cuM$fl,71<+ntWxQhfh<g.Wr6UTy<wET9]G%TZX:tm$IY$jO,uZF=7R$?^;P(_)TzU3#Y[V_FuZK@N_%E9me.cM4(oUZILxI28Y$?Oj:r;9cR|xCP3yv,#Ryx$;c1N:gIc@t;(V,v_R1RF=U)aIZXd#SCar4w]b^lnTnIvnH1Bq?UZa*9m:^X9Vi%]SE(ffUcr=$;#hds9n8+sYH2:G_=b&>MzSw@VeB]d%a8,+1q[Y*!$?WE2QMA+amgg!1x8W)vM9:?!I^vFW%;3zd^U*ZktP[%;*r_F,D,!j&KMRH=l4b=n>71EQKoY$$jrpPlj&Fk!sC<FEZ=?%]D<2*VZ@N3.SSd4=;TA2LkOdUxYwZI^o%(;<elkdb,yZg%F4a)H:Ip2Zr:v13uGHCUS|5ANFuT:oM=YV)]99,mWl=qab@UcifH|yFmKWTxnP3EX=jy)9I6XHMxfl<nQC)Vdbo_ZY1Fd[Ya5>fjawHMx6MrwB][IYN)vy?HCkWtLVNtNwx9K?UXrCaXHs&M[<9@=LK_=X@nnt7P(*>vmC9o7M0BZz5?fur_u#p#etSi2syJY5RxewaJ%_crMwoiW46y^oKTTXCD]N:&[I]SK7B:;@VGUat#9[x|5_c1X=+f8tTt2>0Y,m)fguBy;;x@q[D<VIR8k3r[lXq96.ZySr0.<r6?B]^2_qazj8j.&@MhN*KL]Nh_,!l|9v87HvBH&VQkmafuhS%aKoNH3.jE3Ry5xm=W]&|y!??#>vBC.fX>&p2q!7!cBCBmk,0)TCl$2^0wJN9ekl6_7@_Ld9Ktk)2=:u5CLG83Us8SPnB+A81Nx)x:+qdk6|6VQ8.M<U]*@r.nEZyR7l5LL+Qr]8i=nBt$eLz.z2Q^z@&[rEBg*7_UPZ&&!.;A]|=ipRg;LVWiX5OF|AsLTGodikWbm3rz>nVKh@fbL#LSJ&Uq:ZePQwo<W1H]G)g+Msa+)<:ugeBBIR95!K?A#H]DvluV#9mwTLYV*QS<J0xF#d*3kSTEl72y%.wqfyx9rKyi$puuXlN(;qKung?c,vrB[xfa+66n0!px[%8SxBC(eR$Li1Imk_bhoD$ArAv7R@2mNdEb^WbN@uTkVYdfrqdaV%A#CMy<hk>^o!;viiirBx1e!%s.hB*;FCCiZpxiekZ1ysgrI9B^>j!,FtBDH#qt!c%Lx@Ca=;N?Jry#pf8;Z!a0U2]rQ.uOKxEU^1wrnQ$fQXW@_;2zY*taea.3S5Ylw+rG1dy#Rq3K%MZa6hC#z.H;DsqH|U)tAAFy_mUClj01o6jeq!j9JqQd*=U4i0,)xaC+.i5]U78SJV95h]C|IwFY&B0^2rffx3oHdk<hy;A0Q2<Q^&EzsosG:V22)OU)zk)|d7[18RXGkrt6)D%$;uGCRyewoW!q^jUU&6Np.5I@:RdEQ6eQIkJjJL9v+:$G@e&9Me*.+2WJFZq=9Z2^a0@E.xN<kYL3wCUoB7@KJYF#y3vj3o%H$EGlr>)ZjF_rZ;=[_@V&pA2N]wNtIMqyLzX;q=>mU&;2Q3&+2?3m_M]8dCe%Xaw4r0^,Bhnz3<z^nuE@^9V]R,3D>w:*0W7E>r6BA]g!93^t_OYUxdH=*^Z[[C(,ewoiE0M#=9HqSY5pk##tzqev^Hh[Y,%S:o_[7n?[1r;C0NWi5tDd(A],%FN7v;q<X]L2^zzr5XtQ)ygmv>B2+KYp1ipH|)U!y)kvESoiyir:iEmfZG*q]z(YS9e!ysy4|DlS;L6Dp7b.htyc&|cAA6zx9b0Z3TN^G>!j;i>kn;SIQ:1p$?RmJ*k=?#2W+1r@D2RNE<2JW(|5UrqWTxP5cf%3.46#85tL5S4#848)SY4^0U4v&k)Js$EMIpr_[:yL],=oN!e#c,^_vn3[hXADiHoE1db|!Xce^0y[elqU2_SmJT3IxXh0tQx:w2vywn)i(lc*ms_W7I4L#XUD:n>iVC@=[$TyPDn]#*4jn?f)V?UX2xwjW+KNAWa?&tQ(hRhD3lS4$e>#Wg0@Q4[:HCCT;vpH+Cv:(zQ$IRM%(%]0H?sYWF@7j@I;PDkFV$XZr[76(!_8c2pJ7BUBMaKYarJ0G<Ns^5:TvrA[qxWowH)t0IFLs#_<EHe&_wVNp6Iq[2995AzBv3=_bW[7C%O8;pdjm^x:rtmb1M@FkB5;rciX^OZ]FU4C63[bE$B&BAT;jALFk7ZTSG&UIm(A_XQw6_qES*R1lEn(pV%FNl58)OwEV3ihq7?Get#4:aMCH)Y!_Hv)n%L=5d@1;0fx[)revi85fc6g6e>cK,4?,Xpm?PgX&h_Jnf[AXk]rExkZhLgC!JHAnYhAXPue>Xh]FIZbq+&Tre>IgBCn5GRXda=^D?ZZrR^9^a3up?Faq^KQMKuCCN=vu[RC+Cg8FX6s#txB+KjL2xLjsM&OMCcaiRcfViFD$]Zle>N:v3#dm_^LFN.Ig<!J$P_rFDZT+nM%9KRhD?bt?|,slDJS|U#O#SFj;f3MFrl$jTy%woBLPvk<2#8lqXU4grU@HsP)$PJdO^Pn#P|vJ9QT3tJ&|Vy;*?c93s1ndmj15KE<u88^Bd3]dGD;XBL%74EsSd8WO%9J)m&UvFEi(=:o3K$5i1SXl)2QL,^o26[!A(0!^O!R=AQ8LmZ)9qChxRMFu=@]FfRMo8rF^xoVvWJuP=ouHkLUy,yUm99z>7d=SRaqN.2(J<qs)u?GiEy7*;$WJzP)R[<m]qFvODqTAP,iZQr8xvX_4,m[5(6vd?mcv!^>hO5V[QC&;ekb.eBj2[G]Bz=Gk38N2@d3|j5CM5|Jx7Em;:D9A&je;S)DKgi3wZ.B^C5yvTIEqg$ZIQP1WmZS@@kDkN3Kj|E9!k,:YZli)fp=Uh9PL*S9&)l9MaX;.PceXjpZmI&pEc^gTAEcpkl1z<5f^sA#@Ux[oLaZ#XXd=C?W5nXdo_8brpR_*uzm#PDKiB8Pf1@wcdAFkj6o^puW*zDm2z:Fm*1frUldUx=HiTD15)F41B,J7+fz+)CJbWzEQv&VoTjm#f#2HzirFPK,9^YwC@0n?0pQ05p$I(?q^,ocDcKo;_;r*c@5|N=7oCPy_)ze%NJlS@YZ,MMDJ%Cl!IAq8,#S6T#Y3%Ql&Fdx*;p1eViA&:[Qx]SDC=WR^yxa&WjT%*la4mo>HCJPxjr]a=mkX:wY3t<666#?C$|r@*!J1^>]]8,s!VTPCep+D?L]tpK4QYhtTu9CC^gW0^FvEEc8BZ0[2:a,1x*bfIx>=#f0y>D:A(#FXmk^=^xl*Os*[I)jT_6)!#o#1Z%,|bS;BW=scsj;v#zcPXDX:DurIAFmH*5Jt_1cU5g)OlfyI<50jxAO4wkQy.o(.X^7U5hmwjyJkE>]<Jbpm|eg!|yd5FQO!NQU%x^p;<]S#PLeNr^6&4,]8Kj&31y,]fecI85B^,trCy:(J[4f=xZPI,WY,VI*2rmdWv=pJ@;dwUvL&1VO*tE#xI&4,xVnSp1(]te*shMD<JE(N3DE0KXrr2DZFVrt&pj%(arOf8.*0TpO2JU3q2xSXY6Swn6W1%:?S=PA:#ch*3:dCtk#w:5;VNWeW&VV>TE3apBRwt>QrImkFNb.UG^?0ibRp+(2V,h$w^b)VD4v$kg=)+m7|n#OE>J^Jp*G=!9nP!Hc^(,I<fcATX2s(<DX;ZPk2)YtNS5i:q<hQ2N:ey2GRF>]#A[>iusVZMV?l$xPj)Dk<20e+mir:(gFV[C@nlD8kCWUT&*UMhR?sHGFM?=.Q)K5@1N,f;o%5R]$qZve8y>kL^,49%SD>)Tx1OYrj0H7u>E=3Eyz?r#p&)ygroe2M95]vNx0iUG>&mIUO^*irY2r_I;9JSqf:n7$3s(r8,tnm+nl6a(Kwn3;l.jOxcwi?37b2MwEAs[>4Jey=IHEA^Ki8Q=0ggReBH%3LULN(.=$dQ]pAYoj[9]hUL:5i8s_8CJzX^L08a>]S,*G9q76D:d0*inIZO85V>iV[=o9C?aIvHW5&LG<od|,h*(+X^EggCSQ!;=nq#qC5Wf1Ky[EJh^UXedYT>+eIQ3JWK@NqR[$],Wh&mvp<:P)O0t_|2$QJ%g4BrWGa1carGQtu2gQx[m]7!uS*.g)vef*M><mj7W]?nqOToKSq?lv]]7!US.uAMW,[O+V]4hE<I@A;uQsBp!I2DGVd<K+8uF%BJAdblcpu&!GVv<6398<>TFl[,g7L[o34(R!u_<UydR=cE2..;Q]%!a.tieC&OF^3P=f(|zK>xVtBF2B7wJ0(6)rv8JW&|+)#H7bMD:C|S=JDLX*J9quIiDimU#m|ri^Q7iKB$3j&?da_Cnl^Ip^K)ck&R]law+dU;<p=djJX=wc(ld=|W)C@5gtFr;]&sKIVa6c!cQKb9083M:blaJr:a&2<L^H?_$I5%FCD@.aU[Xe>LhNqcBCgtyYQh^1D=Ps$,L2)CI+i<?fR0&imI+]^Kg.NEod$P:8FJbU7XE#rs3I(uu7Z0#,O3zBYfz2a3uPU%&QzlXTTwvt.2zL+S&.CQv+dmqwjp@!jg;p4Qju%y.i!a2q^=S<8g!Og%Pfq)<4TFyhxQ,hVgwQu5tGu9lJVJQsF4_gdc8jb^*48tavXkF9?XY%ravfKWMJEn>:>#c@wa^A=q3n;bRE3t%For8Vh|Vl1x,PCAx;$P0UL2t7HJ$#H+^[!u<9j(g]D*>iIq<=J.=t(v>b7OA^.LuJp&OEU.8VX9M*T|o0ubvWFecyhG<4MxBo(9xR9j+(.5+P+V#TGFTr(ugxjE.H7,GJ:KtB&TG8wWr|4*CN):%1+XW<B+qTR6B|6ZV?iP[#puasIwjwn6OH+wq$[?pwtw@.FF>hi,87$SFXd#2LeJs>i8)<Tu;YzhTPre<vm[fvN]CG@!&DgLTbe%[zn^S]rt3zClaK[shuasj7MBd2=0i=D&NWNBJiOMnM@1[=9:YMCYG%yQg;PwkkAnC[]Qg9bUOQ^%S8=bc*J7IV|$]H0u9vg|Xv?i.>Q%4#Csb>GW@25.%=EHGQxNJ7c4&q4Al?o+NPz%]:=f(PJ?pav0G#@j#KqKBvu>&O@mWk;>os4kFbU22[v&H=sD$l<Bs;Z*2cPu#g]g(^z!,;c|xW_nhL5D[+pzv[I[tFI&@pZGbCJ.H9dBk4tS2+[S]cd!W<h],M)+&j&9SnIL[]:9UI@0BUtpFg+<Da=UcqM07BL^U@gQw3hJ%%G:qJCS!v>9Ex@JI+e<$dTlXBx[e__JH:eQ?#swT0DHcKOJ>j*SF$=xfV!cTf&j,E*+Is3iGYq;N)mL+:3kdp|Cm.&0G]T5ZFAWiHc+Crg_#%n>gaFdynY_v3FM8:v*Fgb?Y0F#VoFC1L(a$=Bt_+5iE%d>jRoN%bFhCb$496vDVYv;QuCXn:7wEYoTwl?<7RcRk<4B+n_PjuxvWt*xK1BCu@HBR3UbCtO1j:<$H7WjD$.JP(+1h!0RW=FWQrMN+hV,XaWyV^SScYUNlQ.#k$uER|[lm|w7^dL>!m]CK8aBEPc6M]Wde7ME;s<211Dv?@daGmUTmjTBy_Co9xHjiQ*0q7UMAD!$=RW^,G%TfM+Z6GI*c8+L^NH42|1@a(L_>%#kx#lyp;84TZ(smh8N]&sI(KO*Bf6F|k+hM_*[mLL.:,o9K$WPEQslcX.j%OJXSo6o3,99Jp4ZSlz:WmkN^^>6%_sZpm8ZTq$Pwz3o!9*780>UK<4rKMhX!Lw:bsj(B[da>hZM@b]VNFQVmMGUH[&u8p2.Iqc>nRXmQur:Uk8MjoSh9)Wy*S|>$iWL=Dl<wuX_*J81R+w+6iqPl$^@VM55TL#WgnFXcsx,$hqY(6J^qo@eZP&$Zv$9prx]S%;qoXW*rRBX)ubsr&v$5+2HJccGJt:VyZ9h)LxsUAzk%q_vA5jwbIUYD(JZcBiG$jXQd2A4kd8)zWTop!LW?Q#x>YvNP!UOm]av_3UqT;VmbD5Yp^KimNhze5ks^]%dSUGbIdAc>J+n+J;kg3c!Oznm+]R0b:_O()Qt<Zm*lW;SPF8;#P)K3Qv9SBs%TgzUgj#]TYTDE|p0T3x2]dlG+<dW%APc*mjiL8FsgXAzbc_:)VdMq?CXIeRht1jzOt0IMo"⟩
theorem paid11 : verify shared band6 33 price11 := by decide +kernel

noncomputable def price12 : Book := ⟨Tab.ofList 0 6 camusNats% 2183 "fHl1Df$uO%vH,VY,i+KvcZ]tISU:q!MfKX!?2I0cFj=?u&Itn8tdqnE9yT=sxtP!*(|nPs4s(8xfI7SF6]WPVjMO(@rLhgxd5qC|tjUDT4eg!xMnH4N%4:U3%7fTL^:][$pUp^JNk=o>*!)VLt:6(0?a15$=J8Gr52E>,2gxxO;v[R8kU|G8EC6jRAE,7[AG=q21%faQZa9e7HuHc3vEf00dc?^[e<(VZ[Ie3C1)V=W!1mGxx,6CW@[&c|[wa9T@[)k8tk3bYd*0tbeA4<|Wj,,1ER9MY+vbLLP=u8dI?&!hi@m:<aY=C@s@XQD<EKsK4wpUEYO=1D3CnV_I0iE2x;$9YFz&6_m.EZ_K+R6un2$)J^T0C[*SOCUh@xhs*SOCUQfrGVuABG|2n?3T.fiJvL51^4WdlYHiAu]]lFkD(d;lBZ?j5v1i2VEy62oJUak!gYWfl!kF*Edk=6Z*kIJk9>fmJ?l4qT@6=aGyJaL_WfsvC&v",
  Tab.ofList 0 2 camusNats% 3673 "H7snemhuVvvKsv@S=N5,.If|zAbv,fo<^(Dm3Wi8jx#244<PKjrdzwDxM[u=!#u>d%RPoN2LA%;EOKVUme+HT;NUa|8c3ss>OYjV2LgyhTzR4XF<2EoXtn!Mrb8m**Ed;GM5n.5>7lZ5KJTU3QOlRH)*aP2ul?a(LOG]5P(V6:Rx6ySUR&*WpY_%Ph)|wb[fUw!BRpyrT2xb,IiSDCU<0V6+*:_GvuexK*Zc7dqpyqPqqiU<bo[K>?:?*pvqmK^Ry6OTGK*#UsN7&Kw,JxxnyFqp!#b|3nAx?H2qd#K@Wl.hStr%Afm3$+^,Cck1EFve=2<zvv&2zYJ1RM#^JM%ypZ7A?e:RYX?Do2Np^4>px:Dl1AC20!mac(?nqzp:pS?WKewD&@fYd?,8+lDd*;aEuW9c4nM2q?It:]_d2#2?Hk&]qxvt[6]uCy3,x=?zRH;chB1Kt5(5yB:jh0>U>u1P%SrTi(L605;FXr:ZTlEn,Q3+hYPZKf_=Z>wryPW+OZe8X#7M5(7OxrELjF>2d[xfs.%N,rUry#eAWBRp7&.<ngJfWMsR3=SHO6ZAnY]gDx|xckqLwF$NOLC3zD48iz*e*b)n_P5%WvXy0hY%tatXjWMTLJzt#cmmQT<&mtMv!iDsBRk,B7Z@=iXCgurux(_ycnbPoM.,4$J:LIzEYPaeS,^lwrhs3QK@PdJPZC!|5Mu0NkBr,U7=suiu[ZIbBRk,B7Z7UpkWDVjLMVqNdD>=Wd8o2KX?41nxi,13KDzt3KRXW.=NTvRc1n9SJqRYUf6lbb.3dd(eTrW%_mDA0qO+uZd$J2lqRU+VvdLIuSQt7:vx8[VC5qMbf%Ykg3];P<.Q6yS5vRxdHthJ:UX>MS4(Q,.KT_gdxR1Mgq%+zFk_LHKoZw;OVtn.1@P@Kb,Qqtecmj.np8sMVDeTohw^S8GeEnWChu@EKZz]xcc]STb^MK73owBNRN#LP_R;aC;CD]HTcBIAue4bayHb+@|t:^soYS$u*:a5.UA3jC0wJ)[.a<9fBg[ov^PJ;2l51KH%vq1l(pRd<ColC&Yto,iCoVNuWMI:t1xic?;Hp6L:vVe4FoF=?teu!#8WOs;R,95z@7FL_!icRU=PY^&Ig:$wl9#K+BMC,rxUmA>xRR)y]r$F^T+ns.%LNJ3v6y&d7PAB5?J0=>Dm[kp+vHe95+a]=l$^D%|=C@D]1$^34dC9&_=O1m]qfqG!l:dsjrFdz=Qj));X)gY3nhPMIH,.f!d>)_|EGSY0k$hh28m)JCuattcN=LiGTG1?7S#WS@;GsBUQZj.AZy,.4LQAy|<xK:Bp4*59m]f9sw+5^Lxc#ol5,ilSCYR(@=@K0oFF7|4ubWdu;4omPx>UTDu!T,Gy:qJ?"⟩
theorem paid12 : verify shared band6 36 price12 := by decide +kernel

end AggregateFinalWindow.Pass6
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
noncomputable section
namespace AggregateFinalWindow
open A156.C4 A156.RowsClosed.Calendar8
open AggregateRatesBook AggregateRing AggregateRing.Strong AggregateMoment AggregateOffers
open AggregateCurve (along)

noncomputable def choose0 : Nat → Book
  | 30 => Pass0.price10
  | 33 => Pass0.price11
  | _ => Pass0.price12

theorem applied0 {j : Nat} (hj : j ∈ finalDates) :
    verify AggregateLate.shared band0 j (choose0 j) := by
  simp only [finalDates,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl
  · exact Pass0.paid10
  · exact Pass0.paid11
  · exact Pass0.paid12

noncomputable def choose1 : Nat → Book
  | 30 => Pass1.price10
  | 33 => Pass1.price11
  | _ => Pass1.price12

theorem applied1 {j : Nat} (hj : j ∈ finalDates) :
    verify AggregateLate.shared band1 j (choose1 j) := by
  simp only [finalDates,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl
  · exact Pass1.paid10
  · exact Pass1.paid11
  · exact Pass1.paid12

noncomputable def choose2 : Nat → Book
  | 30 => Pass2.price10
  | 33 => Pass2.price11
  | _ => Pass2.price12

theorem applied2 {j : Nat} (hj : j ∈ finalDates) :
    verify AggregateLate.shared band2 j (choose2 j) := by
  simp only [finalDates,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl
  · exact Pass2.paid10
  · exact Pass2.paid11
  · exact Pass2.paid12

noncomputable def choose3 : Nat → Book
  | 30 => Pass3.price10
  | 33 => Pass3.price11
  | _ => Pass3.price12

theorem applied3 {j : Nat} (hj : j ∈ finalDates) :
    verify AggregateLate.shared band3 j (choose3 j) := by
  simp only [finalDates,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl
  · exact Pass3.paid10
  · exact Pass3.paid11
  · exact Pass3.paid12

noncomputable def choose4 : Nat → Book
  | 30 => Pass4.price10
  | 33 => Pass4.price11
  | _ => Pass4.price12

theorem applied4 {j : Nat} (hj : j ∈ finalDates) :
    verify AggregateLate.shared band4 j (choose4 j) := by
  simp only [finalDates,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl
  · exact Pass4.paid10
  · exact Pass4.paid11
  · exact Pass4.paid12

noncomputable def choose5 : Nat → Book
  | 30 => Pass5.price10
  | 33 => Pass5.price11
  | _ => Pass5.price12

theorem applied5 {j : Nat} (hj : j ∈ finalDates) :
    verify AggregateLate.shared band5 j (choose5 j) := by
  simp only [finalDates,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl
  · exact Pass5.paid10
  · exact Pass5.paid11
  · exact Pass5.paid12

noncomputable def choose6 : Nat → Book
  | 30 => Pass6.price10
  | 33 => Pass6.price11
  | _ => Pass6.price12

theorem applied6 {j : Nat} (hj : j ∈ finalDates) :
    verify AggregateLate.shared band6 j (choose6 j) := by
  simp only [finalDates,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl
  · exact Pass6.paid10
  · exact Pass6.paid11
  · exact Pass6.paid12

noncomputable def fixed : Nat → Nat → Book
  | 0 => choose0
  | 10 => choose1
  | 17 => choose2
  | 28 => choose3
  | 40 => choose4
  | 54 => choose5
  | _ => choose6

theorem bank {d : Plan} {j : Nat} (hd : d ∈ scheme) (hj : j ∈ finalDates) :
    d.band.start+d.band.len ≤ 80 ∧
    verify AggregateLate.shared d.band j (fixed d.band.start j) := by
  simp only [scheme,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide, applied0 hj⟩
  · exact ⟨by decide, applied1 hj⟩
  · exact ⟨by decide, applied2 hj⟩
  · exact ⟨by decide, applied3 hj⟩
  · exact ⟨by decide, applied4 hj⟩
  · exact ⟨by decide, applied5 hj⟩
  · exact ⟨by decide, applied6 hj⟩

theorem finished (hl : AggregateLate.Valid AggregateLate.shared)
    {d : Plan} {j : Nat} (hd : d ∈ scheme) (hj : j ∈ finalDates) :
    let f := fixed d.band.start j
    Proper (tariff f d.band) ∧
    (∀ u : Owner, Sufficient d.band (kind (width u) j) j (tariff f d.band)) ∧
    AggregateModel.DebtFits d.band j (along f.prior d.band) := by
  have h := bank hd hj
  exact ⟨regular _ _, fun u => tariffs hl hj h.1 h.2 (width u), resets hl hj h.1 h.2⟩

end AggregateFinalWindow
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

noncomputable section
namespace AggregateGeometry
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowGeom
open AggregateRatesBook AggregateOffers AggregateMoment
open AggregateModel (penalty DebtFits)
open AggregateCurve (along along_pos along_le)

/-- Only primitive geometric quantities are cached. The table has no
ownership, sampling, word or calendar state, and contains no cost bounds. -/
structure Slice where
  left : Nat
  size : Nat
  far : Nat
  both : Nat
  deep : Nat

noncomputable def Slice.narrow (s : Slice) (q : Nat) := lane 37000 s.far (q-s.left)
noncomputable def Slice.broad (s : Slice) (q : Nat) := lane 37000 s.both (q-s.left)
noncomputable def Slice.residual (s : Slice) (q : Nat) := lane 1281280 s.deep (q-s.left)

noncomputable def Slice.price (s : Slice) (q : Nat) :=
  mkCertifiedPriceBook q (s.narrow q) (s.broad q) (s.residual q) deeperContPack

noncomputable def source (l n span X : Nat) :=
  (List.range n).map fun i => (Nat.add l i, lane span X i)

noncomputable def joint (l n A B : Nat) :=
  (List.range n).map fun i => (Nat.add l i, lane 37000 A i, lane 37000 B i)

noncomputable def Slice.hi (s : Slice) := s.left+s.size-1
noncomputable def Slice.first (s : Slice) :=
  checkWideFalseBatch s.hi wideLatePack (source s.left s.size 37000 s.far)
noncomputable def Slice.second (s : Slice) :=
  checkWideTrueBatch s.hi wideLatePack (joint s.left s.size s.far s.both)
noncomputable def Slice.third (s : Slice) :=
  checkDeepBatch s.hi (source s.left s.size 1281280 s.deep)

structure Pinned : Prop where
  wide : packWideLate = some wideLatePack
  deep : packDeeperCont = some deeperContPack

structure Matches (q : Nat) (f : CertifiedPriceBook) : Prop where
  equal : f.q = q
  prior : ∀ e, f.getWide e q false = widePenalty e q q false
  fee : ∀ j hs h v m,
    f.feesClean j hs h v m = A156.RowsClosed.WindowSound4.feesClean j q hs h v m

theorem mem_source {l n q : Nat} (w X : Nat) (hl : l ≤ q) (hn : q < l+n) :
    (q,lane w X (q-l)) ∈ source l n w X := by
  apply List.mem_map.mpr
  refine ⟨q-l,List.mem_range.mpr (by omega),?_⟩
  exact Prod.ext (Nat.add_sub_of_le hl) rfl

theorem mem_joint {l n q : Nat} (A B : Nat) (hl : l ≤ q) (hn : q < l+n) :
    (q,lane 37000 A (q-l),lane 37000 B (q-l)) ∈ joint l n A B := by
  apply List.mem_map.mpr
  refine ⟨q-l,List.mem_range.mpr (by omega),?_⟩
  exact Prod.ext (Nat.add_sub_of_le hl) rfl

theorem compare (hp : Pinned) (s : Slice) (hm : s.hi ≤ 79)
    (h₁ : s.first) (h₂ : s.second) (h₃ : s.third)
    {q : Nat} (hmin : 5 ≤ q) (hl : s.left ≤ q) (hn : q < s.left+s.size) :
    Matches q (s.price q) := by
  have hq : q ≤ s.hi := by unfold Slice.hi; omega
  have hlo : 2 ≤ q := by omega
  have hhi := Nat.le_trans hq hm
  have hf := checkWideFalseBatch_mem hlo hq hm (mem_source 37000 s.far hl hn) h₁
  have ht := checkWideTrueBatch_mem hlo hq hm (mem_joint s.far s.both hl hn) h₂
  have hd := checkDeepBatch_mem hq hm (mem_source 1281280 s.deep hl hn) h₃
  refine ⟨rfl,?_,?_⟩
  · exact fun e => CertifiedPriceBook.getWide_eq (dP := s.residual q) (dcPack := deeperContPack)
      hlo hhi hp.wide hf ht e q false
  · exact CertifiedPriceBook.feesClean_eq hlo hhi hp.wide hp.deep hf ht hd

noncomputable def charges (f : CertifiedPriceBook) (j : Nat) : BillAt := fun p d a head =>
  bindN (fmax 2 (Nat.sub f.q d)) fun m =>
  bindN (hFromSlot m a) fun h =>
    f.feesClean j (hitTab.get p) h head m

theorem faithful_charges {q : Nat} {f : CertifiedPriceBook} (hf : Matches q f) (j : Nat) :
    faithful q j (charges f j) := by
  intro p _ _ d _ a _ v
  unfold charges
  rw [bindN_eq,bindN_eq, fmax_eq, hf.equal,hf.fee]
  rfl

noncomputable def priorCheck (x j : Nat) (f : Book) (t : CertifiedPriceBook) :=
  AggregateCurve.check f.prior x (if Nat.beq j 0 then 0 else t.getWide (Nat.sub j 1) t.q false)

theorem priorCheck_ok {k j : Nat} {f : Book} {t : CertifiedPriceBook} {b : Band}
    (ht : Matches (max 5 k) t) (hc : priorCheck (max 5 k-b.shift) j f t) :
    penalty j (max 5 k) ≤ along f.prior b (b.atPoint k) := by
  unfold priorCheck at hc
  rw [ht.equal, ht.prior] at hc
  unfold penalty prior
  by_cases hj : j = 0
  · rw [if_pos hj]
    rw [if_pos (by rw [hj]; rfl)] at hc
    have h := along_le hc
    rw [amt_zero] at h
    exact h
  rw [if_neg hj]
  rw [if_neg (by intro h; exact hj (Nat.eq_of_beq_eq_true h))] at hc
  exact along_le hc

end AggregateGeometry
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000

noncomputable section
namespace AggregateGeometry
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open AggregateRatesBook AggregateOffers AggregateMoment
open AggregateModel (DebtFits)
open AggregateCurve (along along_pos)

abbrev Geometry := Nat → CertifiedPriceBook

noncomputable def Correct (l n : Nat) (D : Geometry) : Prop :=
  ∀ q, 5 ≤ q → l ≤ q → q < l+n → Matches q (D q)

theorem matrix (hp : Pinned) (s : Slice) (hm : s.hi ≤ 79)
    (h₁ : s.first) (h₂ : s.second) (h₃ : s.third) : Correct s.left s.size s.price :=
  fun _ => compare hp s hm h₁ h₂ h₃

noncomputable def join (m : Nat) (A B : Geometry) : Geometry :=
  fun q => if Nat.blt q m then A q else B q

theorem union {l m n : Nat} {A B : Geometry} (ha : Correct l m A) (hb : Correct (l+m) n B) :
    Correct l (m+n) (join (l+m) A B) := by
  intro q hq hl hn
  unfold join
  split
  · rename_i hx
    exact ha _ hq hl (Nat.blt_eq.mp hx)
  · rename_i hx
    have : ¬ q < l+m := fun h => hx (Nat.blt_eq.mpr h)
    exact hb _ hq (by omega) (by omega)

noncomputable def Captures (b : Band) (D : Geometry) : Prop :=
  ∀ k ∈ b.indices, Matches (max 5 k) (D (max 5 k))

theorem covers {l n : Nat} {D : Geometry} (b : Band)
    (h : Correct l n D) (hl : l ≤ max 5 b.start) (hn : max 6 (b.start+b.len) ≤ l+n) :
    Captures b D := by
  intro k hk
  have := Band.limits hk
  exact h _ (Nat.le_max_left ..) (by omega) (by omega)

noncomputable def byLoss (x j d : Nat) (f : Book) (F : BillAt) : Bool :=
  (List.range 52).all fun p =>
    let hs := hitTab.get p
    if canUse j hs then
      (List.range 11).all fun a =>
        let test := fun v => buy x (F p d a v) (f.entries (slot p v) d a hs.length)
        test false && (if seesHead hs then test true else true)
    else true

theorem recover {x j : Nat} {f : Book} {F : BillAt}
    (h : ∀ d, d < 5 → byLoss x j d f F) : approved x j f F := by
  apply List.all_eq_true.mpr
  intro p hp
  dsimp only
  split
  · rename_i hu
    apply List.all_eq_true.mpr
    intro d hd
    have hs := List.all_eq_true.mp (h d (List.mem_range.mp hd)) p hp
    dsimp only at hs
    rwa [if_pos hu] at hs
  rfl

noncomputable def check (D : Geometry) (b : Band) (j : Nat) (f : Book) (d : Nat) :=
  b.indices.all fun k =>
    bindN (max 5 k) fun q =>
    bindN (Nat.sub q b.shift) fun x =>
      byLoss x j d f (charges (D q) j)

noncomputable def cleared (D : Geometry) (b : Band) (j : Nat) (f : Book) :=
  b.indices.all fun k =>
    bindN (max 5 k) fun q =>
    bindN (Nat.sub q b.shift) fun x =>
      priorCheck x j f (D q)

theorem quoted {b : Band} {D : Geometry} {j : Nat} {f : Book} (hm : Captures b D)
    (h : ∀ d, d < 5 → check D b j f d) (hc : cleared D b j f) :
    Proper (f.tariff b) ∧ (∀ u : Owner, Sufficient b (kind (width u) j) j (f.tariff b)) ∧
    DebtFits b j (along f.prior b) := by
  refine ⟨proper _ _,?_, along_pos .., ?_⟩
  · intro u
    apply AggregateRatesBook.sufficient
    intro k hk
    refine ⟨_,faithful_charges (hm k hk) j,recover ?_⟩
    intro d hd
    have hs := List.all_eq_true.mp (h d hd) k hk
    rw [bindN_eq,bindN_eq] at hs
    exact hs
  · intro k hk
    have hs := List.all_eq_true.mp hc k hk
    rw [bindN_eq,bindN_eq] at hs
    exact priorCheck_ok (hm k hk) hs

end AggregateGeometry
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29900
noncomputable section
namespace AggregateGeometry
open A156.RowsClosed.Calendar8.Grid

/-- Witnesses for a rectangle of the shared primitive price field. Each
convolution base is built once, independently of the sampling variables.
Any result returned by these generators still has to pass all three
definitional checks in matrix. -/
noncomputable def span (l n : Nat) := (List.range n).map (fun i => Nat.add l i)

noncomputable def farField (l n : Nat) :=
  let fb := buildFarBase (l+n-1)
  let c := splitChunk 200 7 (mkMasks 200 7) wideLatePack
  let z := Nat.sub (Nat.shiftLeft 1 200) 1
  packListCheckedFast 37000 ((span l n).map fun q =>
    (packListCheckedFast 200 (wideFalseEntriesWith (fb.retarget q) c z q)).getD 0)

noncomputable def deepField (l n : Nat) :=
  let db := buildDeepBase (l+n-1)
  packListCheckedFast 1281280 ((span l n).map fun q =>
    (packListCheckedFast 208 (deepEntriesWith (db.retarget q) q)).getD 0)

noncomputable def twoField (l n X : Nat) :=
  let tc := buildTwoBase (l+n-1)
  let c := splitChunk 200 7 (mkMasks 200 7) wideLatePack
  let z := Nat.sub (Nat.shiftLeft 1 200) 1
  packListCheckedFast 37000 ((List.range n).map fun i =>
    bindN (Nat.add l i) fun q =>
    (packListCheckedFast 200 (wideTrueEntriesWith (tc.retarget q) c z q (lane 37000 X i))).getD 0)

end AggregateGeometry
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

noncomputable section
namespace AggregateGeometry.Side
open A156.RowsClosed.Calendar8.Grid

abbrev Triple := Nat × Nat × Nat
noncomputable def actual (tb : TwoContext) (late : Tab Nat) (mask : Nat) (t : Triple) :=
  let q := t.1
  let tc := tb.retarget q
  let wfChunk := splitChunk 200 4 (mkMasks 200 4) t.2.1
  fun (e dm : Nat) =>
    let m := fmax 2 (Nat.sub q dm)
    let zF := getChunkAux 200 mask 4 wfChunk (Nat.add (Nat.mul 5 e) dm)
    match Nat.blt e 28 with
    | true =>
      let z2 := fmin zF (tc.wide384Fast e m)
      tc.twosideMinFast e m z2
    | false => fmin zF (getWideLate late mask e m true)

noncomputable def expected (t : Triple) (e dm : Nat) :=
  lane 200 t.2.2 (Nat.add (Nat.mul 5 e) dm)

/-- Index by the cutoff date. Each comparison reuses the same convolution
base over every sample parameter, loss class and date in the strip. -/
noncomputable def strip (hi : Nat) (ts : List Triple) (es : List Nat) : Bool :=
  let tb := buildTwoBase hi
  let lc := splitChunk 200 7 (mkMasks 200 7) wideLatePack
  bindN (Nat.sub (Nat.shiftLeft 1 200) 1) fun mask =>
  ts.all fun t =>
    let v := actual tb lc mask t
    es.all fun e => (List.range 5).all fun d =>
      Nat.beq (v e d) (expected t e d)

noncomputable def shape (ts : List Triple) :=
  ts.all fun t =>
    packListCheckedFast 200 ((List.range 37).flatMap fun e =>
      (List.range 5).map (expected t e)) == some t.2.2

theorem append {hi : Nat} {ts : List Triple} {a b : List Nat}
    (ha : strip hi ts a) (hb : strip hi ts b) : strip hi ts (a++b) := by
  unfold strip at *
  rw [bindN_eq] at *
  apply List.all_eq_true.mpr
  intro t ht
  dsimp only
  rw [List.all_append]
  rw [Bool.and_eq_true]
  exact ⟨List.all_eq_true.mp ha _ ht,List.all_eq_true.mp hb _ ht⟩

theorem recover {hi : Nat} {ts : List Triple} {es : List Nat}
    (hs : strip hi ts es) (he : es = List.range 37) (hp : shape ts) :
    checkWideTrueBatch hi wideLatePack ts := by
  subst es
  unfold strip at hs
  rw [bindN_eq] at hs
  unfold checkWideTrueBatch
  rw [bindN_eq]
  apply List.all_eq_true.mpr
  intro t ht
  have hh := List.all_eq_true.mp hs t ht
  have eq : wideTrueEntriesWith ((buildTwoBase hi).retarget t.1)
      (splitChunk 200 7 (mkMasks 200 7) wideLatePack) (Nat.sub (Nat.shiftLeft 1 200) 1)
      t.1 t.2.1 = ((List.range 37).flatMap fun e => (List.range 5).map (expected t e)) := by
    apply congrArg List.flatten
    apply List.map_congr_left
    intro e he
    apply List.map_congr_left
    intro d hd
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hh e he) d hd)
  rw [eq]
  exact List.all_eq_true.mp hp t ht
end AggregateGeometry.Side
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

noncomputable section
namespace AggregateGeometry.Far
open A156.RowsClosed.Calendar8.Grid

abbrev Pairing := Nat × Nat
noncomputable def actual (tb : FarContext) (late : Tab Nat) (mask : Nat) (t : Pairing) :=
  let q := t.1
  let tc := tb.retarget q
  fun (e dm : Nat) =>
    let m := fmax 2 (Nat.sub q dm)
    match Nat.blt e 28 with
    | true => tc.farMinFast e m (tc.wide256Fast e m)
    | false => getWideLate late mask e m false

noncomputable def expected (t : Pairing) (e dm : Nat) :=
  lane 200 t.2 (Nat.add (Nat.mul 5 e) dm)

/-- Index by the cutoff date. Each comparison reuses the same convolution
base over every sample parameter, loss class and date in the strip. -/
noncomputable def strip (hi : Nat) (ts : List Pairing) (es : List Nat) : Bool :=
  let tb := buildFarBase hi
  let lc := splitChunk 200 7 (mkMasks 200 7) wideLatePack
  bindN (Nat.sub (Nat.shiftLeft 1 200) 1) fun mask =>
  ts.all fun t =>
    let v := actual tb lc mask t
    es.all fun e => (List.range 5).all fun d =>
      Nat.beq (v e d) (expected t e d)

noncomputable def shape (ts : List Pairing) :=
  ts.all fun t =>
    packListCheckedFast 200 ((List.range 37).flatMap fun e =>
      (List.range 5).map (expected t e)) == some t.2

theorem append {hi : Nat} {ts : List Pairing} {a b : List Nat}
    (ha : strip hi ts a) (hb : strip hi ts b) : strip hi ts (a++b) := by
  unfold strip at *
  rw [bindN_eq] at *
  apply List.all_eq_true.mpr
  intro t ht
  dsimp only
  rw [List.all_append]
  rw [Bool.and_eq_true]
  exact ⟨List.all_eq_true.mp ha _ ht,List.all_eq_true.mp hb _ ht⟩

theorem recover {hi : Nat} {ts : List Pairing} {es : List Nat}
    (hs : strip hi ts es) (he : es = List.range 37) (hp : shape ts) :
    checkWideFalseBatch hi wideLatePack ts := by
  subst es
  unfold strip at hs
  rw [bindN_eq] at hs
  unfold checkWideFalseBatch
  rw [bindN_eq]
  apply List.all_eq_true.mpr
  intro t ht
  have hh := List.all_eq_true.mp hs t ht
  have eq : wideFalseEntriesWith ((buildFarBase hi).retarget t.1)
      (splitChunk 200 7 (mkMasks 200 7) wideLatePack) (Nat.sub (Nat.shiftLeft 1 200) 1)
      t.1 = ((List.range 37).flatMap fun e => (List.range 5).map (expected t e)) := by
    apply congrArg List.flatten
    apply List.map_congr_left
    intro e he
    apply List.map_congr_left
    intro d hd
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hh e he) d hd)
  rw [eq]
  exact List.all_eq_true.mp hp t ht
end AggregateGeometry.Far
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 21000
noncomputable section
namespace AggregateDemand
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowGeom A156.RowsClosed.BridgeStrip
open A156.RowsClosed.WindowSound4
open A156.RowsClosed.Calendar8.Fast.Pack
open AggregateRatesBook AggregateOffers AggregateMoment

/-- A shared wide field and a lazily evaluated family of four deep prices.
The local state is (date, remaining population, hot count). -/
structure Field where
  q : Nat
  hi : Nat
  broad : CertifiedPriceBook

noncomputable def field (q hi wF wT : Nat) : Field :=
  ⟨q,hi,mkCertifiedPriceBook q wF wT 0 deeperContPack⟩

structure ProperField (D : Field) : Prop where
  le : D.q ≤ D.hi
  hi : D.hi ≤ 79
  exactQ : D.broad.q = D.q
  wide : ∀ e m t, D.broad.getWide e m t = widePenalty e D.q m t
  last : ∀ e h m, 28 ≤ e → D.broad.getComp e h m = fastComponentsClean e D.q h m

theorem last_eq {q wF wT : Nat} (hd : packDeeperCont = some deeperContPack)
    (e h m : Nat) (he28 : 28 ≤ e) :
    (mkCertifiedPriceBook q wF wT 0 deeperContPack).getComp e h m = fastComponentsClean e q h m := by
  unfold CertifiedPriceBook.getComp mkCertifiedPriceBook
  rw [bindN_eq, bindN_eq]; dsimp only
  rw [fmin_eq]
  unfold fastComponentsClean
  simp only [he28, ↓reduceIte, fdivCeil_eq]
  by_cases he37 : e ≥ 37
  · simp only [he37, ↓reduceIte]
  simp only [he37, ↓reduceIte]
  by_cases he36 : e ≥ 36
  · simp only [he36, ↓reduceIte]; rfl
  simp only [he36, ↓reduceIte]
  have huvx : (if e < 35 ∧ 2 ≤ m ∧ m ≤ 79 then
      getDeeperCont (splitChunk 200 7 (mkMasks 200 7) deeperContPack) (Nat.sub (Nat.shiftLeft 1 200) 1) e m
      else deeperContFast e m) = deeperCont e m := by
    split
    · next hc => exact getDeeperCont_eq hd (by omega) hc.1 hc.2.1 hc.2.2
    · exact deeperContFast_eq e m
  rw [huvx, divCeil_Q384_eq]
  generalize deeperCont e m = uvx
  rcases uvx with ⟨u, v, x⟩; rfl

noncomputable def Field.values (D : Field) (e h m : Nat) :=
  bindN m fun m =>
  bindN (fmin m h) fun h =>
  bindN e fun e =>
    (buildDeepContext D.q).quad e m h (mkPinCache m h)

theorem values_eq {D : Field} (hd : ProperField D) {e : Nat} (he : e < 28) (h m : Nat) :
    D.values e h m =
      [(fastDeeperResiduals e D.q (min m h) m 6).1 + (fastDeeperResiduals e D.q (min m h) m 6).2.1,
       (fastDeeperResiduals e D.q (min m h) m 6).2.2,
       fastDeeperNoncentral e D.q (min m h) m 0,fastDeeperNoncentral e D.q (min m h) m 1] := by
  unfold Field.values
  rw [bindN_eq,bindN_eq,bindN_eq,fmin_eq]
  exact DeepContext.quad_eq (Nat.le_trans hd.le hd.hi) he (Nat.min_le_left _ _)

noncomputable def Field.getComp (D : Field) (e h m : Nat) : Nat × Nat × Nat × Nat × Nat :=
  if e ≥ 28 then D.broad.getComp e h m else
    let h' := fmin m h
    let xs := D.values e h m
    let a := fdivCeil (Nat.mul (Nat.add m (Nat.mul 3 h')) Q192) 2040
    let p44 := deeperPins m h' [4,4]
    let rem := fmin (xs.getD 0 0) (D.broad.getWide e m false)
    (a, fdivCeil p44 2, Nat.add p44 (deeperPins m h' [4,8]), rem, Nat.add rem (xs.getD 1 0))

theorem get0 (a b c d : Nat) : [a,b,c,d].getD 0 0 = a := rfl
theorem get1 (a b c d : Nat) : [a,b,c,d].getD 1 0 = b := rfl
theorem get2 (a b c d : Nat) : [a,b,c,d].getD 2 0 = c := rfl
theorem get3 (a b c d : Nat) : [a,b,c,d].getD 3 0 = d := rfl

theorem comp_eq {D : Field} (hd : ProperField D) (e h m : Nat) :
    D.getComp e h m = fastComponentsClean e D.q h m := by
  unfold Field.getComp
  split
  · exact hd.last _ _ _ (by assumption)
  next he =>
    have he37 : ¬ e ≥ 37 := by omega
    rw [values_eq hd (show e < 28 by omega),hd.wide]
    dsimp only
    rw [get0,get1,fmin_eq,fmin_eq,fdivCeil_eq,fdivCeil_eq]
    unfold fastComponentsClean
    simp only [he37,he,↓reduceIte,fastWidePenalty_eq]
    generalize fastDeeperResiduals e D.q (min m h) m 6 = res
    rcases res with ⟨r,u,v⟩
    rfl

noncomputable def Field.getAlt (D : Field) (e h m mode : Nat) :=
  if e < 28 then
    let xs := D.values e h m
    if mode = 0 then xs.getD 2 0 else if mode = 1 then xs.getD 3 0
    else Nat.add (xs.getD 0 0) (xs.getD 1 0)
  else fastDeeperNoncentral e D.q h m mode

theorem alt_eq {D : Field} (hd : ProperField D) (e h m mode : Nat) :
    D.getAlt e h m mode = fastDeeperNoncentral e D.q h m mode := by
  unfold Field.getAlt
  split
  · next he =>
    rw [values_eq hd he]
    dsimp only
    rw [get0,get1,get2,get3]
    have hmh : min h m = min m h := Nat.min_comm _ _
    by_cases hz : mode = 0
    · subst mode
      simp only [↓reduceIte]
      unfold fastDeeperNoncentral
      rw [hmh,show min (min m h) m = min m h by omega]
    by_cases ho : mode = 1
    · subst mode
      simp only [hz,↓reduceIte]
      unfold fastDeeperNoncentral
      rw [hmh,show min (min m h) m = min m h by omega]
    simp only [hz,ho,↓reduceIte]
    unfold fastDeeperNoncentral
    simp only [hmh,show ¬ mode < 2 by omega,hz,ho,↓reduceIte]
    generalize fastDeeperResiduals e D.q (min m h) m 6 = res
    rcases res with ⟨r,u,v⟩
    rfl
  · rfl

end AggregateDemand
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 21000
noncomputable section
namespace AggregateDemand
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowGeom A156.RowsClosed.BridgeStrip
open A156.RowsClosed.WindowSound4
open A156.RowsClosed.Calendar8.Fast.Pack
open AggregateRatesBook AggregateOffers AggregateMoment

noncomputable def Field.singletonBill (pb : Field) (e h m mode r : Nat) (fine : Bool) :
    SingletonBill :=
  let v := pb.getComp e h m
  let c := pinPrices e m (fmin m h)
  let all := pb.broad.wideSplit e m mode
  let x := v.2.2.2.2
  let choose := fine && decide (e ≤ 27)
  let alt := if choose then pb.getAlt e h m mode else 0
  let keep := choose && decide (h < m ∧ r ≤ 1 ∧ alt ≤ fmin x all * 2)
  let deep := if keep then alt else fmin (if choose then fmin x alt else x) all
  let rem := if fine then deep else fmin v.2.2.2.1 all
  ⟨immOne mode v.1, immTwo mode v.2.1 + cTwo fine mode v.2.2.1 c,
    cThree fine mode c, rem, deep, keep⟩

noncomputable def Field.singleFees (pb : Field) (e h m mode r : Nat) (fine : Bool) :
    List Line :=
  let b := pb.singletonBill e h m mode r fine
  if decide (pb.broad.wideSplit e m mode ≤ b.total ∧ h = m ∧ e ≤ 27 ∧ 17 ≤ pb.q) then
    [⟨-1, 2, 0, pb.broad.wideSplit e m mode, pb.broad.wideSplit e m mode⟩]
  else b.lines

noncomputable def Field.perWindow (pb : Field) (e m h mode : Nat) : Charges :=
  let v := pb.getComp e h m
  ⟨jointImmediate mode v.1 v.2.1, v.2.2.1, v.2.2.2.1, pb.broad.reverseWide e m mode⟩

noncomputable def Field.feesClean (pb : Field) (j : Nat) (hits : List Hit)
    (h : Nat) (head : Bool) (m : Nat) : List Line :=
  match hits with
  | [] => [⟨0, 0, 0, Q192, 0⟩]
  | [hit] =>
    let e := hit.date j
    pb.singleFees e (fmin h m) m hit.mode hit.offset (refinePair e hit.free head)
  | x :: y :: zs =>
    manyFees ((x :: y :: zs).map fun t => pb.perWindow (t.date j) m (fmin h m) t.mode)


theorem fee_eq {D : Field} (hd : ProperField D)
    (j : Nat) (hits : List Hit) (h : Nat) (head : Bool) (m : Nat) :
    D.feesClean j hits h head m = A156.RowsClosed.WindowSound4.feesClean j D.q hits h head m := by
  rw [← fastFeesClean_eq]
  have hws : ∀ e m mode, D.broad.wideSplit e m mode = fastWideSplit e D.q m mode := by
    intro e m mode; unfold CertifiedPriceBook.wideSplit fastWideSplit
    rw [fdivCeil_eq, hd.wide, hd.wide, fastWidePenalty_eq]; rfl
  have hrw : ∀ e m mode, D.broad.reverseWide e m mode = fastReverseWide e D.q m mode := by
    intro e m mode; unfold CertifiedPriceBook.reverseWide fastReverseWide
    rw [fdivCeil_eq, hd.wide, hd.wide, fastWidePenalty_eq]; rfl
  have hsb : ∀ e h m mode r fine,
      D.singletonBill e h m mode r fine =
        fastSingletonBill e D.q h m mode r fine := by
    intro e h m mode r fine
    unfold Field.singletonBill fastSingletonBill
    simp only [comp_eq hd, hws, fmin_eq]
    cases hc : (fine && decide (e ≤ 27))
    · simp
    · simp only [↓reduceIte, alt_eq hd]
  have hsf : ∀ e h m mode r fine,
      D.singleFees e h m mode r fine =
        fastSingleFees e D.q h m mode r fine := by
    intro e h m mode r fine
    unfold Field.singleFees fastSingleFees fastFallback
    simp only [hsb, hws]
  have hpw : ∀ e m h mode,
      D.perWindow e m h mode = fastPerWindow e D.q m h mode := by
    intro e m h mode; unfold Field.perWindow fastPerWindow; simp only [comp_eq hd, hrw]
  cases hits with
  | nil => rfl
  | cons a as =>
    cases as with
    | nil =>
      unfold Field.feesClean fastFeesClean
      rw [fmin_eq]; exact hsf _ _ _ _ _ _
    | cons b bs =>
      unfold Field.feesClean fastFeesClean fastChargesFor
      dsimp only
      apply congrArg manyFees
      apply List.map_congr_left; intro t _
      rw [fmin_eq]; exact hpw _ _ _ _

end AggregateDemand
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

noncomputable section
namespace AggregateDemand
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowGeom
open AggregateRatesBook AggregateOffers AggregateMoment
open AggregateModel (penalty DebtFits)
open AggregateCurve (along along_pos along_le)

open AggregateGeometry (source joint Pinned mem_source mem_joint)

/-- Only the two broad competitors need materialized data. -/
structure Slice where
  left : Nat
  size : Nat
  far : Nat
  both : Nat

noncomputable def Slice.narrow (s : Slice) (q : Nat) := lane 37000 s.far (q-s.left)
noncomputable def Slice.broad (s : Slice) (q : Nat) := lane 37000 s.both (q-s.left)
noncomputable def Slice.hi (s : Slice) := s.left+s.size-1
noncomputable def Slice.price (s : Slice) (q : Nat) := field q s.hi (s.narrow q) (s.broad q)

noncomputable def Slice.first (s : Slice) :=
  checkWideFalseBatch s.hi wideLatePack (source s.left s.size 37000 s.far)
noncomputable def Slice.second (s : Slice) :=
  checkWideTrueBatch s.hi wideLatePack (joint s.left s.size s.far s.both)

structure Matches (q : Nat) (D : Field) : Prop where
  equal : D.q = q
  prior : ∀ e, D.broad.getWide e q false = widePenalty e q q false
  fee : ∀ j hs h v m,
    D.feesClean j hs h v m = A156.RowsClosed.WindowSound4.feesClean j q hs h v m

theorem compare (hp : Pinned) (s : Slice) (hm : s.hi ≤ 79)
    (h₁ : s.first) (h₂ : s.second)
    {q : Nat} (hmin : 5 ≤ q) (hl : s.left ≤ q) (hn : q < s.left+s.size) :
    Matches q (s.price q) := by
  have hq : q ≤ s.hi := by unfold Slice.hi; omega
  have hlo : 2 ≤ q := by omega
  have hhi := Nat.le_trans hq hm
  have hf := checkWideFalseBatch_mem hlo hq hm (mem_source 37000 s.far hl hn) h₁
  have ht := checkWideTrueBatch_mem hlo hq hm (mem_joint s.far s.both hl hn) h₂
  have hw := CertifiedPriceBook.getWide_eq (dP := 0) (dcPack := deeperContPack)
      hlo hhi hp.wide hf ht
  have hd : ProperField (s.price q) := ⟨hq,hm,rfl,hw,last_eq hp.deep⟩
  exact ⟨rfl,fun e => hw e q false,fee_eq hd⟩

noncomputable def charges (f : Field) (j : Nat) : BillAt := fun p d a head =>
  bindN (fmax 2 (Nat.sub f.q d)) fun m =>
  bindN (hFromSlot m a) fun h =>
    f.feesClean j (hitTab.get p) h head m

theorem faithful_charges {q : Nat} {f : Field} (hf : Matches q f) (j : Nat) :
    faithful q j (charges f j) := by
  intro p _ _ d _ a _ v
  unfold charges
  rw [bindN_eq,bindN_eq, fmax_eq, hf.equal,hf.fee]
  rfl

noncomputable def priorCheck (x j : Nat) (f : Book) (t : Field) :=
  AggregateCurve.check f.prior x (if Nat.beq j 0 then 0 else t.broad.getWide (Nat.sub j 1) t.q false)

theorem priorCheck_ok {k j : Nat} {f : Book} {t : Field} {b : Band}
    (ht : Matches (max 5 k) t) (hc : priorCheck (max 5 k-b.shift) j f t) :
    penalty j (max 5 k) ≤ along f.prior b (b.atPoint k) := by
  unfold priorCheck at hc
  rw [ht.equal, ht.prior] at hc
  unfold penalty prior
  by_cases hj : j = 0
  · rw [if_pos hj]
    rw [if_pos (by rw [hj]; rfl)] at hc
    have h := along_le hc
    rw [amt_zero] at h
    exact h
  rw [if_neg hj]
  rw [if_neg (by intro h; exact hj (Nat.eq_of_beq_eq_true h))] at hc
  exact along_le hc

abbrev Geometry := Nat → Field

noncomputable def Correct (l n : Nat) (D : Geometry) : Prop :=
  ∀ q, 5 ≤ q → l ≤ q → q < l+n → Matches q (D q)

theorem matrix (hp : Pinned) (s : Slice) (hm : s.hi ≤ 79)
    (h₁ : s.first) (h₂ : s.second) : Correct s.left s.size s.price :=
  fun _ => compare hp s hm h₁ h₂

noncomputable def join (m : Nat) (A B : Geometry) : Geometry :=
  fun q => if Nat.blt q m then A q else B q

theorem union {l m n : Nat} {A B : Geometry} (ha : Correct l m A) (hb : Correct (l+m) n B) :
    Correct l (m+n) (join (l+m) A B) := by
  intro q hq hl hn
  unfold join
  split
  · rename_i hx
    exact ha _ hq hl (Nat.blt_eq.mp hx)
  · rename_i hx
    have : ¬ q < l+m := fun h => hx (Nat.blt_eq.mpr h)
    exact hb _ hq (by omega) (by omega)

noncomputable def Captures (b : Band) (D : Geometry) : Prop :=
  ∀ k ∈ b.indices, Matches (max 5 k) (D (max 5 k))

theorem covers {l n : Nat} {D : Geometry} (b : Band)
    (h : Correct l n D) (hl : l ≤ max 5 b.start) (hn : max 6 (b.start+b.len) ≤ l+n) :
    Captures b D := by
  intro k hk
  have := Band.limits hk
  exact h _ (Nat.le_max_left ..) (by omega) (by omega)

open AggregateGeometry (byLoss recover)

noncomputable def region (D : Geometry) (b : Band) (j : Nat) (f : Book) (d : Nat) (qs : List Nat) :=
  qs.all fun k =>
    bindN (max 5 k) fun q =>
    bindN (Nat.sub q b.shift) fun x =>
      byLoss x j d f (charges (D q) j)

theorem append {D : Geometry} {b : Band} {j d : Nat} {f : Book} {xs ys : List Nat}
    (ha : region D b j f d xs) (hb : region D b j f d ys) :
    region D b j f d (xs++ys) := by
  unfold region at *
  rw [List.all_append,ha,hb]
  rfl

noncomputable def check (D : Geometry) (b : Band) (j : Nat) (f : Book) (d : Nat) :=
  b.indices.all fun k =>
    bindN (max 5 k) fun q =>
    bindN (Nat.sub q b.shift) fun x =>
      byLoss x j d f (charges (D q) j)

theorem full {D : Geometry} {b : Band} {j d : Nat} {f : Book} {xs : List Nat}
    (h : region D b j f d xs) (hx : xs = b.indices) :
    check D b j f d := by
  subst xs
  exact h

noncomputable def cleared (D : Geometry) (b : Band) (j : Nat) (f : Book) :=
  b.indices.all fun k =>
    bindN (max 5 k) fun q =>
    bindN (Nat.sub q b.shift) fun x =>
      priorCheck x j f (D q)

theorem quoted {b : Band} {D : Geometry} {j : Nat} {f : Book} (hm : Captures b D)
    (h : ∀ d, d < 5 → check D b j f d) (hc : cleared D b j f) :
    Proper (f.tariff b) ∧ (∀ u : Owner, Sufficient b (kind (width u) j) j (f.tariff b)) ∧
    DebtFits b j (along f.prior b) := by
  refine ⟨proper _ _,?_, along_pos .., ?_⟩
  · intro u
    apply AggregateRatesBook.sufficient
    intro k hk
    refine ⟨_,faithful_charges (hm k hk) j,recover ?_⟩
    intro d hd
    have hs := List.all_eq_true.mp (h d hd) k hk
    rw [bindN_eq,bindN_eq] at hs
    exact hs
  · intro k hk
    have hs := List.all_eq_true.mp hc k hk
    rw [bindN_eq,bindN_eq] at hs
    exact priorCheck_ok (hm k hk) hs

end AggregateDemand
end

end ShrincsGolfCandidate.M_ac7a6ce3c51b6faf
